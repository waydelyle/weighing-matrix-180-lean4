#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

static constexpr int N = 180;

struct Matrix180 {
    std::array<std::array<int8_t, N>, N> a{};
};

struct VerifyResult {
    bool ok = false;
    std::string error;
    int64_t row_dots = 0;
    int64_t col_dots = 0;
    int zeros_min = N, zeros_max = 0;
};

bool load_matrix_strict(const std::string& path, Matrix180& M, std::string& err) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        err = "Cannot open file: " + path;
        return false;
    }
    std::string data((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    const size_t expected_bytes = static_cast<size_t>(N) * (N + 1);
    if (data.size() != expected_bytes) {
        std::ostringstream oss;
        oss << "Byte length mismatch: got " << data.size() << ", expected " << expected_bytes;
        err = oss.str();
        return false;
    }
    for (int i = 0; i < N; ++i) {
        size_t base = static_cast<size_t>(i) * (N + 1);
        for (int j = 0; j < N; ++j) {
            char c = data[base + j];
            if (c == '+') M.a[i][j] = 1;
            else if (c == '-') M.a[i][j] = -1;
            else if (c == '0') M.a[i][j] = 0;
            else {
                std::ostringstream oss;
                oss << "Illegal char '" << c << "' (0x" << std::hex << static_cast<int>(static_cast<unsigned char>(c))
                    << ") at (" << std::dec << i << "," << j << ")";
                err = oss.str();
                return false;
            }
        }
        if (data[base + N] != '\n') {
            std::ostringstream oss;
            oss << "Missing LF at end of row " << i;
            err = oss.str();
            return false;
        }
    }
    return true;
}

VerifyResult verify_weighing(const Matrix180& M, int expected_w) {
    VerifyResult res;
    for (int i = 0; i < N; ++i) {
        int z = 0;
        for (int j = 0; j < N; ++j) {
            int8_t v = M.a[i][j];
            if (v != -1 && v != 0 && v != 1) {
                std::ostringstream oss;
                oss << "Entry out of {-1,0,1}: " << static_cast<int>(v) << " at (" << i << "," << j << ")";
                res.error = oss.str();
                return res;
            }
            if (v == 0) ++z;
        }
        res.zeros_min = std::min(res.zeros_min, z);
        res.zeros_max = std::max(res.zeros_max, z);
    }

    // Check W * W^T == w * I_180 (all 180 * 180 = 32,400 exact int64 dot products)
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int64_t s = 0;
            for (int k = 0; k < N; ++k) {
                s += static_cast<int64_t>(M.a[i][k]) * static_cast<int64_t>(M.a[j][k]);
            }
            ++res.row_dots;
            int64_t target = (i == j) ? expected_w : 0;
            if (s != target) {
                std::ostringstream oss;
                oss << "(W*W^T)(" << i << "," << j << ") = " << s << ", expected " << target;
                res.error = oss.str();
                return res;
            }
        }
    }

    // Check W^T * W == w * I_180 (all 180 * 180 = 32,400 exact int64 dot products)
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int64_t s = 0;
            for (int k = 0; k < N; ++k) {
                s += static_cast<int64_t>(M.a[k][i]) * static_cast<int64_t>(M.a[k][j]);
            }
            ++res.col_dots;
            int64_t target = (i == j) ? expected_w : 0;
            if (s != target) {
                std::ostringstream oss;
                oss << "(W^T*W)(" << i << "," << j << ") = " << s << ", expected " << target;
                res.error = oss.str();
                return res;
            }
        }
    }

    res.ok = true;
    return res;
}

int rank_mod_p(const Matrix180& M, int p) {
    std::vector<std::vector<int>> A(N, std::vector<int>(N));
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int v = M.a[i][j] % p;
            if (v < 0) v += p;
            A[i][j] = v;
        }
    }
    auto mod_inv = [p](int x) {
        int res = 1, base = x % p, exp = p - 2;
        while (exp > 0) {
            if (exp & 1) res = (res * base) % p;
            base = (base * base) % p;
            exp >>= 1;
        }
        return res;
    };
    int r = 0;
    for (int col = 0; col < N && r < N; ++col) {
        int piv = -1;
        for (int i = r; i < N; ++i) {
            if (A[i][col] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        std::swap(A[r], A[piv]);
        int inv = mod_inv(A[r][col]);
        for (int j = col; j < N; ++j) A[r][j] = (A[r][j] * inv) % p;
        for (int i = 0; i < N; ++i) {
            if (i != r && A[i][col] != 0) {
                int factor = A[i][col];
                for (int j = col; j < N; ++j) {
                    A[i][j] = (A[i][j] - factor * A[r][j]) % p;
                    if (A[i][j] < 0) A[i][j] += p;
                }
            }
        }
        ++r;
    }
    return r;
}

struct ZeroProfile {
    std::map<int, int> pair_hist;
    int distinct_row_profiles = 0;
    std::vector<int> component_sizes;
};

ZeroProfile analyze_zero_profile(const Matrix180& M, bool use_cols) {
    ZeroProfile zp;
    std::array<std::bitset<N>, N> Z{};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int8_t v = use_cols ? M.a[j][i] : M.a[i][j];
            if (v == 0) Z[i].set(j);
        }
    }
    std::vector<std::vector<int>> adj(N);
    std::set<std::map<int, int>> profiles;
    for (int i = 0; i < N; ++i) {
        std::map<int, int> row_hist;
        for (int j = 0; j < N; ++j) {
            if (i == j) continue;
            int cz = static_cast<int>((Z[i] & Z[j]).count());
            row_hist[cz]++;
            if (i < j) {
                zp.pair_hist[cz]++;
                if (cz > 0) {
                    adj[i].push_back(j);
                    adj[j].push_back(i);
                }
            }
        }
        profiles.insert(row_hist);
    }
    zp.distinct_row_profiles = static_cast<int>(profiles.size());

    std::vector<bool> vis(N, false);
    for (int i = 0; i < N; ++i) {
        if (!vis[i]) {
            int sz = 0;
            std::queue<int> q;
            q.push(i);
            vis[i] = true;
            while (!q.empty()) {
                int u = q.front();
                q.pop();
                ++sz;
                for (int v : adj[u]) {
                    if (!vis[v]) {
                        vis[v] = true;
                        q.push(v);
                    }
                }
            }
            zp.component_sizes.push_back(sz);
        }
    }
    std::sort(zp.component_sizes.begin(), zp.component_sizes.end(), std::greater<int>());
    return zp;
}

void print_invariants(const std::string& label, const Matrix180& M) {
    int r2 = rank_mod_p(M, 2);
    int r3 = rank_mod_p(M, 3);
    int r5 = rank_mod_p(M, 5);
    int r7 = rank_mod_p(M, 7);
    auto rp = analyze_zero_profile(M, false);
    auto cp = analyze_zero_profile(M, true);

    std::cout << "=== Invariants: " << label << " ===\n";
    std::cout << "  GF(2) rank = " << r2
              << ", GF(3) rank = " << r3
              << ", GF(5) rank = " << r5
              << ", GF(7) rank = " << r7 << "\n";
    std::cout << "  Row common-zero histogram (total pairs=" << (N * (N - 1) / 2) << "):";
    for (auto& [k, v] : rp.pair_hist) std::cout << " [" << k << ":" << v << "]";
    std::cout << "\n";
    std::cout << "  Col common-zero histogram (total pairs=" << (N * (N - 1) / 2) << "):";
    for (auto& [k, v] : cp.pair_hist) std::cout << " [" << k << ":" << v << "]";
    std::cout << "\n";
    std::cout << "  Row histogram == Col histogram: " << (rp.pair_hist == cp.pair_hist ? "YES" : "NO") << "\n";
    std::cout << "  Distinct row profiles = " << rp.distinct_row_profiles
              << ", distinct col profiles = " << cp.distinct_row_profiles << "\n";
    std::cout << "  Row zero-graph components:";
    for (int s : rp.component_sizes) std::cout << " " << s;
    std::cout << " | Col zero-graph components:";
    for (int s : cp.component_sizes) std::cout << " " << s;
    std::cout << "\n";
}

int main(int argc, char** argv) {
    const std::string base = (argc > 1) ? std::string(argv[1]) : std::string("matrices");
    int64_t total_row_dots = 0;
    int64_t total_col_dots = 0;
    int passed = 0;
    int failed = 0;

    Matrix180 m167_primary, m167_alt, m168_primary, m168_alt;

    for (int w = 0; w <= 180; ++w) {
        std::string path = base + "/primary/W180_" + std::to_string(w) + ".mat";
        Matrix180 M;
        std::string err;
        if (!load_matrix_strict(path, M, err)) {
            std::cerr << "FAIL load w=" << w << ": " << err << "\n";
            ++failed;
            continue;
        }
        auto res = verify_weighing(M, w);
        if (!res.ok) {
            std::cerr << "FAIL verify w=" << w << ": " << res.error << "\n";
            ++failed;
            continue;
        }
        if (res.zeros_min != 180 - w || res.zeros_max != 180 - w) {
            std::cerr << "FAIL zero count w=" << w << "\n";
            ++failed;
            continue;
        }
        total_row_dots += res.row_dots;
        total_col_dots += res.col_dots;
        ++passed;
        if (w == 167) m167_primary = M;
        if (w == 168) m168_primary = M;
    }

    struct AltSpec { std::string file; int w; Matrix180* out; };
    std::vector<AltSpec> alts = {
        {base + "/alternates/W180_167_cyclic.mat", 167, &m167_alt},
        {base + "/alternates/W180_168_od12.mat", 168, &m168_alt}
    };
    for (auto& spec : alts) {
        std::string err;
        if (!load_matrix_strict(spec.file, *spec.out, err)) {
            std::cerr << "FAIL load alt " << spec.file << ": " << err << "\n";
            ++failed;
            continue;
        }
        auto res = verify_weighing(*spec.out, spec.w);
        if (!res.ok) {
            std::cerr << "FAIL verify alt " << spec.file << ": " << res.error << "\n";
            ++failed;
            continue;
        }
        total_row_dots += res.row_dots;
        total_col_dots += res.col_dots;
        ++passed;
    }

    std::cout << "=== CORPUS VERIFICATION SUMMARY ===\n";
    std::cout << "Passed: " << passed << " / 183, Failed: " << failed << "\n";
    std::cout << "Exact int64 W*W^T dot products: " << total_row_dots << "\n";
    std::cout << "Exact int64 W^T*W dot products: " << total_col_dots << "\n";
    std::cout << "Total exact int64 dot products: " << (total_row_dots + total_col_dots) << "\n\n";

    std::cout << "=== NEGATIVE CONTROLS ===\n";
    int neg_caught = 0;

    // Control 1: Flip 1 nonzero entry sign in W180_167
    {
        Matrix180 bad = m167_primary;
        bool done = false;
        for (int i = 0; i < N && !done; ++i)
            for (int j = 0; j < N && !done; ++j)
                if (bad.a[i][j] != 0) { bad.a[i][j] = -bad.a[i][j]; done = true; }
        auto r = verify_weighing(bad, 167);
        std::cout << "Control 1 (sign flip 1 nonzero entry): " << (!r.ok ? "CAUGHT" : "MISSED") << " | " << r.error << "\n";
        if (!r.ok) ++neg_caught;
    }
    // Control 2: Zero out 1 nonzero entry in W180_168
    {
        Matrix180 bad = m168_primary;
        bool done = false;
        for (int i = 0; i < N && !done; ++i)
            for (int j = 0; j < N && !done; ++j)
                if (bad.a[i][j] != 0) { bad.a[i][j] = 0; done = true; }
        auto r = verify_weighing(bad, 168);
        std::cout << "Control 2 (zero out 1 nonzero entry): " << (!r.ok ? "CAUGHT" : "MISSED") << " | " << r.error << "\n";
        if (!r.ok) ++neg_caught;
    }
    // Control 3: Change 1 entry to 2 in W180_167
    {
        Matrix180 bad = m167_primary;
        bad.a[0][0] = 2;
        auto r = verify_weighing(bad, 167);
        std::cout << "Control 3 (entry set to 2): " << (!r.ok ? "CAUGHT" : "MISSED") << " | " << r.error << "\n";
        if (!r.ok) ++neg_caught;
    }
    // Control 4: Swap +1 and -1 in row 0 of W180_167
    {
        Matrix180 bad = m167_primary;
        int j1 = -1, j2 = -1;
        for (int j = 0; j < N; ++j) {
            if (j1 == -1 && bad.a[0][j] == 1) j1 = j;
            else if (j2 == -1 && bad.a[0][j] == -1) j2 = j;
        }
        std::swap(bad.a[0][j1], bad.a[0][j2]);
        auto r = verify_weighing(bad, 167);
        std::cout << "Control 4 (swap +1 and -1 in row 0): " << (!r.ok ? "CAUGHT" : "MISSED") << " | " << r.error << "\n";
        if (!r.ok) ++neg_caught;
    }
    // Control 5: Wrong target weight (check W180_167 against w=168)
    {
        auto r = verify_weighing(m167_primary, 168);
        std::cout << "Control 5 (wrong target weight 167 vs 168): " << (!r.ok ? "CAUGHT" : "MISSED") << " | " << r.error << "\n";
        if (!r.ok) ++neg_caught;
    }
    std::cout << "Negative controls caught: " << neg_caught << " / 5\n\n";

    print_invariants("W180_167 primary (GS C3xC3xC5)", m167_primary);
    print_invariants("W180_167 alternate (GS C45)", m167_alt);
    print_invariants("W180_168 primary (GS C3xC3xC5)", m168_primary);
    print_invariants("W180_168 alternate (OD12 x C15)", m168_alt);

    return (failed == 0 && neg_caught == 5) ? 0 : 1;
}
