# Order-180 Weighing Matrix Closure (181 / 181 Weights) and Formal Lean 4 Proof

Complete resolution of the Weighing Matrix Conjecture at order `n = 180 = 4 * 45`: every weight `w in {0, 1, ..., 180}` is explicitly constructed as a `180 x 180` ternary matrix over `{-1, 0, +1}`, independently verified in exact 64-bit C++20 arithmetic (`183 / 183` matrices, `11,858,400` exact dot products covering both `W * W^T` and `W^T * W`), and formally proved in **Lean 4.36.0 + Mathlib** with **zero `sorry`** and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`).

![Order 180 Weighing Matrices: Complete 181-Weight Closure](figures/closure_180.png)

## Main Formal Theorems

Importing `Solution` exposes two public theorems in namespace `WeighingMatrix`:

```lean
theorem WeighingMatrix.weighing_matrix_conjecture_m45 (w : ℕ) (hw : w ≤ 4 * 45) :
    ∃ W, IsWeighingMatrix (n := 4 * 45) w W

theorem WeighingMatrix.weighing_matrix_180_int (w : ℤ) (h0 : 0 ≤ w) (h1 : w ≤ 180) :
    ∃ W : Matrix (Fin 180) (Fin 180) ℤ,
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * W.transpose = w • 1
```

In addition, `Solution` exports two independent Lean-certified alternate witnesses at the dual-witness frontier weights `167` and `168`:

- `WeighingMatrix.w167_cyclic : WM.Has 180 167` (cyclic Goethals-Seidel array over `C_45`)
- `WeighingMatrix.w168_od12 : WM.Has 180 168` (`OD(12; 1, 1, 2, 8)` plug-in over `C_15`)

The predicate `WeighingMatrix.IsWeighingMatrix` matches `FormalConjectures/Wikipedia/WeighingMatrix.lean` definitionally by `rfl`, and `WeighingMatrix.weighing_matrix_180_int` matches the integer signature convention of `nakanoh/weighing-matrix-200`. This settles the finite instance `m = 45` (`n = 180`); the general conjecture for all `m >= 1` remains open.

## Scientific Framing and Exact 181-Weight Provenance Partition

All 181 weights `w in {0, 1, ..., 180}` partition into **8 disjoint provenance classes** (`97 + 8 + 19 + 42 + 6 + 3 + 4 + 2 = 181`):

| Provenance Class | Count | Weights |
|---|---:|---|
| Perreault Table 3, classical | 97 | `0..90, 135, 145, 153, 178..180` |
| Perreault Table 3, Goethals-Seidel | 8 | `100, 101, 104, 122, 125, 136, 144, 169` |
| Prior `nakanoh` certificates | 19 | `91, 94, 98, 106, 107, 110, 113, 115, 121, 126, 130, 131, 137, 146, 149, 154, 157, 162, 170` |
| Prior order-180 candidate class (`*`) | 42 | `93, 95..97, 102, 103, 105, 109, 111, 112, 114, 118..120, 123, 124, 127, 129, 132..134, 138..143, 147, 150..152, 155, 156, 158, 159, 161, 163, 165, 166, 171, 172, 174` |
| Prior order-180 elementary (5) and reclassified (`w = 92`) | 6 | `92, 99, 108, 116, 117, 128` |
| Prior order-180 held for order-90 `2k` doubling | 3 | `148, 160, 164` |
| **New frontier novelty candidates (this work)** | **4** | **`167, 168, 173, 176`** |
| **Classical Wallis / Baumert-Hall Table-3 closures (this work)** | **2** | **`175, 177`** |
| **Total** | **181** | **All `w in {0, 1, ..., 180}`** |

`(*)` **Cross-link and retroactive reclassification:** The prior partial order-180 archive ([waydelyle/weighing-matrices-order-180](https://github.com/waydelyle/weighing-matrices-order-180), Zenodo DOI [`10.5281/zenodo.25766201`](https://doi.org/10.5281/zenodo.25766201)) closed 175 of 181 weights. Subsequent analysis showed that combining Wallis (1970) odd-order good matrices `(I + S, B, C, D)` of order `m` (replacing `I + S` with zero-diagonal skew `S`) with a Baumert-Hall design `OD(4t; t, t, t, t)` yields `W(4tm, t(4m - 1))`. The four specializations `(t, m) = (15, 3), (9, 5), (5, 9), (3, 15)` yield `w = 165, 171, 175, 177`. Accordingly, **`w = 175` and `w = 177`** are classified honestly as classical Table-3 gap closures (not new existence claims), and **`w = 165` and `w = 171`** from the prior archive are retroactively reclassified as classical consequences of the same Wallis / Baumert-Hall mechanism.

### The Six Final Frontier Gaps: 4 Novelty Candidates vs 2 Classical Closures

For all six weights `{167, 168, 173, 175, 176, 177}`, direct sums are impossible (max summand order `90 < 167`), nontrivial Kronecker products are impossible (maximum nontrivial Kronecker weight at order 180 is `153 < 167`), order-90 `2k` and `2k + 2` doublings are impossible (`84, 83, 88, 87` are not sums of two squares), and skew doublings `2k + 1` are impossible (`83, 86, 87, 88` are not perfect squares).

| Weight `w` | Primary Construction | Zeros / Row | Classification | Matrix SHA-256 (first 16 hex) |
|---:|---|---:|---|---|
| `167` | Coupled Goethals-Seidel, `C_3^2 x C_5` | 13 | Novelty candidate | `b4a6a628c24f0a5a` |
| `168` | Coupled Goethals-Seidel, `C_3^2 x C_5` | 12 | Novelty candidate | `dff8fd4e08453224` |
| `173` | Low-symmetry Goethals-Seidel, `C_3^2 x C_5` | 7 | Novelty candidate | `cd47ca92145835c5` |
| `175` | `OD(20; 5, 5, 5, 5)` plug-in over `C_9` | 5 | Classical Table-3 closure | `3d15c1a919a45256` |
| `176` | Low-symmetry Goethals-Seidel, `C_3^2 x C_5` | 4 | Novelty candidate | `0151e7ed2a537eed` |
| `177` | `OD(12; 3, 3, 3, 3)` plug-in over `C_15` | 3 | Classical Table-3 closure | `8220fbe5b7743480` |

![Zero Budgets and Exact PAF Cancellation for Frontier Weights](figures/frontier_diagnostics.png)

### Dual Provably Inequivalent Witnesses at `w = 167` and `w = 168`

Signed row and column permutations preserve the unordered-pair common-zero histogram over all `C(180, 2) = 16,110` row pairs, the count of distinct row profiles, the connected-component sizes of the row zero-overlap graph, and the `GF(p)` rank. In all four matrices below, the column common-zero histogram equals the row common-zero histogram, so inequivalence holds **even up to transposition**:

| Matrix | Construction | `0` | `2` | `4` | `6` | `8` | `10` | `12` | Profiles | Extra Invariant | SHA-256 (first 16) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `W180_167` | Coupled GS, `C_3^2 x C_5` | 9,720 | 5,784 | 582 | 24 | 0 | 0 | 0 | 4 | Zero-graph components `[180]` | `b4a6a628c24f0a5a` |
| `W180_167_cyclic` | Cyclic GS, `C_45` | 11,790 | 1,980 | 2,070 | 180 | 90 | 0 | 0 | 1 | Zero-graph components `[60, 60, 60]` | `de16d6d9f86f1720` |
| `W180_168` | Coupled GS, `C_3^2 x C_5` | 11,556 | 3,306 | 1,116 | 126 | 6 | 0 | 0 | 17 | `GF(2)` rank `88` | `dff8fd4e08453224` |
| `W180_168_od12` | `OD(12; 1,1,2,8) x C_15` | 13,500 | 720 | 1,080 | 360 | 360 | 0 | 90 | 2 | `GF(2)` rank `64` | `2b63f6e1fdef38bf` |

![Dual-Witness Inequivalence and Formal Verification Architecture](figures/inequivalence_and_verification.png)

## Quick-Start Verification

### 1. Lean 4.36.0 Formal Proof and Kernel Replay

Requires `elan` (which automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`) and Python 3.10+.

```sh
# 1. Verify byte-for-byte regeneration of all 8 generated Lean modules from certificates_180.json
python3 scripts/generate.py --check

# 2. Decode Lean bitmasks and OD tables back to all 183 matrices and check every SHA-256 and Gram matrix
python3 scripts/decode_check.py

# 3. Fetch Mathlib cache and run warning-free strict Lean 4 build
lake exe cache get
lake --wfail build

# 4. Independently replay the Lean kernel checker on all 15 modules
for file in Solution.lean WM/*.lean; do
  mod=$(printf '%s' "${file%.lean}" | tr / .)
  lake env leanchecker -v "$mod"
done
```

On Linux hosts with `bubblewrap` (`bwrap`) and unprivileged user namespaces, run the sandboxed statement comparator against the independent `audit_template/Challenge.lean`:

```sh
python3 scripts/comparator.py
```

### 2. Independent Exact C++20 Corpus Verification

Compiles with zero warnings and checks all `183` matrix files (`181` primary + `2` alternates), computing `11,858,400` exact `int64_t` dot products (`W * W^T = wI` and `W^T * W = wI`), `5 / 5` negative mutation controls, and exact Hadamard inequivalence invariants (`GF(2), GF(3), GF(5), GF(7)` ranks, common-zero histograms, distinct row/column profiles, and zero-graph components):

```sh
clang++ -std=c++20 -O3 -Wall -Wextra verification/verify_corpus.cpp -o /tmp/verify_corpus
/tmp/verify_corpus matrices
```

### 3. File Integrity Check

```sh
shasum -a 256 -c SHA256SUMS
```

## Repository Structure

- `Solution.lean` & `WM/` (15 Lean 4.36.0 modules total):
  - `WM/Basic.lean`: public predicate `WeighingMatrix.IsWeighingMatrix`, realization over finite index types, zero matrix, and Kronecker product.
  - `WM/GS.lean`: Goethals-Seidel array identity over arbitrary finite abelian groups.
  - `WM/Cert.lean`: bitmask encoding bridge between finite sums and kernel `decide +kernel` checks.
  - `WM/OD.lean`: weighted orthogonal design plug-in theorem for arbitrary multiplicities `(s_1, s_2, s_3, s_4)` with amicable blocks.
  - `WM/Paley.lean` & `WM/Range.lean`: Paley conference and Hadamard matrices (`w = 178, 179, 180`) and zero matrix (`w = 0`).
  - `WM/D175.lean`, `WM/D177.lean`, `WM/Weights0.lean`..`WM/Weights3.lean`, `WM/Alternates.lean`, `WM/Cover.lean`: the 8 generated certificate and interval-coverage modules.
- `certificates_180.json`: canonical JSON record of all 181 primary and 2 alternate constructions, pinned by SHA-256 in `scripts/generate.py` and `scripts/decode_check.py`.
- `matrices/primary/` (181 `.mat` files) & `matrices/alternates/` (2 `.mat` files): full explicit `180 x 180` matrices in strict `{-1, 0, +1}` ASCII format (`-`, `0`, `+`, 180 rows of 180 chars + LF = 32,580 bytes each).
- `verification/verify_corpus.cpp`: standalone portable C++20 verifier with 5 negative controls and exact inequivalence invariants.
- `audit_template/`: independent `Challenge.lean` (importing only `Mathlib.Data.Matrix.Basic`) and `comparator.json` for `lake comparator`.
- `scripts/`: `generate.py`, `decode_check.py`, `comparator.py`.
- `paper/FINAL_REPORT.md`: full technical report detailing the Mod 4 Lemma, coupled order-4 multiplier construction, low-symmetry templates, Wallis/Baumert-Hall analysis, and verification architecture.
- `figures/`: `closure_180.png`, `frontier_diagnostics.png`, `inequivalence_and_verification.png`, and reproducible `make_figures.py`.
- `NOTICE.md`, `LICENSE`, `.zenodo.json`, `SHA256SUMS`.

## References and Upstream Credits

- Prior partial order-180 archive: [waydelyle/weighing-matrices-order-180](https://github.com/waydelyle/weighing-matrices-order-180), Zenodo DOI [`10.5281/zenodo.25766201`](https://doi.org/10.5281/zenodo.25766201).
- Perreault's order-160..196 weighing-matrix frontier inventory: [mik-tf/weighing-matrices-160](https://github.com/mik-tf/weighing-matrices-160/blob/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/data/gs-witnesses-frontier-164-196.txt).
- Nakanoh's order-196 certificates and order-200 Lean 4 project: [nakanoh/weighing-matrix-196](https://github.com/nakanoh/weighing-matrix-196/tree/2dc21fa5594733cb9567514b307171510196a387), [nakanoh/weighing-matrix-200](https://github.com/nakanoh/weighing-matrix-200/tree/e67fecd16c13613e62ac5ff55c922ad751d3c6ba).
- Google DeepMind Formal Conjectures (Apache-2.0): [FormalConjectures/Wikipedia/WeighingMatrix.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WeighingMatrix.lean).
- Classical literature: R. E. A. C. Paley (1933); L. D. Baumert and M. Hall Jr. (1965); J. M. Goethals and J. J. Seidel (1970); J. Wallis (1970) thesis (see C. Bright et al., [arXiv:1811.05094](https://arxiv.org/abs/1811.05094)); A. V. Geramita and J. Seberry (1979), *Orthogonal Designs: Quadratic Forms and Hadamard Matrices*.
