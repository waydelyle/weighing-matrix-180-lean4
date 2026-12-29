"""Independent inverse of the Lean numeric certificates and exact matrix audit."""
import argparse
import hashlib
import itertools
import json
import re
from collections import Counter
from pathlib import Path

P = Path(__file__).resolve().parents[1]
PIN = '922b2f979e65899507ae0a41f48d3c109cd399c5ed151700f4618310805a00af'
GROUPS = {'C3xC3xC5': (3, 3, 5), 'C9xC5': (9, 5), 'C45': (45,), 'C9': (9,), 'C15': (15,)}


def check(ok, context):
    if not ok:
        raise ValueError(context)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique(items):
    out = dict(items)
    check(len(out) == len(items), 'duplicate JSON key')
    return out


def group_tables(shape):
    points = list(itertools.product(*(range(d) for d in shape)))
    index = {x: i for i, x in enumerate(points)}
    neg = [index[tuple(-a % d for a, d in zip(x, shape))] for x in points]
    add = [[index[tuple((a + b) % d for a, b, d in zip(x, y, shape))] for y in points] for x in points]
    return add, neg


def array(rows, shape):
    """Build the signed GS array by reversing rows/columns of circulants."""
    add, neg = group_tables(shape)
    n = len(add)
    L = [[[seq[j] for j in add[neg[i]]] for i in range(n)] for seq in rows]
    R = [[[row[j] for j in neg] for row in mat] for mat in L]
    S = [[mat[i] for i in neg] for mat in L]

    def minus(mat):
        return [[-a for a in row] for row in mat]

    a = L[0]
    blocks = [(a, R[1], R[2], R[3]), (minus(R[1]), a, minus(S[3]), S[2]),
              (minus(R[2]), S[3], a, minus(S[1])), (minus(R[3]), minus(S[2]), S[1], a)]
    return [sum((block[i] for block in line), []) for line in blocks for i in range(n)]


def od_matrix(design, rows, free, mult):
    n, m = len(design), len(rows[0])
    for i, u in enumerate(design):
        for j, v in enumerate(design):
            counts = Counter()
            for x, y in zip(u, v):
                counts[abs(x), abs(y)] += 1 if x * y > 0 else -1
            for a, b in itertools.product(range(1, 5), repeat=2):
                check(counts[a, b] + counts[b, a] == (2 * mult[a - 1] if i == j and a == b else 0),
                      ('OD counts', i, j, a, b))
    blocks = {}
    for a, s in enumerate(rows, 1):
        circ = [s[-i:] + s[:-i] for i in range(m)]
        block = circ if a == free else [[row[0]] + row[:0:-1] for row in circ]
        blocks[a] = block
        blocks[-a] = [[-x for x in row] for row in block]
    for a, b, x, y in itertools.product(range(1, 5), range(1, 5), range(m), range(m)):
        def prod(i, j):
            return sum(t * u for t, u in zip(blocks[i][x], blocks[j][y]))
        check(prod(a, b) == prod(b, a), ('amicability', a, b, x, y))
    return [sum((blocks[c][x] for c in row), []) for row in design for x in range(m)]


def correlations(rec):
    rows = [['-0+'.index(c) - 1 for c in s] for s in rec['blocks']]
    add, neg = group_tables(GROUPS[rec['group']])
    mult = rec.get('multiplicities', [1] * 4)
    paf = [[r * sum(x * seq[j] for x, j in zip(seq, shift)) for shift in add] for r, seq in zip(mult, rows)]
    check(list(map(sum, zip(*paf))) == [rec['w']] + [0] * (len(add) - 1), ('PAF', rec['w']))
    lags = [i for i, k in enumerate(neg) if i < k]
    return rows, [r * s.count(0) for r, s in zip(mult, rows)], lags, [[p[i] for i in lags] for p in paf]


def expand(rec):
    w = rec['w']
    if w == 0:
        return [[0] * 180 for _ in range(180)]
    if w >= 178:
        q = 89 if w == 178 else 179

        def char(i, j):
            if i == j:
                return int(w == 180)
            if min(i, j) == 0:
                return 1 if i == 0 else -1
            return 1 if pow(j - i, (q - 1) // 2, q) == 1 else -1

        return [[char(i % (q + 1), j % (q + 1)) * (-1 if w == 178 and min(i, j) >= 90 else 1)
                 for j in range(180)] for i in range(180)]
    rows, holes, _, _ = correlations(rec)
    check(sum(holes) == 180 - w, ('holes', w))
    if 'od_first_rows' not in rec:
        return array(rows, GROUPS[rec['group']])
    design = array(rec['od_first_rows'], (len(rec['od_first_rows'][0]),))
    return od_matrix(design, rows, rec['free_slot'], rec['multiplicities'])


def serialize(mat):
    return ''.join(''.join('-0+'[x + 1] for x in row) + '\n' for row in mat).encode('ascii')


def gram(rows, w):
    masks = []
    for row in rows:
        pos = sum(1 << i for i, a in enumerate(row) if a == 1)
        neg = sum(1 << i for i, a in enumerate(row) if a == -1)
        check((pos | neg).bit_count() == w, 'diagonal')
        masks.append((pos | neg, neg))
    for (s, a), (t, b) in itertools.combinations(masks, 2):
        common = s & t
        check(common.bit_count() == 2 * ((a ^ b) & common).bit_count(), 'off-diagonal')
    return Counter(((s | t).bit_count()) for (s, _), (t, _) in itertools.combinations(masks, 2))


def unpack(pos, neg, length):
    check(not (pos & neg) and (pos | neg).bit_length() <= length, 'overlapping or oversized masks')
    return ''.join('0+-'[((pos >> i) & 1) + 2 * ((neg >> i) & 1)] for i in range(length))


def read_literals():
    sources = {'WM.' + p.stem: p.read_text() for p in (P / 'WM').glob('*.lean')}
    sources['Solution'] = (P / 'Solution.lean').read_text()
    seen, stack = set(), ['Solution']
    while stack:
        key = stack.pop()
        if key not in seen:
            seen.add(key)
            stack.extend(re.findall(r'^public import (WM\.\w+)$', sources[key], re.M))
    check(seen == set(sources) and len(seen) == 15, 'orphan or missing module')
    check(digest(sources['WM.Range'].encode()) == '0569ed7b05f5e57b4db5f183ba556d344972eb86e2ced24ef719e9cd9a6d0be2',
          'fixed constructions changed')
    check(digest(sources['Solution'].encode()) == 'ded5b1132816e359fe5beb8d8bfa5483addb4ab2fe1fb1aebfe31a6bf148f0dc',
          'public targets changed')
    gs = {}
    od = {}
    for key, src in sources.items():
        check(not re.search(r'maxHeartbeats|maxRecDepth|direct_sum|import Challenge', src), key)
        matches = re.findall(r'theorem (w\w+) : Has 180 (\d+) := by\n  apply Cert\.certify(C?) ([0-9 ]+)\n  decide \+kernel', src)
        check(len(matches) == src.count('apply Cert.certify'), ('unparsed GS', key))
        for name, w, cyclic, values in matches:
            ns = list(map(int, values.split()))
            check(len(ns) == 9 and ns[-1] == int(w) and name not in gs, name)
            gs[name] = (int(w), bool(cyclic), [unpack(ns[i], ns[i + 1], 45) for i in range(0, 8, 2)])
        if 'apply OD.design' not in src:
            continue
        check(src.count('apply OD.design') == src.count('private def codes') == 1, key)
        name, w, m, n, r = re.search(r'theorem (w\w+) : Has 180 (\d+) := by\n  apply OD.design \(m := (\d+)\) \(n := (\d+)\) (.*) rfl codes blocks', src).groups()
        m, n = int(m), int(n)
        check(m * n == 180 and name not in od, name)
        mult = {'(fun _ => 5)': [5] * 4, '(fun _ => 3)': [3] * 4,
                '(fun a => if a.val < 2 then 1 else if a.val = 2 then 2 else 8)': [1, 1, 2, 8]}[r]
        code, width = map(int, re.search(r':= \((\d+) >>> \(3 \* \((\d+)\*i\+j\)\)\) % 8', src).groups())
        check(n == width and code.bit_length() <= 3 * n * n, 'OD size')
        labels = []
        for _ in range(n * n):
            code, rem = divmod(code, 8)
            labels.append((1 + rem % 4) * (-1 if rem >= 4 else 1))
        design = [labels[i:i + n] for i in range(0, len(labels), n)]
        pos, neg, k, slot, a, b, c = map(int, re.search(
            r'Cert.val (\d+) (\d+)\n    \((\d+)\*a.val \+ \(if a.val = (\d+) then y\+(\d+)-x else (\d+)-x-y\)%(\d+)\)', src).groups())
        check(k == a == c == m and b == m * 2 and slot in range(4), 'OD offset')
        bits = unpack(pos, neg, 4 * m)
        od[name] = (int(w), mult, slot + 1, design, [bits[i:i + m] for i in range(0, 4 * m, m)])
    check(len(gs) == 176 and len(od) == 3, 'literal counts')
    print('PASS import closure 15, fixed methods 4, GS literals 176, OD tables 3, zero overrides')
    return gs, od


def compare(rec, gs, od):
    name = rec['lean_name'].split('.')[1]
    if rec['method'] == 'GS':
        w, cyclic, blocks = gs.pop(name)
        check(w == rec['w'] and cyclic == (rec['group'] != 'C3xC3xC5'), name)
        if name == 'w167_cyclic':
            inv = [(10 * a + 36 * b) % 45 for a, b in itertools.product(range(9), range(5))]
            check(sorted(inv) == list(range(45)), 'CRT bijection')
            original = [''.join(s[i] for i in inv) for s in blocks]
            check(original == rec['blocks'], 'CRT sequence mismatch')
            order = [45 * k + t for k in range(4) for t in inv]
            permuted = array([['-0+'.index(c) - 1 for c in s] for s in blocks], (45,))
            check([[permuted[i][j] for j in order] for i in order] == expand(rec), 'CRT matrix')
            print('PASS inverse CRT and simultaneous row/column permutation', name)
        else:
            check(blocks == rec['blocks'], ('GS masks', name))
    elif rec['method'] == 'OD':
        w, mult, slot, design, blocks = od.pop(name)
        check((w, mult, slot, blocks) == (rec['w'], rec['multiplicities'], rec['free_slot'], rec['blocks']),
              ('OD parameters', name))
        q = len(design) // 4
        check(design == array(rec['od_first_rows'], (q,)), ('OD design', name))
        print('PASS all signed OD labels, masks, slot and multiplicities', name)
    else:
        check({0: 'zero', 178: 'product89', 179: 'conference179', 180: 'hadamard179'}[rec['w']] == rec['method'], name)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-matrices', type=Path, help='Export all checked matrices here')
    args = parser.parse_args()
    raw = (P / 'certificates_180.json').read_bytes()
    data = json.loads(raw, object_pairs_hook=unique)
    check(digest(raw) == PIN, 'stale certificate data or metadata')
    records = data['primary'] + data['alternate']
    gs, od = read_literals()
    primary = {}
    for rec in records:
        w = rec['w']
        compare(rec, gs, od)
        mat = expand(rec)
        check(len(mat) == 180 and all(len(row) == 180 and set(row) <= {-1, 0, 1} for row in mat), 'entries')
        blob = serialize(mat)
        check(digest(blob) == rec['matrix_sha256'], rec['matrix'])
        saved = P / 'matrices' / rec['matrix']
        if (P / 'matrices').is_dir() and not args.write_matrices:
            check(saved.read_bytes() == blob, rec['matrix'])
        if args.write_matrices:
            dst = args.write_matrices / rec['matrix']
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(blob)
        hist = [gram(rows, w) for rows in (mat, zip(*mat))]
        if w in (167, 168):
            check(hist[0] == hist[1], ('row and column profile discrepancy', w))
            print(rec['variant'], 'row and column common-zero counts', dict(sorted((180 - k, v) for k, v in hist[0].items())))
            if rec['role'] == 'primary':
                primary[w] = hist[0]
            else:
                check(primary[w] != hist[0], ('invariant failed', w))
        print('PASS', rec['variant'], rec['method'], digest(blob), 'both Grams')
    check(not gs and not od, 'unused certificate')
    print('PASS 183 matrices, 179 PAF tests, 3 OD coefficient and amicability checks, 2 inequivalent pairs')


if __name__ == '__main__':
    main()
