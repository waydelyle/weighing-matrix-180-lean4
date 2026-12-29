"""Generate eight Lean modules from the frozen, ordered certificate records."""
import argparse
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parents[1]
PIN = '922b2f979e65899507ae0a41f48d3c109cd399c5ed151700f4618310805a00af'
FIXED = {0: 'zero', 178: 'product89', 179: 'conference179', 180: 'hadamard179'}
DESIGNS = {175: (9, 1, [5] * 4), 177: (15, 1, [3] * 4), 168: (15, 4, [1, 1, 2, 8])}
HAND = {'Basic', 'Cert', 'GS', 'OD', 'Paley', 'Range'}
BASE = set('w order role variant method group slot_order lean_name source matrix matrix_sha256 historical_partition novelty'.split())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    result = {}
    for key, val in items:
        require(key not in result, f'duplicate key {key}')
        result[key] = val
    return result


def validate(j, role):
    w = j['w']
    alt = role == 'alternate'
    suffix = {167: '_cyclic', 168: '_od12'}[w] if alt else ''
    variant = f'W180_{w}{suffix}'
    method = FIXED.get(w, 'OD' if w in (175, 177) or suffix == '_od12' else 'GS')
    fields = BASE.copy()
    require(type(w) is int and j['order'] == 180 and j['role'] == role and j['variant'] == variant, 'identity')
    require(j['lean_name'] == ('WeighingMatrix.' if alt else 'WM.') + f'w{w}{suffix}', 'Lean name')
    require(j['method'] == method, f'{variant} method')
    if method in ('OD', 'GS'):
        fields.add('blocks')
        require(j['slot_order'] == list('ABCD'), 'slot order')
        if method == 'OD':
            fields.update(['free_slot', 'od_first_rows', 'multiplicities'])
            m, free, mult = DESIGNS[w]
            group = f'C{m}'
            require(j['free_slot'] == free and j['multiplicities'] == mult, 'free slot or multiplicities')
            F = j['od_first_rows']
            require(len(F) == 4 and all(len(row) == 45 // m and all(type(x) is int and 1 <= abs(x) <= 4 for x in row)
                                       for row in F), 'OD labels or size')
            require([sum(row.count(a) + row.count(-a) for row in F) for a in range(1, 5)] == mult, 'OD counts')
        else:
            m, mult = 45, [1] * 4
            group = 'C9xC5' if alt else 'C45' if w == 169 else 'C3xC3xC5'
        X = j['blocks']
        require(len(X) == 4 and all(isinstance(x, str) and len(x) == m and set(x) <= set('0+-') for x in X),
                f'{variant} block length or illegal sign')
        require(sum((m - x.count('0')) * a for x, a in zip(X, mult)) == w, f'{variant} support weight')
        require(j['group'] == group, f'{variant} group')
    else:
        require(j['group'] is None and j['slot_order'] == [], 'fixed method')
    require(set(j) == fields, f'{variant} fields')


def records():
    raw = (P / 'certificates_180.json').read_bytes()
    d = json.loads(raw, object_pairs_hook=unique)
    require(d['schema'] == 'wm180/1', 'schema')
    for role, weights in [('primary', list(range(181))), ('alternate', [167, 168])]:
        require([j['w'] for j in d[role]] == weights, f'{role} duplicate, missing or unordered weight')
        for j in d[role]:
            validate(j, role)
    require(hashlib.sha256(raw).hexdigest() == PIN, 'canonical record digest mismatch')
    return d['primary'], d['alternate']


def masks(row):
    pos, neg = [sum(1 << k for k, x in enumerate(row) if x == c) for c in '+-']
    require(not pos & neg and (pos | neg) < 1 << len(row), 'invalid masks')
    return f'{pos} {neg}'


def gs(j):
    X = j['blocks']
    if j['group'] == 'C9xC5':
        X = [''.join(x[5 * (i % 9) + i % 5] for i in range(45)) for x in X]
    kind = '' if j['group'] == 'C3xC3xC5' else 'C'
    w = j['w']
    name = j['lean_name'].split('.')[1]
    return f"""theorem {name} : Has 180 {w} := by
  apply Cert.certify{kind} {' '.join(map(masks, X))} {w}
  decide +kernel

"""


def od(j):
    w = j['w']
    name = j['lean_name'].split('.')[1]
    m = len(j['blocks'][0])
    F = j['od_first_rows']
    q = len(F[0])
    n = 4 * q
    coeff = j['multiplicities']
    r = '(fun a => if a.val < 2 then 1 else if a.val = 2 then 2 else 8)' if w == 168 else f'(fun _ => {coeff[0]})'

    def code(i, k):
        u, x = divmod(i, q)
        v, y = divmod(k, q)
        t = [[1, 2, 3, 4], [-2, 1, -4, 3], [-3, 4, 1, -2], [-4, -3, 2, 1]][u][v]
        offset = y - x if u == v else (x + y if u * v else -x - y)
        a = F[abs(t) - 1][offset % q] * (1 if t > 0 else -1)
        return abs(a) - 1 + 4 * (a < 0)

    h = sum(code(i, l) << (3 * (n * i + l)) for i in range(n) for l in range(n))
    helpers = f"""private def codes (i j : ℕ) := ({h} >>> (3 * ({n}*i+j))) % 8
private def blocks (a : Fin 4) (x y : ℕ) : ℤ :=
  Cert.val {masks(''.join(j['blocks']))}
    ({m}*a.val + (if a.val = {j['free_slot']-1} then y+{m}-x else {2*m}-x-y)%{m})

"""
    if w == 168:
        helpers = 'end WeighingMatrix\n\nnamespace WM\n\n' + helpers + 'end WM\n\nnamespace WeighingMatrix\n\nopen WM\n\n'
    return helpers + f"""theorem {name} : Has 180 {w} := by
  apply OD.design (m := {m}) (n := {n}) {r} rfl codes blocks
  · intro a x y
    unfold blocks Cert.val
    split_ifs <;> simp [Sign3]
  · decide +kernel
  · decide +kernel
  · decide +kernel
"""


def cover():
    body = 'private theorem initial : Covered 0 := by intro w hw; omega\n'
    prev = 'initial'
    for lo in range(0, 181, 10):
        hi = min(lo + 10, 181)
        name = 'upto' + str(hi - 1)
        term = prev
        for w in range(lo, hi):
            term = f'(extend {term} w{w})'
        body += f'\nprivate theorem {name} : Covered {hi} :=\n  {term[1:-1]}\n'
        prev = name
    return body + '\ntheorem closed (w : ℕ) (hw : w ≤ 180) : Has 180 w :=\n  upto180 w (by omega)\n'


def render():
    primary, alt = records()
    out = {}

    def emit(name, imports, body, namespace='WM'):
        deps = ''.join(f'public import WM.{k}\n' for k in imports)
        text = (f'module\n\n{deps}\n@[expose] public section\n\nnamespace {namespace}\n\n'
                f'{body.strip()}\n\nend {namespace}\n')
        out[P / f'WM/{name}.lean'] = text.encode('utf-8')

    G = [j for j in primary if j['method'] == 'GS']
    require(len(G) == 175, 'GS count')
    for w in [175, 177]:
        emit(f'D{w}', ['OD'], od(primary[w]))
    for i, (lo, hi, dep) in enumerate([(0, 43, 'Cert'), (43, 83, 'D175'), (83, 125, 'D177'), (125, 175, 'Cert')]):
        emit(f'Weights{i}', [dep] + (['Range'] if i == 3 else []), ''.join(gs(j) for j in G[lo:hi]))
    emit('Alternates', ['Weights0', 'OD'], 'open WM\n\n' + gs(alt[0]) + od(alt[1]), 'WeighingMatrix')
    emit('Cover', [f'Weights{i}' for i in range(4)], cover())
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    check = parser.parse_args().check
    out = render()
    known = {P / f'WM/{k}.lean' for k in HAND} | {P / 'Solution.lean'} | set(out)
    actual = {p for p in [P / 'Solution.lean', *(P / 'WM').glob('*.lean')] if p.is_file()}
    if actual - known:
        raise SystemExit(f'extra source: {sorted(str(p.relative_to(P)) for p in actual - known)}')
    for f, b in sorted(out.items()):
        if check:
            if not f.is_file() or f.read_bytes() != b:
                raise SystemExit(f'missing or changed: {f.relative_to(P)}')
        else:
            f.write_bytes(b)
        print(hashlib.sha256(b).hexdigest(), f.relative_to(P))
    print(len(out), 'modules', 'verified byte-for-byte' if check else 'written')


if __name__ == '__main__':
    main()
