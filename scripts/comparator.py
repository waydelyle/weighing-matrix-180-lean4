"""Stage an independent challenge and run the sandboxed Lake comparator."""
import hashlib
import os
import platform
import shutil
import subprocess
import tempfile
from pathlib import Path

R = Path(__file__).resolve().parents[1]
A = R / 'audit_template'
os.environ.update(LEAN_NUM_THREADS='4', OMP_NUM_THREADS='4', OPENBLAS_NUM_THREADS='4')
print('Host', platform.system(), 'Bubblewrap', shutil.which('bwrap') or 'absent', flush=True)

with tempfile.TemporaryDirectory() as d:
    stage = Path(d) / 'proof'
    stage.mkdir()
    for name in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'Solution.lean'):
        shutil.copy2(R / name, stage / name)
    shutil.copytree(R / 'WM', stage / 'WM')

    for line in (A / 'SHA256SUMS.txt').read_text().splitlines():
        sha, name = line.split()
        if hashlib.sha256((A / name).read_bytes()).hexdigest() != sha:
            raise ValueError(name)
        print('PASS', sha, name)
        shutil.copy2(A / name, stage / name)

    print((stage / 'comparator.json').read_text())
    cfg = stage / 'lakefile.toml'
    s = cfg.read_text().replace('warningAsError = true\n', '')
    for name in ['WM', 'Solution']:
        s = s.replace(f'name = "{name}"\n', f'name = "{name}"\nleanOptions = {{warningAsError = true}}\n')
    cfg.write_text(s + '\n[[lean_lib]]\nname = "Challenge"\n')

    for path in [R / 'Solution.lean', *(R / 'WM').glob('*.lean')]:
        if (stage / path.relative_to(R)).read_bytes() != path.read_bytes():
            raise ValueError(path)
    print('PASS all 15 proof sources byte-identical', flush=True)

    if (R / '.lake/packages').is_dir():
        (stage / '.lake').mkdir()
        flags = '-cR' if platform.system() == 'Darwin' else '-a'
        subprocess.run(['cp', flags, str(R / '.lake/packages'), str(stage / '.lake')], check=True)
    else:
        subprocess.run(['lake', 'exe', 'cache', 'get'], cwd=stage, check=True)

    subprocess.run(['lake', '--version'], cwd=stage, check=True)
    p = subprocess.run(['lake', 'build', 'Challenge'], cwd=stage, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, flush=True)
    if p.returncode or p.stdout.count('warning:') != 2 or (
        p.stdout.count('declaration uses "' + 'sorry' + '"') + p.stdout.count('declaration uses `' + 'sorry' + '`') != 2
    ):
        raise ValueError('unexpected challenge build')

    print('$ lake comparator --config comparator.json', flush=True)
    status = subprocess.run(['lake', 'comparator', '--config', 'comparator.json'], cwd=stage).returncode
    print('comparator exit', status, {0: 'accepted', 1: 'rejected', 2: 'could not start, pending'}.get(status, 'failed'))
    raise SystemExit(status)
