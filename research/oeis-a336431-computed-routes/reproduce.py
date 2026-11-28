"""Rebuild both Lean executables and check their complete output under Lean 4.33.1."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def run(lean, leanc, source, inputs, expected, verify, label):
    with TemporaryDirectory(prefix='a336431-') as folder:
        d = Path(folder)
        shutil.copyfile(source,d/'Main.lean')
        (d/'inputs.txt').write_bytes(('\n'.join(inputs)+'\n').encode())
        subprocess.run([lean,'-j1','-s','65536','-c','Main.c','Main.lean'],cwd=d,check=True)
        exe = d/('check.exe' if sys.platform == 'win32' else 'check')
        subprocess.run([leanc,'-O1','-o',exe,'Main.c'],cwd=d,check=True)
        with subprocess.Popen([exe,'inputs.txt'],cwd=d,stdout=subprocess.PIPE) as p:
            try:
                for row in expected:
                    verify(row,p.stdout.readline().rstrip(b'\r\n'))
                if p.stdout.read() or p.wait() != 0:
                    raise RuntimeError('extra output or unsuccessful exit from '+label)
            finally:
                if p.poll() is None:
                    p.terminate()
                    p.wait()
    print(f'{label}: reproduced all {len(expected)} rows',flush=True)


def check_window(row,line):
    if hashlib.sha256(line).hexdigest() != row['sha256']:
        raise ValueError(f'gap endpoints changed for radii {row["lo"]}, {row["hi"]}')


def check_route(row,line):
    if line != f'OK {row["index"]} {len(row["cells"])}'.encode():
        raise ValueError(f'route {row["index"]} failed')


def main():
    root = Path(__file__).resolve().parent
    if len(sys.argv) == 3:
        lean, leanc = (str(Path(s).resolve()) for s in sys.argv[1:])
    else:
        lean, leanc = (shutil.which(s) for s in ('lean','leanc'))
    if not lean or not leanc or 'version 4.33.1,' not in subprocess.check_output([lean,'--version'],text=True):
        raise RuntimeError('expected the Lean 4.33.1 lean and leanc binaries')
    meta = json.loads((root/'expected.json').read_text())
    windows, routes = meta['windows'],meta['routes']
    if len(windows)!=500 or sorted(r['index'] for r in routes)!=list(range(983)):
        raise RuntimeError('incomplete input ledger')
    if sum(v['endpoints'] for v in windows)!=1316626:
        raise RuntimeError('incomplete gap ledger')
    if sorted(c for r in routes for c in r['cells'])!=list(range(1247)):
        raise RuntimeError('incomplete interval ledger')
    for name,digest in meta['sources'].items():
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError('source hash mismatch: '+name)
    run(lean,leanc,root/'Windows.lean',[f'{v["lo"]} {v["hi"]}' for v in windows],
        windows,check_window,'window endpoint comparison')
    run(lean,leanc,root/'Routes.lean',[str(r['index']) for r in routes],routes,check_route,
        'CRT routes and guards')


if __name__ == '__main__':
    main()
