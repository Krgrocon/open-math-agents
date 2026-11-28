"""Check the release digests and independently replay the six integer certificates."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT=Path(__file__).resolve().parent


def run(folder,script,*args):
    r=subprocess.run([sys.executable,'-I','-B','-X','utf8',script,*args],cwd=folder,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(r.stdout.decode('utf8',errors='replace'))
    return r.stdout


def main():
    for entry in (ROOT/'SHA256SUMS.txt').read_text(encoding='ascii').splitlines():
        digest,name=entry.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(f'File digest mismatch for {name}')
    with tempfile.TemporaryDirectory() as td:
        scratch=Path(td)
        for family in ('Orders4and8','Order5','Orders6and10','Order7'):
            box=scratch/family
            box.mkdir()
            for p in (ROOT/family).iterdir():
                if p.suffix in {'.py','.json'}: shutil.copyfile(p,box/p.name)
            if family=='Orders4and8':
                run(box,'check.py','--verify')
                run(box,'independent.py')
            elif family=='Order5':
                actual=json.loads(run(box,'verify.py'))
                if actual!=json.loads((box/'certificate.json').read_bytes()):
                    raise ValueError('Pentagonal certificate mismatch')
            else:
                run(box,'verify.py')
                run(box,'independent.py')
            print(f'{family} passed.',flush=True)
    print('All six ordinary polygonal orders passed.')


if __name__=='__main__':
    main()
