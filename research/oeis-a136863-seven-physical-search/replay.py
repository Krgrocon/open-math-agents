"""Rebuild and check both independent full 960-exponent searches."""
import argparse
import hashlib
import json
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
DATA=ROOT/'LeadingOne'


def checked(args,cwd=DATA):
    run=subprocess.run(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                       text=True,encoding='utf8',errors='replace')
    if run.returncode:raise RuntimeError(run.stderr[-4000:]+run.stdout[-4000:])
    return run.stdout


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cc',default=os.environ.get('CC'))
    cli.add_argument('--clang-sysroot',type=Path,help='optionally use clang supplied with a Windows Lean toolchain')
    cli.add_argument('--loose',action='store_true',help='also check 633,434,655 terminal positions in the 384 bound')
    args=cli.parse_args()
    for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
        digest,name=line.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError('File digest mismatch: '+name)
    cc=[args.cc or shutil.which('cc') or shutil.which('clang') or 'cc']
    if args.clang_sysroot:
        s=args.clang_sysroot.resolve()
        cc=[s/'bin/clang.exe',f'--sysroot={s}',f'-L{s}/lib','-fuse-ld=lld','-DLEAN_CLANG_NO_CRT_HEADERS']
    expected=json.loads((DATA/'tangent-result.json').read_bytes())
    if json.loads(checked([sys.executable,'-I','-B','tangent.py']))!=expected:
        raise RuntimeError('Suffix calculation mismatch')
    print('Passed the 39-node linear test and 72-node exact low-suffix search.',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp); den=tmp/'LeadingOne';den.mkdir()
        for n in ['slopes.py','units.py']:shutil.copyfile(DATA/n,den/n)
        shutil.copyfile(ROOT/'sparse.py',tmp/'sparse.py')
        for n in ['slopes.py','units.py']:checked([sys.executable,'-I','-B',n],cwd=den)
        for n in ['slopes.json','unit-survivors.json']:
            if json.loads((den/n).read_bytes())!=json.loads((DATA/n).read_bytes()):
                raise RuntimeError('Grade certificate differs: '+n)
        print('Reproduced the supplementary integer grade classification.',flush=True)
        for stem,record in [('scan','scan-960.json'),('seven','seven-960.json')]:
            exe=tmp/(stem+('.exe' if os.name=='nt' else ''))
            checked([*cc,'-std=c11','-O3',DATA/(stem+'.c'),'-o',exe])
            actual=json.loads(checked([exe,'960','2','480']))
            if actual!=json.loads((DATA/record).read_bytes()) or actual['solutions']!=0:
                raise RuntimeError('Unexpected exhaustive transcript: '+stem)
            print(stem+' '+json.dumps(actual,separators=(',',':')),flush=True)
            if args.loose and stem=='scan':
                out=json.loads(checked([exe,'384','2','192','loose']))
                ref=json.loads((DATA/'scan-384.json').read_bytes())
                if out.pop('early_bottom_hit')!=0 or out!=ref:raise RuntimeError('Loose sweep mismatch')
                print('Passed the separate 384-exponent weak-pruning sweep.',flush=True)
    print('Both full seven-digit searches passed.',flush=True)


if __name__=='__main__':main()
