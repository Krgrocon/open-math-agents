from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
from time import monotonic


if __name__=='__main__':
    parser=argparse.ArgumentParser(description='Replay the independent C search over each of the remaining digit vectors.')
    parser.add_argument('--binary',type=Path,required=True)
    parser.add_argument('--group',choices=['1','4','7','all'],default='all')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args();binary=args.binary.resolve()
    check=subprocess.check_output([binary,'test'],text=True)
    checked=[s for s in check.splitlines() if s.startswith('witness')]
    assert checked and all(s=='witness 0 1 3' for s in checked)
    source=Path(__file__).resolve().with_name('independent_affine.c')
    proof=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),known_root=[0,1,3],runs=[])
    for t in product('147' if args.group=='all' else args.group,'147','147'):
        pattern=''.join(t);start=monotonic()
        run=subprocess.run([binary,pattern],capture_output=True,text=True,check=True)
        rows=run.stdout.splitlines();assert len(rows)==1 and not run.stderr
        data=json.loads(rows[0]);assert data['pattern']==pattern and data['cap']==960 and data['solutions']==0
        assert data['nodes']>0
        data['seconds']=round(monotonic()-start,3)
        proof['runs'].append(data)
        print(pattern, data['nodes'], data['seconds'],flush=True)
        args.out.write_text(json.dumps(proof,indent=2)+'\n',encoding='utf8')
