"""Replay the positivity and singleton parts of Sun's A336431 Conjecture 1."""
from hashlib import file_digest,sha256
import json
from math import isqrt
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from replay import compile_binary,trial_practical,here
from polygonal_replay import expected_hash,limit

expected=[1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,
          170,179,182,185,191,206,296,362,383,425,437,674,1340,1622,2273,
          2558,3167,5591]

def run(existing=None):
    suffix=".exe" if os.name=="nt" else ""
    with TemporaryDirectory() as td:
        root=Path(td)
        bitmap=root/"practical.bin"
        if existing is None:
            gen=root/("generate"+suffix)
            compile_binary(gen)
            subprocess.run([gen,str(limit),bitmap],stdout=subprocess.DEVNULL,check=True,timeout=1800)
        else:
            os.link(existing,bitmap)
        with bitmap.open("rb") as f:digest=file_digest(f,"sha256").hexdigest()
        if digest!=expected_hash:raise ValueError("practical bitmap differs")
        exe=root/("hepta"+suffix)
        compiler=compile_binary(exe,here/"heptagonal.c")
        if existing is not None:
            while not (here/"result-A373421.json").is_file():time.sleep(1)
        start=time.monotonic()
        answer=json.loads(subprocess.check_output([exe,str(limit),bitmap],timeout=1800))
        elapsed=round(time.monotonic()-start,3)
        if answer["limit"]!=limit:raise ValueError("wrong range")
        deviations=[]
        if answer["fewer_than_two"]!=[[n,1] for n in expected]:
            deviations=sorted(set(map(tuple,answer["fewer_than_two"])) ^ {(n,1) for n in expected})
            print("DEVIATIONS",deviations,flush=True)
        reps={}
        for n,c in answer["fewer_than_two"]:
            b=isqrt(n)+2
            summands=[]
            for j in range(-b,b+1):
                x=n-j*(5*j-3)//2
                if x>0 and trial_practical(x):summands.append([x,j])
            if len(summands)!=c:raise ValueError(("multiplicity disagreement",n,c,summands))
            reps[n]=summands
        answer.update(oeis="A336431",conjecture=1,deviations=deviations,rare_representations=reps,
                      practical_bitmap_sha256=digest,c_source_sha256=sha256((here/"heptagonal.c").read_bytes()).hexdigest(),
                      included_c_source_sha256=sha256((here/"polygonal.c").read_bytes()).hexdigest())
        (here/"result-A336431.json").write_text(json.dumps(answer,indent=2)+"\n","utf8")
        (here/"run-A336431.json").write_text(json.dumps({"c_seconds":elapsed,"compiler":compiler},indent=2)+"\n","utf8")
        print("A336431",len(reps),max(reps),deviations,elapsed,flush=True)
if __name__=="__main__":run(sys.argv[1] if len(sys.argv)==2 else None)
