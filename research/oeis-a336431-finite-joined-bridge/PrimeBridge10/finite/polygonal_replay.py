"""Replay five exhaustive searches on the SHA-256-bound shared practical bitmap."""
from hashlib import file_digest,sha256
import json
from pathlib import Path
from math import isqrt
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from replay import compile_binary, trial_practical, here

targets={15:("A373633",1486748),9:("A373611",325808),11:("A373615",105712),
         14:("A373617",106878),5:("A373421",2671)}
limit=10**10
expected_hash="572c2a3e99efee51d1d97f272ed140b5d16c1947b26651f3449a6775c29a98b5"

def check_exception(n,order):
    k=0
    while (poly:=k*((order-2)*k-(order-4))//2)<n:
        if trial_practical(n-poly):raise ValueError(("false exception",order,n,k,poly))
        k+=1
    return k

def run():
    suffix=".exe" if os.name=="nt" else ""
    with TemporaryDirectory() as td:
        root=Path(td)
        gen=root/("generate"+suffix)
        scan=root/("scan"+suffix)
        bitmap=root/"practical.bin"
        compile_binary(gen)
        compiler=compile_binary(scan,here/"polygonal.c")
        previous=json.loads((here/f"result-{limit}.json").read_bytes())
        base=json.loads(subprocess.check_output([gen,str(limit),bitmap],timeout=1800))
        if any(base[k]!=previous[k] for k in base):raise ValueError("base result differs")
        with bitmap.open("rb") as f:digest=file_digest(f,"sha256").hexdigest()
        if digest!=expected_hash:raise ValueError("practical bitmap differs")
        print("verified bitmap "+digest,flush=True)
        for order,(oeis,claimed) in targets.items():
            start=time.monotonic()
            answer=json.loads(subprocess.check_output([scan,str(limit),str(order),bitmap],timeout=1800))
            seconds=round(time.monotonic()-start,3)
            if answer["limit"]!=limit or answer["order"]!=order:raise ValueError("unsolicited range")
            exceptions=answer["exceptions"]
            if exceptions!=sorted(set(exceptions)) or answer["exception_count"]!=len(exceptions):
                raise ValueError("ill-formed exception list")
            if order==5 and exceptions!=previous["exceptions"]:raise ValueError("pentagonal checks disagree")
            above=[x for x in exceptions if x>claimed]
            if above: print("LATE EXCEPTION CANDIDATES",oeis,above,flush=True)
            pairs=sum(check_exception(n,order) for n in exceptions)
            answer.update(oeis=oeis,claimed_maximum=claimed,above_claimed_maximum=above,
                          independent_exception_remainders=pairs,practical_bitmap_sha256=digest,
                          c_source_sha256=sha256((here/"polygonal.c").read_bytes()).hexdigest())
            (here/f"result-{oeis}.json").write_text(json.dumps(answer,indent=2)+"\n","utf8")
            (here/f"run-{oeis}.json").write_text(json.dumps({"c_seconds":seconds,"compiler":compiler},indent=2)+"\n","utf8")
            print(oeis,order,seconds,len(exceptions),max(exceptions),above,pairs,flush=True)

if __name__=="__main__":run()
