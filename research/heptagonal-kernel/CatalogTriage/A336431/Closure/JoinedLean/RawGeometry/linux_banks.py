"""Reconstruct the frozen sources, then run the pinned Lean kernel on each normalized window."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

here=Path(__file__).resolve().parent
base=here.parent
work=here.parents[4]
sys.path.insert(0,str(base))
from prepare_tapes import selector, write_tape
from raw_certificate_source import generate


def prepare(plan,exe):
    lib=selector()
    proc=subprocess.run([exe],input="".join(f"{r['band'][0]} {r['band'][1]}\n" for r in plan).encode(),
                        capture_output=True,check=True)
    records=proc.stdout.decode("ascii").split("complete")
    assert len(records)==len(plan)+1 and not records[-1].strip()
    (here/"Reconstructed").mkdir(exist_ok=True)
    for r,record in zip(plan,records):
        l,u=r["band"]; label=r["name"]
        assert label==f"B{l}_{u}"
        layers=[[],[]]
        layer=None
        for line in record.splitlines():
            if line.startswith("layer "):
                layer=int(line.split()[1])
            elif line:
                layers[layer].append(tuple(map(int,line.split())))
        data=write_tape(lib,l,u,layers)
        assert sha256(data).hexdigest()==r["tape_sha256"],label
        tape=here/"Reconstructed"/(label+".packed")
        tape.write_bytes(data)
        src=here/"Reconstructed"/(label+".lean")
        generate(tape,src,label)
        assert sha256(src.read_bytes()).hexdigest()==r["source_sha256"],label
        dest=here/"Banks"/src.name
        dest.parent.mkdir(exist_ok=True)
        if not dest.is_file() or dest.read_bytes()!=src.read_bytes():
            src.replace(dest)


def kernel(src,lean):
    env={**os.environ,"LEAN_PATH":str(work)}
    started=monotonic()
    obj=src.with_suffix(".olean")
    p=subprocess.run([lean,"-j1","-s","65536","-R",work,"-o",obj,src],capture_output=True,
                     env=env,encoding="utf8",timeout=900)
    out=p.stdout+p.stderr
    assert p.returncode==0 and obj.is_file() and "sorryAx" not in out,(src.name,out[-500:])
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    expected=("HeptagonalRawGeometry.Banks."+src.stem+".cert_valid" if src.parent.name=="Banks"
              else "HeptagonalRawGeometry."+{"Core":"append_band","Packed":"verified_append"}[src.stem])
    assert len(entries)==1 and entries[0][0]==expected and set(re.split(r",\s*",entries[0][1].strip())) <= {
        "propext","Classical.choice","Quot.sound"},(src.name,out[-500:])
    return dict(module=src.stem,theorem=expected,axioms=entries[0][1],seconds=round(monotonic()-started,2),
                source_sha256=sha256(src.read_bytes()).hexdigest())


def main(args):
    plan=json.loads((here/"bank-manifest.json").read_bytes())
    if args.limit: plan=plan[:args.limit]
    if os.name=="nt":
        exe=base.parent/"bank_arcs.exe"
    else:
        exe=here/"bank_arcs"
        subprocess.run(["cc","-O2","-std=c11",base.parent/"bank_arcs.c","-o",exe],check=True)
    prepare(plan,exe)
    print("Reconstructed",len(plan),"identical Lean source hashes.",flush=True)
    if args.prepare_only: return
    lean=args.lean
    print(subprocess.check_output([lean,"--version"],text=True),flush=True)
    evidence=[kernel(here/(n+".lean"),lean) for n in ("Core","Packed")]
    order=sorted(plan,key=lambda r:-r["bytes"])
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs=[pool.submit(kernel,here/"Banks"/(r["name"]+".lean"),lean) for r in order]
        for j in jobs:
            evidence.append(j.result())
            (here/"bank-verdicts.json").write_text(json.dumps(evidence,indent=2)+"\n",encoding="utf8")
            if (len(evidence)-2)%20==0: print("kernel checked",len(evidence)-2,flush=True)
    print("Accepted",len(evidence)-2,"distinct normalized tables.",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=3)
    p.add_argument("--limit",type=int)
    p.add_argument("--prepare-only",action="store_true")
    p.add_argument("--lean",default="lean")
    main(p.parse_args())
