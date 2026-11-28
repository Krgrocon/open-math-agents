"""Replay the A237721 finite prime-pair theorem inside the pinned Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT=Path(__file__).resolve().parent
OUT=ROOT/".lake/build/lib/lean"
LOG=ROOT/".check"
STANDARD={"propext","Classical.choice","Quot.sound"}
FINAL="A237721Net.Cover.finite_supply"

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--resume",action="store_true",help="Reuse a module from this exact source and its dependency chain.")
    args=ap.parse_args()
    record=json.loads((ROOT/"modules.json").read_text("utf8"))
    LOG.mkdir(exist_ok=True)
    env=dict(os.environ)
    env["LEAN_PATH"]=str(OUT)+os.pathsep+env.get("LEAN_PATH","")
    chain=hashlib.sha256(record["mathlib"].encode())
    for module in record["modules"]:
        name=module["module"]
        rel=Path(*name.split("."))
        src=(ROOT/rel).with_suffix(".lean")
        dst=(OUT/rel).with_suffix(".olean")
        dst.parent.mkdir(parents=True,exist_ok=True)
        digest=hashlib.sha256(src.read_bytes()).hexdigest()
        if digest!=module["source_sha256"]:
            raise SystemExit(f"Source mismatch in {name}")
        chain.update(digest.encode())
        stamp=LOG/(name+".stamp")
        log=LOG/(name+".log")
        if args.resume and dst.is_file() and stamp.is_file() and stamp.read_text().strip()==chain.hexdigest():
            print("Reusing",name,flush=True)
            continue
        started=time.monotonic()
        with log.open("w",encoding="utf8") as f:
            test=subprocess.run(["lean","-j1","-s","65536","-R",str(ROOT),"-o",str(dst),str(src)],
                cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
        text=log.read_text("utf8")
        if test.returncode or "sorryAx" in text:
            raise SystemExit(f"Failed {name}\n{text}")
        for used in re.findall(r"depends on axioms: \[([^\]]*)\]",text):
            if set(filter(None,map(str.strip,used.split(","))))-STANDARD:
                raise SystemExit(f"Unexpected axioms in {name}: {used}")
        if name.endswith(".Complete") and f"'{FINAL}' depends on axioms:" not in text:
            raise SystemExit("Final theorem audit is missing")
        stamp.write_text(chain.hexdigest()+"\n")
        print(f"Checked {name} in {time.monotonic()-started:.1f}s",flush=True)
    print((LOG/(record["modules"][-1]["module"]+".log")).read_text("utf8"),end="")

if __name__=="__main__":
    main()

