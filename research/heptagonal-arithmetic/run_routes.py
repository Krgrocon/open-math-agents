"""Verify the declared routes and preserve each successful Linux proof and its dependencies."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile, ZIP_DEFLATED

HERE=Path(__file__).resolve().parent
ROOT=HERE/"source"
CACHE=HERE/"cache"
RUN=ROOT/"CatalogTriage/A336431/Closure/JoinedLean/RawGeometry/BatchKernel/replay_routes.py"
PREFIX="CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.BatchKernel."

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write_verdict(spec,completed,failed):
    data={"profile":spec,"completed":completed,"failed":failed,
          "kernel":subprocess.check_output(["lean","--version"],text=True).strip()}
    (HERE/"verdict.json").write_text(json.dumps(data,indent=2)+"\n")

def main():
    spec=json.loads((HERE/"profile.json").read_bytes())
    names={p for p in spec["sources"]}
    source_zip=HERE/"source.zip"
    if sha(source_zip.read_bytes())!=spec["source_zip_sha256"]:
        raise ValueError("source archive has a different SHA-256")
    with ZipFile(source_zip) as archive:
        if len(archive.namelist())!=len(names) or set(archive.namelist())!=names:
            raise ValueError("unexpected source entries")
        for n in names:
            path=Path(n)
            if path.is_absolute() or ".." in path.parts:
                raise ValueError(n)
            data=archive.read(n)
            if sha(data)!=spec["sources"][n]:
                raise ValueError(n)
            dst=ROOT/path;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
    completed={}; failed=[]
    targets=[(str(j),["--route",str(j),"--stage","adapter"],spec["adapter"]+f".R{j:04d}") for j in spec["routes"]]
    if spec["backend"]=="hybrid":
        targets=[(str(j),["--module",f"Partitioned.R{j:04d}.HybridResult"],f"Partitioned.R{j:04d}.HybridResult")
                 for j in spec["routes"]]
    for r,i in spec.get("slices",[]):
        mod=f"Partitioned.R{r:04d}."+("F" if spec.get("frontier") else "Z")+f"{i:03d}"
        targets.append((f"{r}:{i}",["--module",mod],mod))
    for idx,selection,mod in targets:
        result=subprocess.run([sys.executable,str(RUN),*selection,
            "--backend",("cached" if spec["backend"]=="hybrid" else spec["backend"]),"--jobs","1","--cap-gib","6","--reserve-gib","1.25",
            "--timeout",str(spec["timeout"]),"--cache",str(CACHE)])
        name=PREFIX+mod
        if result.returncode:
            failed.append(idx);write_verdict(spec,completed,failed);continue
        entry=json.loads((CACHE/"records"/(name+".json")).read_bytes())
        obj=CACHE/"objects"/Path(*name.split(".")).with_suffix(".olean")
        log=CACHE/"logs"/(name+".log")
        if (sha(obj.read_bytes())!=entry["object_sha256"] or sha(log.read_bytes())!=entry["log_sha256"]
            or entry["module"]!=name):
            raise ValueError(name)
        completed[str(idx)]={k:entry[k] for k in ["key","source_sha256","object_sha256","log_sha256"]}
        write_verdict(spec,completed,failed)
    with ZipFile(HERE/"checked-cache.zip","w",ZIP_DEFLATED,compresslevel=3) as package:
        for name in ["records","objects","logs"]:
            for f in sorted((CACHE/name).rglob("*")):
                if f.is_file() and not f.name.endswith(".lock"):package.write(f,f.relative_to(CACHE))
    if failed:
        raise SystemExit("Failed routes: "+str(failed))

if __name__=="__main__":
    main()
