"""Compile the C11 verifier, hash the complete bitmap, and independently audit its output."""
import argparse
from datetime import datetime,timezone
import hashlib
import json
from math import isqrt
from pathlib import Path
import os
import platform
import random
import shutil
import subprocess
import tempfile
import time

here=Path(__file__).resolve().parent
source=here/"pentagonal.c"
expected=[10,15,22,27,103,114,186,244,494,619,1154,1854,2671]

def compile_binary(output, c_source=source):
    cc=os.environ.get("CC") or shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    flags=[]
    lean_tool=os.environ.get("A373421_LEAN_TOOLCHAIN")
    if os.name=="nt" and (lean_tool or not cc):
        tool=Path(lean_tool) if lean_tool else here.parents[2]/"lean-tools/lean-4.33.1-windows"
        cc=tool/"bin/clang.exe"
        flags=[f"--sysroot={tool}",f"-I{tool}/include/clang",f"-L{tool}/lib",
               "-fuse-ld=lld","-DLEAN_CLANG_NO_CRT_HEADERS"]
    if not cc:raise RuntimeError("a C11 compiler is required")
    subprocess.run([cc,*flags,"-O3","-std=c11","-Wall","-Wextra","-Werror",
                    c_source,"-o",output],check=True)
    return subprocess.check_output([cc,"--version"],text=True).splitlines()[0]

def trial_practical(n):
    if n==1:return True
    if n<=0 or n%2:return False
    product_sum=1
    left=n
    q=2
    while q*q<=left:
        if left%q==0:
            if q>product_sum+1:return False
            power=1
            while left%q==0:
                left//=q
                power*=q
            product_sum*=((power*q-1)//(q-1))
        q=3 if q==2 else q+2
    return left<=product_sum+1

def subset_practical(n):
    sums=1
    for d in range(1,n+1):
        if n%d==0:sums|=sums<<d
    return sums%(1<<(n+1))==(1<<(n+1))-1

def pent(k):return k*(3*k-1)//2

def verify(limit):
    with tempfile.TemporaryDirectory() as folder:
        root=Path(folder)
        exe=root/("pentagonal.exe" if os.name=="nt" else "pentagonal")
        bitmap=root/"practical.bin"
        compiler=compile_binary(exe)
        started=datetime.now(timezone.utc).isoformat()
        t=time.monotonic()
        result=json.loads(subprocess.check_output([exe,str(limit),bitmap],timeout=1800))
        seconds=round(time.monotonic()-t,3)
        if result["limit"]!=limit or bitmap.stat().st_size!=8*(limit//64+1):
            raise ValueError("wrong inclusive range or bitmap length")
        with bitmap.open("rb") as f:bitmap_sha=hashlib.file_digest(f,"sha256").hexdigest()
        with bitmap.open("rb") as f:
            prefix=f.read((min(100000,limit)//8)+1)
            for n in range(min(100000,limit)+1):
                if (prefix[n//8]>>(n%8))&1!=trial_practical(n):
                    raise ValueError(("prefix bit",n))
            sample=random.Random(373421).sample(range(1,limit+1),min(limit,5000))
            for n in sample:
                f.seek(n//8)
                if (f.read(1)[0]>>(n%8))&1!=trial_practical(n):
                    raise ValueError(("sample bit",n))
        if result["exceptions"]!=[n for n in expected if n<=limit]:
            raise ValueError(("different exception set",result))
        tested=sum(1 for n in result["exceptions"] for k in range(isqrt(2*n)+2) if pent(k)<n)
        for n in result["exceptions"]:
            k=0
            while pent(k)<n:
                if subset_practical(n-pent(k)):raise ValueError(("false exception",n,k))
                k+=1
        if result["late_covered"]+result["exception_count"]!=result["fallbacks"]:
            raise ValueError("fallback counts do not reconcile")
        stamp={"start_utc":started,"c_seconds":seconds,"platform":platform.platform(),"compiler":compiler}
        return {**result,"practical_bitmap_sha256":bitmap_sha,"practical_bitmap_bytes":bitmap.stat().st_size,
                "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
                "independent_exception_pairs":tested,"independent_trial_prefix":min(100000,limit),
                "independent_trial_sample":len(sample)},stamp

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("limit",type=int,nargs="?",default=10**9)
    args=p.parse_args()
    if not 1<=args.limit<=10**10:raise SystemExit("1 <= limit <= 10^10 required")
    result,stamp=verify(args.limit)
    out=here/f"result-{args.limit}.json"
    out.write_text(json.dumps(result,indent=2)+"\n","utf8")
    out.with_name(f"run-{args.limit}.json").write_text(json.dumps(stamp,indent=2)+"\n","utf8")
    print(json.dumps({**result,**stamp}),flush=True)
