"""Convert a certified aperture tape to a small-import Lean kernel certificate."""
from pathlib import Path
import argparse
import struct
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from coverage_probe import MASTER,arc_rows,certified_sides,replay
from make_depth_example import write_if_changed

prefix="CatalogTriage.A336431.Closure.JoinedLean.RawGeometry"


def words(values,size,block):
    def record(vs):
        n=sum(v<<(size*i) for i,v in enumerate(vs))
        return f"({len(vs)},0x{n:x})"
    return "["+",".join(record(values[i:i+block]) for i in range(0,len(values),block))+"]"


def read_chunks(data,begin,level,limit):
    start=lo=0
    batch=[]
    cost=0
    pos=begin
    result=[]
    while lo<MASTER:
        stop,count=struct.unpack_from("<II",data,pos)
        pos+=8
        codes=data[pos:pos+level*count];pos+=len(codes)
        if batch and (cost+count*level>limit or len(batch)>=64):
            result.append((start,lo,batch));start=lo;batch=[];cost=0
        batch.append((lo,stop,count,codes));cost+=count*level
        lo=stop
    if batch:result.append((start,lo,batch))
    return pos,result


def generate(file,destination,label,limit=384):
    data=file.read_bytes()
    expected_holes=replay(data)
    magic,l,u=struct.unpack_from("<4sII",data)
    assert magic==b"DEP1"
    rows=[(e,f,i,b) for e,f,i,b,_ in certified_sides(l,u)]
    output=[f"import {prefix}.Packed","",f"namespace HeptagonalRawGeometry.Banks.{label}","",
            "set_option maxRecDepth 65536","set_option maxHeartbeats 0","set_option Elab.async false",
            "def rows : Array Row := #["+",".join(f"⟨{e},{f},{v},{str(b).lower()}⟩" for e,f,v,b in rows)+"]",
            "def sides : Array Side := #["+",".join(f"⟨{d},{x},{y}⟩" for d,x,y in arc_rows(l,u))+"]",""]
    pos=12
    sizes=[]
    for level,name in ((1,"one"),(2,"two")):
        flag="true" if level==2 else "false"
        pos,chunks=read_chunks(data,pos,level,limit)
        sizes.append(len(chunks))
        full=[]
        for j,(start,finish,batch) in enumerate(chunks):
            labelj=f"{name}{j:03}"
            headers=[stop+(count<<32) for _,stop,count,_ in batch]
            codes=b"".join(c for *_,c in batch)
            gaps=[(a,b) for a,b,c,_ in batch if not c]
            full.extend(gaps)
            gap_input="["+",".join(f"({a},{b})" for a,b in gaps)+"]"
            output += [f"private def {labelj} := packed {flag} {words(headers,64,8)} {words(codes,8,40)}",
                f"private def {labelj}g : List (Int×Int) := {gap_input}",
                f"private theorem {labelj}ok : verified {flag} sides {start} {finish} {labelj} {labelj}g := by",
                "  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩",""]
        assert full==expected_holes[level-1]
        nodes=[(f"{name}{j:03}",start,finish) for j,(start,finish,_) in enumerate(chunks)]
        tier=0
        while len(nodes)>1:
            joined=[]
            for j in range(0,len(nodes),2):
                a,l0,m=nodes[j]
                if j+1==len(nodes):joined.append((a,l0,m));continue
                b,m1,u0=nodes[j+1];assert m==m1
                tag=f"{name}T{tier}_{j//2}"
                output.extend([f"private def {tag} := {a}++{b}",f"private def {tag}g := {a}g++{b}g",
                    f"private theorem {tag}ok : verified {flag} sides {l0} {u0} {tag} {tag}g := verified_append {a}ok {b}ok"])
                joined.append((tag,l0,u0))
            nodes=joined;tier+=1
        tag,l0,u0=nodes[0];assert (l0,u0)==(0,MASTER)
        output.extend([f"def {name} := {tag}",f"def {name}Gaps := {tag}g",
            f"private theorem {name}OK : verified {flag} sides 0 {MASTER} {name} {name}Gaps := {tag}ok",""])
    assert pos==len(data)
    output.extend([f"def cert : Certificate := ⟨{l},{u},rows,sides,one,two,oneGaps,twoGaps⟩",
        "theorem cert_valid : cert.Valid :=",
        "  ⟨by decide +kernel,by decide +kernel,oneOK.2.1,twoOK.2.1,oneOK.2.2,twoOK.2.2⟩",
        f"end HeptagonalRawGeometry.Banks.{label}",
        f"#print axioms HeptagonalRawGeometry.Banks.{label}.cert_valid",""])
    destination.parent.mkdir(parents=True,exist_ok=True)
    write_if_changed(destination,"\n".join(output))
    return dict(band=[l,u],bytes=len(data),chunks=sizes,source=destination.stat().st_size)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("tape",type=Path);p.add_argument("name");p.add_argument("--limit",type=int,default=384)
    options=p.parse_args()
    print(generate(options.tape,here/"Banks"/(options.name+".lean"),options.name,options.limit),flush=True)
