"""Cross-check every normalized band by an independent exact-valuation partition."""
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,time
from verify_residual_phase import layers


def run(exe, intervals):
    dig=sha256();start=time.perf_counter();done=0
    for lo,hi in sorted(intervals):
        raw=subprocess.check_output([exe],input=f'{lo} {hi}\n'.encode('ascii'))
        vals=[]
        for line in raw.splitlines():
            if line.startswith(b'layer '):vals.append([])
            elif line!=b'complete':vals[-1].append(tuple(map(int,line.split())))
        if vals!=layers(lo,hi):raise ValueError((lo,hi,'arc disagreement'))
        dig.update(f'{lo} {hi}\n'.encode('ascii'));dig.update(raw.replace(b'\r\n',b'\n'));done+=1
        if done%250==0:print(done,round(time.perf_counter()-start,1),flush=True)
    return {'unique_normalized_bands':done,'hash':dig.hexdigest(),'seconds':round(time.perf_counter()-start,2)}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--binary',type=Path,required=True);p.add_argument('--joins',type=Path,required=True)
    p.add_argument('--record',type=Path,required=True);a=p.parse_args(); pairs=set()
    bases={(l,l+250,21) for l in range(62500,125000,250)}
    for f in a.joins.glob('*.json'):
        x=json.loads(f.read_bytes());h=x['h']
        for band in x['bands']:
            bases.add((band['l'],band['u'],h))
    for l,u,h in bases:
        for j in range(12):
            q=5**j;e=q.bit_length()-1+int(q*q>2**(2*(q.bit_length()-1)+1))
            if e>h:break
            pairs.add((l*2**e//q,(u*2**e+q-1)//q))
    a.record.write_text(json.dumps(run(a.binary.resolve(),pairs),indent=2)+'\n',encoding='utf8')
