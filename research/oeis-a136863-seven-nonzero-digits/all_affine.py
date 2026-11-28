from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path
import json
from time import monotonic

from affine import audit


def worker(pattern):
    start=monotonic()
    row=audit(pattern)
    return {**row,'seconds':round(monotonic()-start,3)}


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    patterns=list(product((1,4,7),repeat=3))
    with ProcessPoolExecutor(max_workers=2) as pool, (root/'seven-affine.jsonl').open('w',encoding='utf8') as out:
        for row in pool.map(worker,patterns):
            assert not row['solutions']
            out.write(json.dumps(row)+'\n');out.flush()
            print(row['digits'],row['seconds'],row['counts'],flush=True)
