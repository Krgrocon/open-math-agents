"""Check one complete period of the ten unhandled quadratic residue tests."""
from concurrent.futures import ThreadPoolExecutor
from math import prod
from pathlib import Path
import argparse
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASELINE = 10**10
PRIMES = (3,7,11,13,17,19,23,29,31,37)
PERIOD = prod(PRIMES)
BOUND = BASELINE + PERIOD


def run(binary, alternative=False):
    cases = [(BASELINE+1,4*BASELINE,13),(4*BASELINE+1,16*BASELINE,14),
             (16*BASELINE+1,BOUND,15)]
    def check(case):
        lo,hi,a = case
        args = [str(binary), str(lo), str(hi), str(a+int(alternative)), str(int(alternative))]
        result = json.loads(subprocess.check_output(args, text=True))
        if (result["lo"],result["hi"],result["base"]) != (lo,hi,2**(a+int(alternative))):
            raise ValueError("incorrect case reported")
        return result
    with ThreadPoolExecutor(3) as pool:
        cases = list(pool.map(check,cases))
    count = sum(case["checked"] for case in cases)
    if count != prod((p-1)//2 for p in PRIMES):
        raise ValueError("enumeration count disagrees with CRT")
    receipt = {"through": BOUND, "crt_period": PERIOD, "complement_count":count,"parts":cases}
    print(json.dumps(receipt), flush=True)
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary",type=Path,required=True)
    parser.add_argument("--alternative",action="store_true")
    parser.add_argument("--record",type=Path)
    args=parser.parse_args()
    receipt=run(args.binary.resolve(),args.alternative)
    if args.record:
        args.record.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
