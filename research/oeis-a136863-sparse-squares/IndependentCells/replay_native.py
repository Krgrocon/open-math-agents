"""Compile finite.c and compare every answer and counter to the recorded transcript."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def replay(binary):
    receipt = json.loads((HERE / "receipt.json").read_text(encoding="utf-8"))
    source = (HERE / "finite.c").read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(source).hexdigest() != receipt["source_lf_sha256"]:
        raise RuntimeError("source hash does not match the recorded native replay")
    for entry in receipt["cases"]:
        s = entry["terms"]
        ceiling = entry["audit"]["ceiling"]
        run = subprocess.run([binary, str(s), str(ceiling)], capture_output=True, text=True, check=True)
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        reference = [json.loads(line) for line in (HERE / f"finite-{s}.jsonl").read_text().splitlines()]
        if rows != reference or rows[-1] != entry["audit"] or [row["witness"] for row in rows[:-1]] != entry["witnesses"]:
            raise RuntimeError(f"disagreement for s={s}, maximum exponent {ceiling}")
        if rows[:-1] != [{"witness": [[0, 1]]}, {"witness": [[0, 1], [1, 7], [3, 1]]}]:
            raise RuntimeError("the exhaustive search returned another primitive root")
        print(f"s <= {s}, exponent <= {ceiling}, solutions {rows[-1]['solutions']}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"), help="C11 compiler command")
    parser.add_argument("--binary", type=Path, help="use an executable already built from finite.c")
    args = parser.parse_args()
    if args.binary:
        replay(args.binary.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / ("finite.exe" if os.name == "nt" else "finite")
            subprocess.run([args.cc, "-std=c11", "-O3", str(HERE / "finite.c"), "-o", str(out)], check=True)
            replay(out)
