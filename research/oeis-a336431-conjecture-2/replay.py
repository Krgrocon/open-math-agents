"""Check the archive, regenerate the arithmetic, and replay the standalone Lean proof."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path,
                        help="pinned formal-conjectures checkout with Mathlib available")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    manifest = json.loads((base/"manifest.json").read_text(encoding="utf8"))
    for row in manifest["files"]:
        actual = hashlib.sha256((base/row["name"]).read_bytes()).hexdigest()
        if actual != row["sha256"]:
            raise SystemExit(f"Hash mismatch: {row['name']}")
    subprocess.run([sys.executable, "-X", "utf8", base/"verify_pentagonal.py"], check=True)
    if args.project is None:
        print("Integrity and exact arithmetic passed. Supply --project DIR to replay Lean.")
        raise SystemExit(0)
    project = args.project.resolve()
    revision = subprocess.check_output(["git","rev-parse","HEAD"], cwd=project, text=True).strip()
    if revision != manifest["formal_conjectures"]:
        raise SystemExit("The checkout has an unexpected formal-conjectures revision.")
    command = [args.lake,"env","lean","-j1","-s","65536",str(base/"A336431ConjectureTwo.lean")]
    result = subprocess.run(command, cwd=project, capture_output=True, encoding="utf8")
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    if result.returncode or manifest["audit"] not in result.stdout or "sorryAx" in result.stdout:
        raise SystemExit("Lean replay failed or the axiom audit did not match.")
    print("Verified SunPentagonal.conjecture_two.")
