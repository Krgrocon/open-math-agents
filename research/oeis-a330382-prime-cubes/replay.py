"""Check the single-file prime-cube proof against the locked Mathlib and Lean versions."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
NAMES = ("passes_mod_three", "excluded_mod_three", "prime_cubes")


def replay(project, lean):
    env = os.environ.copy()
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf8")
    if "version 4.33.1," not in version:
        raise ValueError("Lean 4.33.1 is required")
    libs = []
    for item in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
        dep = project / ".lake/packages" / item["name"]
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=dep, text=True).strip()
        if rev != item["rev"]:
            raise ValueError(f"Unexpected revision for {item['name']}")
        lib = dep / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    if not any((Path(lib) / "Mathlib.olean").is_file() for lib in libs):
        raise ValueError("Fetch the library objects with 'lake exe cache get' first")
    env["LEAN_PATH"] = os.pathsep.join(libs)
    checks = ROOT / "SHA256SUMS.txt"
    if checks.is_file():
        for row in checks.read_text(encoding="utf8").splitlines():
            expected, name = row.split("  ", 1)
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
                raise ValueError(f"Unexpected digest for {name}")
    with tempfile.TemporaryDirectory() as temp:
        shutil.copyfile(ROOT / "Complete.lean", Path(temp) / "Complete.lean")
        result = subprocess.run([lean, "-j1", "-s", "65536", "-o", "Complete.olean", "Complete.lean"],
                                cwd=temp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf8", errors="replace")
        print(version.strip())
        print(result.stdout, end="")
        result.check_returncode()
        if not (Path(temp) / "Complete.olean").is_file():
            raise ValueError("Missing object from fresh compilation")
    for name in NAMES:
        theorem = "PrimeCubeCriterion." + name
        match = re.findall("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if len(match) != 1 or set(match[0].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom report for {theorem}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache-project", type=Path, default=ROOT)
    p.add_argument("--lean", default="lean")
    args = p.parse_args()
    replay(args.cache_project.resolve(), args.lean)
