"""Verify the distribution, reproduce its arithmetic, and kernel-check each Lean module."""

import argparse
import hashlib
import json
import os
import time
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(args, *, capture=False, env=None, cwd=ROOT):
    completed = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if not capture or completed.returncode:
        print(completed.stdout, end="", flush=True)
    check(completed.returncode == 0, f"Failed with exit {completed.returncode}: {args[0]}")
    return completed.stdout


def integrity():
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        check(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
              f"SHA-256 mismatch: {name}")


def main():
    if not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--arithmetic-only", action="store_true")
    ap.add_argument("--cache-project", type=Path,
                    help="use a Lake project with all the locked dependency repositories and oleans")
    ap.add_argument("--min-free-commit-gib", type=float, default=0,
                    help="on Windows, wait for this much free system commit before each Lean process")
    ap.add_argument("--lean", type=Path, help="Lean executable for --cache-project")
    args = ap.parse_args()
    check(not args.lean or args.cache_project, "--lean requires --cache-project")
    integrity()
    plan = json.loads((ROOT / "proof-manifest.json").read_text(encoding="utf-8"))
    for script in plan["arithmetic"]:
        run([sys.executable, "-I", "-B", str(ROOT / script)])
    print("Arithmetic certificates passed.", flush=True)
    if args.arithmetic_only:
        return
    if args.cache_project:
        project = args.cache_project.resolve()
        env = os.environ.copy()
        lean = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    else:
        project = ROOT
        snippet = "import shutil,os,json;print(json.dumps([shutil.which('lean'),dict(os.environ)]))"
        settings = run(["lake", "env", sys.executable, "-c", snippet], capture=True)
        lean, env = json.loads(settings.splitlines()[-1])
    check(lean, "Pinned Lean executable missing")
    check(f"version {plan['lean']}," in run([lean, "--version"], env=env), "Wrong Lean version")
    packages = project / ".lake/packages"
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    libraries = []
    for entry in lock["packages"]:
        dependency = packages / entry["name"]
        head = run(["git", "rev-parse", "HEAD"], cwd=dependency, capture=True).strip()
        check(head == entry["rev"], f"Wrong {entry['name']} revision: {head}")
        library = dependency / ".lake/build/lib/lean"
        if library.is_dir():
            libraries.append(str(library))
    check((packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
          "Prebuild mathlib. Run 'lake exe cache get' in the extracted project.")
    for library in libraries:
        for name in plan["modules"]:
            rel = Path(*name.split(".")).with_suffix(".olean")
            check(not (Path(library) / rel).exists(), f"Local module shadows an external one: {name}")
    with tempfile.TemporaryDirectory(prefix="olean-") as directory:
        env["LEAN_PATH"] = os.pathsep.join([directory, *libraries])
        for name in plan["modules"]:
            rel = Path(*name.split("."))
            obj = (Path(directory) / rel).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            if args.min_free_commit_gib and os.name == "nt":
                import ctypes
                while True:
                    status = (ctypes.c_ulonglong * 8)()
                    status[0] = ctypes.sizeof(status)
                    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(status):
                        raise ctypes.WinError()
                    if status[4] >= args.min_free_commit_gib * 2**30:
                        break
                    time.sleep(5)
            print(f"Compiling {name}", flush=True)
            output = run([lean, "-j1", "-s", "32768", "-R", ".", "-o",
                          str(obj), str(rel.with_suffix(".lean"))], env=env)
            for theorem in plan["theorems_by_module"].get(name, []):
                pattern = "'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]"
                found = re.findall(pattern, output)
                expected = {"propext", "Classical.choice", "Quot.sound"}
                check(len(found) == 1 and {v.strip() for v in found[0].split(",")} == expected,
                      f"Unexpected axiom report for {theorem}")
                print(f"Kernel checked {theorem}", flush=True)
    print(f"Rebuilt {len(plan['modules'])} local Lean modules in isolation.", flush=True)


if __name__ == "__main__":
    main()
