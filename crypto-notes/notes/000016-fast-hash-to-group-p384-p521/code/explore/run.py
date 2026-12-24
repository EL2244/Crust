#!/usr/bin/env python3
"""Runs every program of this folder and compares its output with results/explore/.

    python3 code/explore/run.py [NAME ...]            check (all programs by default)
    python3 code/explore/run.py --update [NAME ...]   rewrite the stored outputs
"""
import concurrent.futures
import difflib
import os
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
STORED = HERE.parent.parent / "results" / "explore"
LIBRARIES = {"run", "curves", "counted", "programs"}


def run(name):
    return subprocess.run([sys.executable, str(HERE / f"{name}.py")], capture_output=True, text=True)


def main():
    update = "--update" in sys.argv
    names = [a for a in sys.argv[1:] if a != "--update"]
    names = names or sorted(f.stem for f in HERE.glob("*.py") if f.stem not in LIBRARIES)
    failed = False
    with concurrent.futures.ThreadPoolExecutor(min(4, os.cpu_count())) as pool:
        for name, done in zip(names, pool.map(run, names)):
            stored = STORED / f"{name}.txt"
            if done.returncode == 0 and update:
                STORED.mkdir(parents=True, exist_ok=True)
                stored.write_text(done.stdout)
            want = stored.read_text() if stored.exists() else ""
            ok = done.returncode == 0 and done.stdout == want
            print("ok  " if ok else "FAIL", name)
            if not ok:
                failed = True
                sys.stdout.write(done.stderr)
                sys.stdout.writelines(difflib.unified_diff(
                    want.splitlines(True), done.stdout.splitlines(True), "stored", "now"))
    print("FAIL" if failed else "PASS")
    return failed


if __name__ == "__main__":
    sys.exit(main())
