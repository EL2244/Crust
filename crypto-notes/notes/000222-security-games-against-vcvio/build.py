#!/usr/bin/env python3
"""build.py WORLD [MODULE ...]: compiles the modules (by default those of claims.txt) and all that they import from here and the notes.

A world is a list of source folders (worlds.toml); notes that use the same module names lie in different worlds.
Mathlib and VCVio come from the Lake package of this folder, or from PACKAGES (a LEAN_PATH) if it is set.
"""
import hashlib, os, re, shutil, subprocess, sys, threading, tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
name, *targets = sys.argv[1:]
world = tomllib.loads((HERE / "worlds.toml").read_text())[name]
out = HERE / ".build" / name
packages = os.environ.get("PACKAGES") or subprocess.run(
    ["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, check=True, capture_output=True, text=True).stdout.strip()
pins = (HERE / "lean-toolchain").read_bytes(), (HERE / "lake-manifest.json").read_bytes(), packages
env = os.environ | {"LEAN_PATH": f"{out}:{packages}"}
pool, jobs = ThreadPoolExecutor(1000), {}
slots = threading.Semaphore(int(os.environ.get("JOBS", os.cpu_count())))


def compile(module, folder, options, source, imports):
    keys = [j.result() for j in imports]
    key = hashlib.sha256(repr((source.read_bytes(), options, keys, pins)).encode()).hexdigest()
    olean = out / (module.replace(".", "/") + ".olean")
    kept = HERE / ".build" / "objects" / f"{module}-{key}"  # worlds share what they compile alike
    files = lambda: olean.parent.glob(olean.stem + ".*")
    olean.parent.mkdir(parents=True, exist_ok=True)
    for f in files():
        f.unlink()
    if kept.exists():
        for f in kept.iterdir():
            os.link(f, olean.parent / f.name)
        return key
    with slots:
        r = subprocess.run(["lean", "--tstack=400000", "-Dlinter.all=false", *options, "-R", folder, "-o", olean, source],
                           cwd=HERE, env=env, capture_output=True, text=True)
    if r.returncode or folder == HERE:
        print(r.stdout + r.stderr, end="")
    if r.returncode:
        raise SystemExit(f"FAIL {module}")
    new = kept.with_name(f"{kept.name}.{os.getpid()}")
    new.mkdir(parents=True)
    for f in files():
        os.link(f, new / f.name)
    try:
        new.rename(kept)
    except OSError:  # another run has kept the same module
        shutil.rmtree(new)
    print("built", module, flush=True)
    return key


def visit(module):
    if module not in jobs:
        jobs[module] = None
        for entry in [{"path": ".", "options": ["autoImplicit=false"]}] + world["folders"]:
            folder = Path(os.path.normpath(HERE / entry["path"]))
            source = folder / (module.replace(".", "/") + ".lean")
            if source.exists():
                head = re.findall(r"^(?:public )?import (\S+)", source.read_text(), re.M)
                imports = [j for j in map(visit, head) if j]
                options = [o if o.startswith("-") else f"-D{o}" for o in entry.get("options", [])]
                jobs[module] = pool.submit(compile, module, folder, options, source, imports)
                break
    return jobs[module]


def claimed():
    """The modules that claims.txt names under the parts built in this world."""
    parts = re.split(r"^part ", (HERE / "claims.txt").read_text(), flags=re.M)
    return [m for p in parts[1:] if p.split()[1].endswith(f"/{name}") for m in re.findall(r"^(?:claim|witness) (\S+)", p, re.M)]


sys.setrecursionlimit(100000)
for job in [visit(t) or sys.exit(f"no module {t}") for t in targets or claimed()]:
    job.result()
print("PASS", name)
