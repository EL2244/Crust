#!/usr/bin/env python3
"""Runs the programs of this note again and compares what they give with the stored files.

Use: python3 run.py [--write] [--upto SECONDS] [--part I/N] [--with NEED | --without NEED] [--jobs N] [--keep DIR] [FOLDER or FOLDER:WORD ...]
     python3 run.py --list [FOLDER ...]

Each folder with programs has a file runs.toml, with one table for each command:

    [[run]]
    cmd = "python3 calc.py"     the command, run by bash in the folder
    out = "calc.out"            the file that holds what it prints, if any
    writes = ["params.json"]    stored files that it must write, which are removed before it starts
    updates = ["params.json"]   those of them that it reads first, which stay in place
    reads = ["raw/*.jsonl"]     stored measurements that it reads, and that no command gives again
    secs = 3                    its running time on one core, roughly
    times = "ms|cycles"         in lines that match, numbers but sizes are times, and must agree within a factor of ten
    free = "t ="                in lines that match, numbers come from fresh randomness or noise and are not compared
    close = 1e-6                other numbers may differ by this fraction
    needs = ["avx2", "clang"]   processor flags and programs, without which the command is not run
    alone = true                it reads nothing from build/, and may run beside the other commands of its folder

FOLDER:WORD runs the commands that contain WORD, after those that give no file (the builds). --upto leaves out longer commands,
and a short command that reads what these leave in build/ then fails.
The commands of a folder run in turn in a copy of the note, so the tree stays as it is, but for --write, which stores the new outputs
once all commands have ended.
--with keeps the commands that name NEED under needs, with the builds, and --without leaves them out.
--keep leaves the copies in DIR, a folder outside the note that is new, empty or left by an earlier run.
--part takes the I-th of N shares of the folders, of about equal times.
Each command starts from the stored files and from what earlier commands of its folder left in build/.
Under --write it also has their new outputs, and a folder that reads the outputs of another needs a second run.
Every program and every output of a folder must be reached from its commands.
Exit 0: all agree. Exit 1: a command fails, an output differs or a file is not placed. Exit 3: a command could not run here.
"""
import difflib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
KEYS = {"cmd", "out", "writes", "updates", "reads", "secs", "times", "free", "close", "needs", "alone"}
PROGRAM = {".py", ".c", ".h", ".sh"}
OUTPUT = {".out", ".log", ".jsonl"}
APART = {"build", "rust", "target", "__pycache__", ".lake", ".venv"}
NUMBER = re.compile(r"(?<![\w.-])[-+]?(?:\d(?:[\d,_]*\d)?\.?\d*|\.\d+)(?:[eE][-+]?\d+)?|\b(?:inf|nan)\b")
# Sizes, exponents and counts of outcomes are not times, also in a line of times.
BEFORE = re.compile(r"""(2\^| of |['"](bytes|key|honest|bad)['"]: ?)$""")
AFTER = re.compile(r" ?([kMG]?B|bytes|bits|of)\b|-[A-Za-z]")
FLAGS = set(Path("/proc/cpuinfo").read_text().split()) if Path("/proc/cpuinfo").exists() else set()


def settings():
    """One thread, fixed hashing, and the AVX2 code of NumPy and its BLAS, since wider vectors round sums in another order."""
    kept = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "TMPDIR", "RUSTUP_HOME", "CARGO_HOME")}  # programs read other names
    env = dict(kept, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0", PYTHONUNBUFFERED="1", OMP_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1", SOURCE_DATE_EPOCH="0", LC_ALL="C.UTF-8")
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env["PATH"]
    env["TOOLS"] = str((HERE / "../../tools").resolve())
    if found := shutil.which("valgrind-plain"):  # the headers of Valgrind
        env["C_INCLUDE_PATH"] = str(Path(found).resolve().parent.parent / "include")
    try:
        from numpy._core._multiarray_umath import __cpu_dispatch__ as built, __cpu_features__ as has
    except ImportError:
        return env
    if has.get("AVX2") and has.get("FMA3"):
        env.update(NPY_DISABLE_CPU_FEATURES=" ".join(n for n in built if n.startswith("AVX512")), OPENBLAS_CORETYPE="Haswell")
    return env


def value(word):
    try:
        return float(word.replace(",", "").replace("_", ""))
    except ValueError:
        return None


def same_line(old, new, run):
    if old == new:
        return True
    loose = [k for k in ("free", "times") if k in run and re.search(run[k], old) and re.search(run[k], new)]
    if not loose and "close" not in run:
        return False
    between = lambda line: [part.split() for part in NUMBER.split(line)]
    if between(old) != between(new):
        return False
    for m, b in zip(NUMBER.finditer(old), NUMBER.findall(new), strict=True):
        a = m.group()
        x, y = value(a), value(b)
        if a == b or "free" in loose:
            continue
        if x is None or y is None or loose and (BEFORE.search(old[:m.start()]) or AFTER.match(old, m.end())):
            return False
        digit = 10.0 ** -len(a.partition(".")[2]) if "e" not in a.lower() else 0  # one unit of the last printed digit
        if "times" in loose:
            if not (abs(x) + digit <= 10 * (abs(y) + digit) and abs(y) + digit <= 10 * (abs(x) + digit)):
                return False
        elif not abs(x - y) <= run["close"] * max(abs(x), abs(y)):
            return False
    return True


def differ(old, new, run):
    """The lines in which two outputs differ, under the rules of the run."""
    if old == new:
        return []
    try:
        old, new = old.decode().splitlines(), new.decode().splitlines()
    except UnicodeDecodeError:
        return ["the bytes differ"]
    if len(old) != len(new):
        return [l[:200] for l in difflib.unified_diff(old, new, "stored", "new", lineterm="", n=0)][:16]
    bad = [(a, b) for a, b in zip(old, new) if not same_line(a, b, run)]
    return [l[:200] for a, b in bad[:8] for l in ("-" + a, "+" + b)]


def files(folder):
    """The files of a folder, without those of subfolders that have a list of their own."""
    found = []
    for place, inner, names in os.walk(folder):
        inner[:] = [d for d in inner if d not in APART and not (Path(place) / d / "runs.toml").exists()]
        found += [Path(place) / n for n in names]
    return sorted(found)


def load(folder):
    runs = tomllib.loads((folder / "runs.toml").read_text()).get("run", [])
    for run in runs:
        if set(run) - KEYS or "cmd" not in run or "secs" not in run:
            sys.exit(f"{folder}/runs.toml: the table of {run.get('cmd')} needs cmd and secs, and no keys but {sorted(KEYS)}")
        if set(run.get("updates", [])) - set(run.get("writes", [])):
            sys.exit(f"{folder}/runs.toml: the table of {run['cmd']} has files under updates that are not under writes")
    return runs


def unplaced(folders):
    """Programs that no command reaches, by name or through other programs, and outputs that no command gives or reads."""
    programs = {p: p.read_text(errors="replace") for f in folders for p in files(f) if p.suffix in PROGRAM or p.name == "Makefile"}
    named = lambda p, text: re.search(r"(?<![\w.-])" + re.escape(p.name) + r"(?![\w-])", text) or p.suffix == ".py" and re.search(
        r"(?:import|from)\s[^\n]*\b" + re.escape(p.stem) + r"\b|[\"']" + re.escape(p.stem) + r"[\"']", text)
    near = lambda p, folder, text: folder in p.parents or p.parent.name in text
    reached, given = set(), set()
    todo = [(f, run["cmd"]) for f in folders for run in load(f)]
    for f in folders:
        for run in load(f):
            given |= {(f / n).resolve() for n in [*run.get("writes", []), run.get("out", ".")]}
            given |= {p.resolve() for n in run.get("reads", []) for p in f.glob(n)}
    texts = []
    while todo:
        folder, text = todo.pop()
        texts.append((folder, text))
        for p in programs:
            if p not in reached and near(p, folder, text) and (named(p, text) or p.name == "Makefile" and re.search(r"\bmake\b", text)):
                reached.add(p)
                todo.append((p.parent, programs[p]))
    outputs = [p for f in folders for p in files(f) if p.suffix in OUTPUT and p.resolve() not in given]
    return sorted(set(programs) - reached) + outputs


def made(run):
    return [*run.get("writes", []), *([run["out"]] if "out" in run else [])]


def store(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def one(folder, run, copy, env, fresh):
    """Gives pass, FAIL or not run, with the reason. Under --write, fresh gathers the outputs to store, by their place in the note."""
    missing = [n for n in run.get("needs", []) if n not in FLAGS and not shutil.which(n)]
    if missing:
        return "not run", "it needs " + ", ".join(missing)
    place = copy / folder.relative_to(HERE)
    if outside := [n for n in made(run) if not (place / n).resolve().is_relative_to(copy)]:
        return "FAIL", "outside the copy of the note: " + ", ".join(outside)
    for n in run.get("writes", []):
        if n not in run.get("updates", []):
            (place / n).unlink(missing_ok=True)
        elif (place / n).exists():
            os.utime(place / n, ns=(0, 0))
    limit = max(120, 6 * run["secs"])
    job = subprocess.Popen(["bash", "-c", "set -e -o pipefail; " + run["cmd"]], cwd=place, env=env, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        printed, errors = job.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(job.pid, signal.SIGKILL)
        printed, errors = job.communicate()
        errors += f"\nstopped after {limit} s".encode()
    absent = [n for n in run.get("writes", []) if not (place / n).exists() or not (place / n).stat().st_mtime_ns]
    new = {n: b"" if n in absent else (place / n).read_bytes() for n in run.get("writes", [])}
    if "out" in run:
        new[run["out"]] = printed

    def stored(n):
        path = (folder / n).resolve()
        return fresh[path] if path in (fresh or {}) else path.read_bytes() if path.exists() else None

    stray = [n for p in files(place) if (n := str(p.relative_to(place))) not in new and p.read_bytes() != stored(n)]
    for n in [*new, *stray]:  # The next command starts from the stored files.
        if (data := stored(n)) is None:
            (place / n).unlink(missing_ok=True)
        else:
            store(place / n, data)
    if job.returncode == 77:
        return "not run", "the machine is too noisy for this test"
    if job.returncode != 0:
        return "FAIL", f"exit {job.returncode}\n" + (errors or printed).decode(errors="replace")[-800:]
    if stray:
        return "FAIL", "it writes files that its table does not name: " + ", ".join(stray[:8])
    if absent:
        return "FAIL", "it does not write " + ", ".join(absent[:8])
    lines = []
    for n, data in new.items():
        if fresh is not None:
            fresh[(folder / n).resolve()] = data
            (place / n).write_bytes(data)
        elif stored(n) is None:
            lines.append(f"{n} is not stored")
        elif d := differ(stored(n), data, run):
            lines += [n, *d]
    return ("FAIL", "\n".join(lines)) if lines else ("pass", "")


def control():
    """The comparison must refuse a changed digit, a changed word or name, a sign in the place of a number and a time that is far off."""
    no = lambda a, b, **run: bool(differ(a.encode(), b.encode(), run))
    return (no("size 886", "size 887") and no("ok 3 ms", "bad 3 ms", times="ms") and no("3.0 ms", "45 ms", times="ms")
            and not no("3.0 ms", "5.2 ms", times="ms") and no("886 B\n3 ms", "887 B\n3 ms", times="ms") and no("1.00", "1.02", close=1e-3)
            and not no("t = 1.2", "t = -0.3", free="t =") and no("a\nb", "a") and no("886 B, 3 ms", "887 B, 4 ms", times="ms")
            and no("AES128 3 ms", "AES256 3 ms", times="ms") and no("AES-128 3 ms", "AES-256 3 ms", times="ms") and no("128-bit 3 ms", "256-bit 3 ms", times="ms")
            and no("3 ms of 5", "3 ms of #", times="ms") and no("t = 1.2", "t = #", free="t ="))


def main():
    words, options = [], {}
    args = iter(sys.argv[1:])
    for a in args:
        if a in ("--write", "--list"):
            options[a] = True
        elif a in ("--upto", "--jobs", "--keep", "--with", "--without", "--part"):
            options[a] = next(args)
        elif a.startswith("-"):
            sys.exit(__doc__)
        else:
            words.append(a)
    if not control():
        sys.exit("the control of the comparison failed")
    every = sorted(p.parent for p in HERE.rglob("runs.toml") if not APART & set(p.relative_to(HERE).parts))
    chosen = {}
    for w in words or ["."]:
        name, _, word = w.partition(":")
        top = (HERE / name).resolve()
        found = [f for f in every if (f == top or top in f.parents) and any(word in run["cmd"] for run in load(f))]
        if not found:
            sys.exit(f"{w} names no command")
        for f in found:
            chosen.setdefault(f, []).append(word)
    plan = {}
    for f, marks in chosen.items():
        names = lambda run, option: options.get(option) in run.get("needs", [])
        named = lambda run: any(m in run["cmd"] for m in marks) and ("--with" not in options or names(run, "--with"))
        picked = lambda run: named(run) or not ("out" in run or "writes" in run) and "build" in run["cmd"]
        plan[f] = [run for run in load(f) if picked(run) and not names(run, "--without") and run["secs"] <= float(options.get("--upto", "inf"))]
        plan[f] *= any(map(named, plan[f]))
    if "--part" in options:
        i, n = map(int, options["--part"].split("/"))
        shares = [[0, k, {}] for k in range(1, n + 1)]
        for f in sorted(plan, key=lambda f: (-sum(r["secs"] for r in plan[f]), f)):
            least = min(shares)
            least[0] += sum(r["secs"] for r in plan[f])
            least[2][f] = plan[f]
        plan = shares[i - 1][2]
    if "--list" in options:
        for f, runs in plan.items():
            for run in runs:
                print(f"{str(f.relative_to(HERE)):34} {run['secs']:6} s  {run['cmd']}" + (f" > {run['out']}" if "out" in run else ""))
        print(f"{sum(map(len, plan.values()))} commands, {sum(r['secs'] for runs in plan.values() for r in runs) / 3600:.1f} core-hours")
        return 0
    counts = {"pass": 0, "FAIL": 0, "not run": 0}
    for p in unplaced(every):
        if any(f in p.parents for f in plan):
            print(f"{p.relative_to(HERE)}: no command reaches it")
            counts["FAIL"] += 1
    work = Path(options.get("--keep") or tempfile.mkdtemp()).resolve()
    mark = work / ".run.py"
    if work.is_relative_to(HERE) or work.exists() and any(work.iterdir()) and not mark.exists():
        sys.exit("--keep takes a folder outside the note that is new, empty or left by this program")
    work.mkdir(parents=True, exist_ok=True)
    mark.touch()
    env = settings()

    def folder(job):
        f, runs = job
        box = work / (str(f.relative_to(HERE)).replace("/", "-") + f"-{plan[f].index(runs[0])}" * ("alone" in runs[0]))
        shutil.rmtree(box, ignore_errors=True)
        copy = box / HERE.name
        skip = shutil.ignore_patterns("target", ".lake", ".venv", "__pycache__", "build")
        shutil.copytree(HERE, copy, symlinks=True, ignore=lambda at, names: skip(at, names) | ({"lean"} if Path(at) == HERE else set()))
        if any(HERE / "lean" in (f / n).resolve().parents for run in runs for n in made(run)):
            shutil.copytree(HERE / "lean", copy / "lean", symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        elif (HERE / "lean").exists():  # Otherwise the Lean sources are read in place.
            (copy / "lean").symlink_to((HERE / "lean").resolve())
        for other in HERE.parent.iterdir():  # Other notes are read in place.
            if other != HERE:
                (box / other.name).symlink_to(other.resolve())
        fresh = written[plan[f].index(runs[0]), f] = {} if "--write" in options else None
        for run in runs:
            start = time.time()
            verdict, why = one(f, run, copy, env, fresh)
            counts[verdict] += 1
            line = f"{str(f.relative_to(HERE)):34} {run['cmd'][:60]:60} {verdict:8}{time.time() - start:6.0f} s"
            print(line + ("\n    " + why.replace("\n", "\n    ") if why else ""), flush=True)
        if "--keep" not in options:
            shutil.rmtree(box)

    jobs = [(f, [run]) for f in plan for run in plan[f] if "alone" in run]
    jobs += [(f, runs) for f in plan if (runs := [run for run in plan[f] if "alone" not in run])]
    written = {}
    try:
        with ThreadPoolExecutor(int(options.get("--jobs", min(8, os.cpu_count() or 1)))) as pool:
            list(pool.map(folder, sorted(jobs, key=lambda job: -sum(r["secs"] for r in job[1]))))
    finally:  # Only now, since the jobs copy and read the note while they run.
        for _, fresh in sorted(written.items()):
            for path, data in (fresh or {}).items():
                store(path, data)
    if "--keep" not in options:
        shutil.rmtree(work)
    print(", ".join(f"{n} {k}" for k, n in counts.items()))
    return 1 if counts["FAIL"] else 3 if counts["not run"] or not counts["pass"] else 0


if __name__ == "__main__":
    sys.exit(main())
