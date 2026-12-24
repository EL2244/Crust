#!/usr/bin/env python3
"""mutants.py [--check | PATTERN]  shows that the ties refuse the mutants of the crates that only a tie refuses. Run in the note's folder.

These mutants stand in mutants-survivors.txt under a line "# elsewhere: ..." that names a module of VrfRefine. Each is applied to a copy
of the crates and translated, and the named module must then fail. With no change, the named modules must pass. A proof can fail on the
form of the code alone, so a failure shows that a proof reads the changed code, and not that a claim is false.
With RECORD=1 the outcome is stored as results/mutants-ties.txt, and --check fails unless that record was made from the present list.
PATTERN picks mutants of mutants.toml by name, builds the modules of all listed theorems on the crate, and prints those that fail.
lean/ties must be built first. JOBS is the number of mutants at a time. LEAN_BUILD may name a program that takes a folder and modules
in place of lake build, and prints "- MODULE" for each failure."""
import os, queue, re, shutil, subprocess, sys, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

NOTE, RECORD = Path.cwd(), "results/mutants-ties.txt"
TIES, TOOLS = NOTE / "lean" / "ties", NOTE.parent.parent / "tools"
sys.dont_write_bytecode = True
sys.path[:0] = [str(TOOLS / "mutate"), str(TOOLS / "check")]
import mutate, record

SETS = tomllib.loads(Path("mutants.toml").read_text())
CRATES = [config["cargo"] for config in SETS.values()]
FILES = ["rust-toolchain.toml", *(f"{c}/{x}" for c in CRATES for x in ("Cargo.toml", "translate.toml", "src")),
         *(f"lean/ties/{x}" for x in ("translate.py", "test/mutants.py", "VrfRust", "VrfRefine")), "!*/TOPS.txt", "!*/Witness*"]


def listed():
    """The lines of mutants-survivors.txt that name mutants, each with its module."""
    found, module = {}, None
    for line in Path("mutants-survivors.txt").read_text().splitlines():
        if not line or re.match(r"# \w+: ", line):
            module = re.match(r"# elsewhere: .*?\b(VrfRefine(?:\.\w+)+)", line)
        elif module and line[0] != "#":
            found[line] = module[1]
    return found


def footing():
    """The list, as the record holds it. A mutant written by hand comes with a hash of its text."""
    hand = {f"{change[0]} by hand: {name}": change for config in SETS.values() for name, change in config.get("hand", {}).items()}
    return [f"listed\t{line}\t{module}\t{mutate.stamp(hand.get(line))}" for line, module in listed().items()]


def tops(crate):
    toml = tomllib.loads(Path(crate, "translate.toml").read_text())
    lists = [p for m in [toml, *toml.get("more", [])] for p in (TIES / "VrfRefine" / m["module"]).rglob("TOPS.txt")]
    return sorted({x.split()[1] for p in lists for x in p.read_text().splitlines() if x and x[0] != "#"})


def lay(root):
    """A copy of the crates and the ties, with links to the rest."""
    copy = root / "notes" / NOTE.name
    for crate in CRATES:
        shutil.copytree(crate, copy / crate, ignore=shutil.ignore_patterns("target"))
    (copy / "lean" / "ties").mkdir(parents=True)
    (root / "tools").symlink_to(TOOLS)
    for x in [*NOTE.parent.iterdir(), *NOTE.iterdir(), *TIES.parent.iterdir(), *TIES.iterdir()]:
        place = copy.parent / x.relative_to(NOTE.parent)
        if x in (TIES / "VrfRust", TIES / "VrfRefine", TIES / ".lake"):
            shutil.copytree(x, place, symlinks=True)
        elif x == TIES / "translate.py":
            shutil.copy(x, place)
        elif not place.exists():
            place.symlink_to(x)
    return copy


def failures(crate, edits, modules):
    """The modules that fail on the translation of the changed crate, or why none was tried."""
    copy = copies.get()
    ties = copy / "lean" / "ties"
    run = lambda *line: subprocess.run(line, cwd=ties, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    try:
        for file, start, end, new in sorted(edits, reverse=True):
            text = (copy / file).read_text()
            (copy / file).write_text(text[:start] + new + text[end:])
        if run(sys.executable, "translate.py", tomllib.loads(Path(crate, "Cargo.toml").read_text())["package"]["name"]).returncode:
            return ["(not translated)"]
        done = run(os.environ["LEAN_BUILD"], str(ties), *modules) if "LEAN_BUILD" in os.environ else run("lake", "build", *modules)
        failed = re.findall(r"(?m)^- (\S+)$", done.stdout)
        if done.returncode and (not failed or any(not x.startswith("VrfRefine.") for x in failed)):
            return ["(Lean refuses the translation)"]
        return failed
    finally:
        for file, *_ in edits:
            shutil.copy(file, copy / file)
        shutil.rmtree(ties / "VrfRust")
        shutil.copytree(TIES / "VrfRust", ties / "VrfRust")
        copies.put(copy)


if sys.argv[1:] == ["--check"]:
    rows = {row for row in record.read(RECORD)[1] if row.startswith("listed\t")}
    sys.exit(None if rows == set(footing()) else f"{RECORD} was made from another list")
every = [(config["cargo"], m) for config in SETS.values() for m in mutate.mutants(config)]
if sys.argv[1:]:
    jobs = [(crate, m, None) for crate, m in every if re.search(sys.argv[1], m.name)]
    controls = {crate: tops(crate) for crate, *_ in jobs}
else:
    fits = lambda line, name: line == name or re.fullmatch(re.escape(line).replace("…", ".*"), name)
    jobs = [(crate, m, module) for line, module in listed().items() for crate, m in every if fits(line, m.name)]
    controls = {crate: sorted({module for c, _, module in jobs if c == crate}) for crate, *_ in jobs}
    if idle := [line for line in listed() if not any(fits(line, m.name) for _, m in every)]:
        sys.exit(f"no such mutant: {idle[0]}")


def judge(job):
    crate, mutant, module = job
    failed = failures(crate, mutant.edits, [module] if module else controls[crate])
    refused = module in failed and ".Witness" not in module if module else bool(failed)  # a witness may hold a copy of the code
    row = "\t".join(["refused" if refused else "passed", mutant.name, *([module] if module in failed else failed)])
    print(row, flush=True)
    return row


before, count, copies = record.digest(FILES), min(int(os.environ.get("JOBS", 4)), len(jobs)), queue.Queue()
cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "pq-vrf"  # cargo obeys each folder above a build
cache.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=cache) as work, ThreadPoolExecutor(count or 1) as pool:
    for j in range(count):
        copies.put(lay(Path(work, str(j))))
    for crate, failed in zip(controls, pool.map(lambda crate: failures(crate, [], controls[crate]), controls)):
        if failed:
            sys.exit(f"{crate} fails with no change: {' '.join(failed)}")
    rows = list(pool.map(judge, jobs))
passed = rows and all(row.startswith("refused") for row in rows)
print(f"COUNT {len(rows)} mutants, {sum(row.startswith('refused') for row in rows)} refused")
if os.environ.get("RECORD") == "1" and not sys.argv[1:]:
    record.write(RECORD, "mutants", "PASS" if passed else "FAIL", FILES, "\n".join([*rows, "", *footing()]), before,
                 translators="; ".join(subprocess.check_output(x, text=True).strip() for x in (["charon", "version"], ["aeneas", "-version"])))
sys.exit(not passed)
