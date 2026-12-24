#!/usr/bin/env python3
"""run.py DESIGN [PATTERN]  searches a crate for branches, addresses and divisions that depend on secrets. Run in the note's folder.

DESIGN is a folder of designs/, and PATTERN selects runs by "tool build". A copy of the crate gets the marks of tools/taint.toml and the
adapter tools/taint.rs, is built in the release profile, and goes to the taint tools of tools/ct. The keys of taint.toml:

    mount    the file of src/ whose module holds the adapter (lib.rs)
    marks    [file, text, change]: the text stands once; change is secret, secrets or release, which wrap the text or its part after @,
             or else what follows the text
    allow    places that may be reported, as patterns for "crate build operation: report: place"
    expect   for each operation leak_*, the places that must be reported
    times    for an operation, places with the number of their reports
    divides  the functions whose machine code may hold a division, if all others are to hold none
    run      tool, build, RUSTFLAGS (flags), features, patterns for the operations (only) and the classes of inputs,
             and once = true for a single run of steptaint

It fails on any other report, and on a planted leak that is missed. With RECORD=1 the result is stored as results/taint-DESIGN.txt."""
import os, re, subprocess, sys, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
NOTE = Path.cwd()
TOOLS = (NOTE / "../../tools").resolve()
sys.path.insert(0, str(TOOLS / "check"))
import record

design, pattern = (sys.argv[1:] + ["."])[:2]
crate = Path("designs", design, "rust")
given = tomllib.loads((crate / "tools/taint.toml").read_text())
paths = [str(p) for p in [*(crate / x for x in ("src", "benches", "vectors", "tools/taint.rs", "tools/taint.toml", "Cargo.toml", "Cargo.lock")),
         "code/primitives/src", "code/primitives/Cargo.toml", "code/taint/mark.rs", "code/taint/run.py", "rust-toolchain.toml"] if Path(p).exists()]
run = lambda *line, **more: subprocess.run([str(x) for x in line], text=True, stdout=subprocess.PIPE, **more)


def marked(copy):
    for file, text, change in given.get("marks", []):
        before, _, old = text.rpartition("@")
        code = (copy / "src" / file).read_text()
        if code.count(before + old) != 1:
            sys.exit(f"src/{file}: {text} does not stand once")
        new = f"crate::mark::{change}({old})" if change in ("secret", "secrets", "release") else f"{old} {change}"
        (copy / "src" / file).write_text(code.replace(before + old, before + new))
    for file, name, path in (given.get("mount", "lib.rs"), "taint", copy / "tools/taint.rs"), ("lib.rs", "mark", copy / "../../../code/taint/mark.rs"), ("lib.rs", "ct_h", TOOLS / "ct/ct.rs"):
        with open(copy / "src" / file, "a") as source:
            print(f'#[path = "{path}"] mod {name};', file=source)


def divisions(target):
    """The functions of both libraries that divide."""
    code = run("objdump", "-drC", "--no-show-raw-insn", *target.glob("release/deps/lib*-*.rlib"), check=True).stdout
    parts = re.split(r"(?m)^[0-9a-f]+ <(.*)>:$", code)
    return sorted({name for name, body in zip(parts[1::2], parts[2::2]) if re.search(r"\tv?i?div[a-z]* |__u?(div|mod)ti3", body)})


def one(work, copy, tool, build, flags="", features="", only=".", classes="^$", **more):
    env = os.environ | {"BUILD": build, "RUSTFLAGS": f"{flags} --cap-lints allow", "CARGO_TARGET_DIR": str(target := work / tool / build),
                        "CARGO_PROFILE_RELEASE_DEBUG": "line-tables-only", "STEPTAINT_HEAP": "1024"}
    run("cargo", "rustc", "-q", "--offline", "--release", "--lib", "--crate-type", "staticlib,rlib", "--features", features, cwd=copy, env=env, check=True)
    run("bash", TOOLS / "ct/link.sh", target, "adapter", *target.glob("release/*.a"), check=True)
    expected = [f" {op}: .*{place}" for op, places in given["expect"].items() if re.search(only, op) for place in places]
    (accept := work / f"accept-{tool}-{build}").write_text("\n".join([*given.get("allow", []), r"leak_\w+: ", *(x.strip() for x in expected)]))
    line = ["valgrind/taint.py", "--classes", classes] if tool == "valgrind" else ["steptaint/steptaint.py", *["--once"] * more.get("once", False)]
    done = run("python3", TOOLS / "ct" / line[0], target / "0/adapter.so", *line[1:], "--build", work / "ct", "--accept", accept,
               "--only", f" {build} ({only})", "--workers", os.environ.get("JOBS", 4), env=env)
    out = re.sub(r"(?m)^not used: .*\n", "", done.stdout).replace(f"{work}/", "")
    faults = [f"not reported:{x}" for x in expected if f"not used: {x.strip()}\n" in done.stdout]
    for op, places in given.get("times", {}).items():
        lines = re.search(rf"(?m)^\w+ +\S+ \S+ {op}: .*\n(( .*\n)*)", out)
        for place, times in places.items() if re.search(only, op) else ():
            seen = sum(int(n) for n in re.findall(rf"(?m){place}.*, (\d+) times$", lines[1] if lines else ""))
            faults += [f"{op}: {place} is reported {seen} times"] * (seen != times)
    if "divides" in given:
        out += f"functions that divide: {' '.join(found := divisions(target))}\n"
        faults += ["other functions divide"] * (found != given["divides"])
    faults += ["reports that are not allowed"] * (done.returncode != 0) + ["no planted leak"] * (not expected)
    out = re.sub(r"\S+ library/\S+ in ", "", out)
    out = re.sub(r"(?m)^( +accepted (?:.*? in ){2}.*?) in .*(, \d+ times)$", r"\1\2", out)  # three calls name a place
    print(text := f"{tool}, {build}: {flags or 'no flags'}{', ' * bool(features)}{features}\n{out}" + "".join(f"FAIL {x}\n" for x in faults), flush=True)
    return not faults, text


before = record.digest(paths)
with tempfile.TemporaryDirectory() as work:
    marked(copy := record.copy(paths, Path(work, "tree")) / crate)
    chosen = [r for r in given["run"] if re.search(pattern, f"{r['tool']} {r['build']}")]
    for tool in {r["tool"] for r in chosen}:
        run("make", "-s", "-C", TOOLS / "ct" / tool, f"OUT={work}/ct", check=True)
    with ThreadPoolExecutor() as pool:
        results = list(pool.map(lambda r: one(Path(work), copy, **r), chosen))
verdict = "PASS" if results and all(passed for passed, _ in results) else "FAIL"
print(f"COUNT {len(results)} runs", verdict, sep="\n")
if os.environ.get("RECORD") == "1" and pattern == ".":
    record.write(f"results/taint-{design}.txt", "taint", verdict, paths, "\n".join(text for _, text in results), before, valgrind=record.version("valgrind"))
sys.exit(verdict != "PASS")
