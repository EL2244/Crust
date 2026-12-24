#!/usr/bin/env python3
"""translate.py [--check] [CRATE...]  translates this note's Rust crates to Lean, into VrfRust/.

It runs the translator of note 000001 (code/tools/translate.py, whose head lists the keys of translate.toml and the edits
made to Aeneas's output) on a copy of the crates, joined there into one workspace. Two edits are added: modules of this
note are imported from VrfRust, where only the models of Rust's library keep the root Rust, and the first line names this script. CRATE is a package name, and
CRATE:MODULE names one of its translations; with none, all crates are translated. With --check nothing is written, and
any difference from the tree fails. charon, aeneas and cargo must be on PATH, at the versions that note 000001 names in
code/tools/README.md.
"""
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

TIES = Path(__file__).resolve().parent
NOTE = TIES.parent.parent
FIRST = NOTE.parent / "000001-threshold-ml-dsa"
# Used crates come before those that use them.
CRATES = [NOTE / "code" / "primitives"] + sorted(NOTE.glob("designs/*/rust"))
CRATES = [c for c in CRATES if (c / "translate.toml").exists()]

OURS, THEIRS = "-- Written by lean/ties/translate.py from", "-- Written by code/translate.sh from"


def texts(folder):
    return {f.relative_to(folder): f.read_text() for f in sorted(folder.rglob("*")) if f.is_file()}


def lay(folder, files):
    for f, text in files.items():
        (folder / f).parent.mkdir(parents=True, exist_ok=True)
        (folder / f).write_text(text)


def stage(work):
    """A workspace with copies of the crates, and a folder of ties in the form that the translator reads."""
    space, ties = work / "pq-vrf", work / "ties"
    for crate in CRATES:
        copy = space / crate.relative_to(NOTE)
        shutil.copytree(crate, copy, ignore=shutil.ignore_patterns("target", ".cargo", "Cargo.lock"))
        manifest = re.sub(r"(?ms)^\[(workspace|profile)\b.*?(?=^\[|\Z)", "", (copy / "Cargo.toml").read_text())
        (copy / "Cargo.toml").write_text(manifest)
    members = ", ".join(f'"{c.relative_to(NOTE)}"' for c in CRATES)
    (space / "Cargo.toml").write_text(f'[workspace]\nresolver = "3"\nmembers = [{members}]\n')
    shutil.copy(NOTE / "rust-toolchain.toml", space)
    subprocess.run(["cargo", "generate-lockfile", "-q", "--offline"], cwd=space, check=True)
    shutil.copytree(FIRST / "lean" / "ties" / "Rust" / "Std", ties / "Rust" / "Std")
    lay(ties / "Rust", {f: re.sub(r"(?m)^import VrfRust\.", "import Rust.", t).replace(OURS, THEIRS) for f, t in texts(TIES / "VrfRust").items()})
    return space, ties


def main():
    check = "--check" in sys.argv
    names = [a for a in sys.argv[1:] if a != "--check"] or [tomllib.loads((c / "Cargo.toml").read_text())["package"]["name"] for c in CRATES]
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "pq-vrf"  # cargo obeys each folder above a build
    cache.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="translate-", dir=cache)).resolve()
    spec = importlib.util.spec_from_file_location("translator", FIRST / "code" / "tools" / "translate.py")
    tool = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tool)
    tool.CODE, tool.TIES = stage(work / "stage")
    tool.SPACES, tool.WORK = [tool.CODE], work / "run"
    tool.WORK.mkdir()
    tool.PACKAGES = tool.packages()
    try:
        failed = tool.main(names, check)
    except tool.Stop as stop:
        sys.exit(f"{stop}\nThe logs are in {tool.WORK}.")
    if not check:
        new = {f: re.sub(r"(?m)^import Rust\.(?!Std\.)", "import VrfRust.", t).replace(THEIRS, OURS) for f, t in texts(tool.TIES / "Rust").items() if f.parts[0] != "Std"}
        old = texts(TIES / "VrfRust")
        for f in set(old) - set(new):
            (TIES / "VrfRust" / f).unlink()
        lay(TIES / "VrfRust", {f: t for f, t in new.items() if old.get(f) != t})
    shutil.rmtree(work)
    sys.exit(failed)


if __name__ == "__main__":
    main()
