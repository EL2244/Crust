#!/usr/bin/env python3
"""Checks the Lean names in the pages: every claim of Challenge.lean is named on some page, and every cited name exists."""
import re
import sys
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
NAME = r"[A-Za-z][\w.'₀-₉]*"


def sources(folder, *suffixes):
    return [f for f in sorted(folder.rglob("*")) if f.suffix in suffixes and not {".lake", "build", "venv"} & set(f.parts)]


def declared(path):
    """The full names that a Lean file declares."""
    scopes = []
    for word, name in re.findall(rf"^(?:@\[.*?\] *|private |protected |noncomputable |nonrec )*(\w+)(?: +({NAME}))?", path.read_text(), re.M):
        if word in ("namespace", "section", "mutual"):
            scopes.append(name if word == "namespace" else "")
        elif word == "end" and scopes:
            scopes.pop()
        elif word in ("theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance") and name:
            yield ".".join([*filter(None, scopes), name])


def endings(names):
    return {name.split(".", i)[-1] for name in names for i in range(name.count(".") + 1)}


folders = [NOTE / "lean", *NOTE.parent.glob("000014-*"), *NOTE.parent.glob("000015-*/lean"), *NOTE.parent.glob("000002-*/proofs"), *NOTE.parent.glob("*-security-games-against-vcvio")]
lean = [f for folder in folders for f in sources(folder, ".lean")]
known = endings(name for f in lean if f.stat().st_size < 200_000 for name in declared(f)) | {"Classical.choice", "Quot.sound", "native_decide", "bv_decide", "implemented_by"}
known |= endings(".".join(f.with_suffix("").parts[-4:]) for f in lean)  # modules
used = set(re.findall(NAME, " ".join(f.read_text() for f in sources(NOTE / "lean", ".lean"))))  # names from Mathlib
code = [*sources(NOTE, ".lean", ".c", ".h", ".inc", ".S", ".py", ".sh", ".json", ".toml")]
words = set(re.findall(r"\w+", " ".join(f.read_text() for f in code)))

faults, cited = [], set()
for page in sources(NOTE, ".md"):
    text = re.sub(r"^ *(```|~~~).*?^ *\1", "", page.read_text(), flags=re.S | re.M)
    listed = False  # a line that begins with "Lean", or the list under it
    for line in text.splitlines():
        listed = line.startswith("Lean") or listed and (not line or line.startswith("- "))
        for name, file in re.findall(rf"`({NAME})`(?:\]\(([^)#]+\.lean)\))?", line):
            cited.add(name)
            if re.search(r"\.(lean|lock|md|txt|csv|json|toml|svg|[chS]|inc|py|sh)$", name):
                continue
            if file:
                found = (page.parent / file).exists() and name in endings(declared(page.parent / file))
            elif listed:
                found = name in known
            else:  # a plain word may be anything; a name with a dot or an underscore is Lean's or the code's
                found = not re.search(r"[._]", name) or name in known | used | words
            if not found:
                faults.append(f"{page.relative_to(NOTE)}: {name} is not declared" + f" in {file}" * bool(file))

claims = list(declared(NOTE / "lean/Challenge.lean"))
for claim in claims:
    if not {claim, claim.removeprefix("HashToGroup.Claim."), claim.removeprefix("Symbol.Asm.")} & cited:
        faults.append(f"no page names the claim {claim}")
if faults:
    sys.exit("\n".join(faults))
print(f"COUNT {len(claims)} claims named")
