#!/usr/bin/env python3
"""cfg-lean.py: prints each condition on the build in the crates' sources, with the line that follows it. The translators read
the sources with the feature portable, the flag lean and no target features, so each condition is a place where a build can differ from its
translation. Only cfg(test) is left out. cfg-lean.txt holds the output."""
import re
from pathlib import Path

NOTE = Path(__file__).resolve().parents[3]
for crate in [NOTE / "code" / "primitives"] + sorted(NOTE.glob("designs/*/rust")):
    print("#", crate.relative_to(NOTE))
    for f in sorted(crate.glob("src/**/*")) + sorted(crate.glob("build.rs")) + sorted(crate.glob("Cargo.toml")):
        text = f.read_text() if f.is_file() else ""
        for found in re.finditer(r"(?<![-\w])cfg(_attr|_select)?\b\s*!?\s*[({[]?", text):
            end, depth = found.end(), found[0][-1] in "({["
            while depth and end < len(text):
                depth += (text[end] in "({[") - (text[end] in ")}]")
                end += 1
            use = " ".join(text[found.start():end].split())
            if not re.match(r"cfg\(test\)|cfg_attr\(test,", use):
                rest = [x.strip() for x in text[end:].split("\n", 2)[:2]]
                print(f"{f.relative_to(crate)}: {use} {rest[0]} {rest[-1]}")
