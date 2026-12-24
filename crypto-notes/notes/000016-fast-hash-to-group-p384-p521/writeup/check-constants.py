#!/usr/bin/env python3
"""Checks the constants printed in spec.md against vectors/*.json: each printed value is the stored one, and none is missing.
The listing of DERIVE in the README is that of spec.md."""
import json
import re
import sys
from pathlib import Path
from textwrap import dedent

HERE = Path(__file__).resolve().parent
stored = {(curve, name): int(value, 16)
          for path in (HERE.parent / "vectors").glob("*.json")
          for curve, fields in json.loads(path.read_text()).items() if isinstance(fields, dict)
          for name, value in fields.items() if isinstance(value, str) and name.isupper()}

# The blocks of rows "P-384 ETA = hex": the curve stands in its first row only, and long values go on in the next lines.
text = (HERE / "spec.md").read_text(encoding="utf-8")
printed, curve = [], None
for new, name, digits in re.findall(r"^(P-\d+)? +(\w+) *= *(\w{32,}(?:\n +\w{32,})*) *$", text, re.M):
    curve = new or curve
    printed.append(((curve, name), int("".join(digits.split()), 16)))

if sorted(printed) != sorted(stored.items()):
    sys.exit(f"spec.md and vectors/ differ in {sorted({k for k, _ in set(printed) ^ set(stored.items())})}")

# Both listings from the mixing step to the end of their block; spec.md indents by two spaces.
readme = (HERE.parent / "README.md").read_text(encoding="utf-8")
if re.search(r"^```\n(s = h0.*?)^```", readme, re.M | re.S)[1] != dedent(re.search(r"^(  s = h0.*?)^~~~", text, re.M | re.S)[1]):
    sys.exit("the listings of DERIVE in README.md and spec.md differ")
print(len(printed), "constants and the listing agree")
