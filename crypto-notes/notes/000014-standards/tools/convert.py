#!/usr/bin/env python3
"""convert.py FORMAT FILE: writes published vectors in the runner's line format (lean/Run/Value.lean).
Each file in convert/ gives its FORMATS."""
import glob, importlib, os, sys

here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "convert")
sys.path.insert(0, here)
missing = []
for path in sorted(glob.glob(f"{here}/*.py")):
    try:
        formats = importlib.import_module(os.path.basename(path)[:-3]).FORMATS
    except ImportError as e:  # concerns only the formats of that file
        missing.append(str(e))
        continue
    if sys.argv[1] in formats:
        sys.exit(print(*formats[sys.argv[1]](sys.argv[2]), sep="\n"))
sys.exit(f"unknown format {sys.argv[1]} {missing}")
