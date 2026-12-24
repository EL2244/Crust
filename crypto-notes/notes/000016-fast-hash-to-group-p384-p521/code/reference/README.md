# Reference

Pure Python 3 on integers, standard library only, not constant time.

| File | Content |
|---|---|
| `curves.py` | the curves, SQRT, the group law, encodings |
| `derive.py` | DERIVE, its forms A to D, the inverse |
| `fourth_root.py` | the fourth-root map, its inverse, its shorter programs, and the variant with the inversion inside the power |
| `baselines.py`, `isogeny.py` | RFC 9380's suites, the total branch once and twice, the sixth-root map, the two-symbol map, SwiftEC and its constants |
| `constants.py` | prints `../c/constants.h` |
| `make_vectors.py` | writes `../../vectors`; `--check` compares |
| `maps.py`, `edges.py`, `cases.py` | the functions of `../c` by name, exceptional inputs, test cases for the C |
| `check.py` | checks all of the above; `full` takes more inputs and more small curves |
| `against_lean.py` | compares with the definitions of `../../lean/Spec`, after `lake build runner` there |

    python3 check.py
