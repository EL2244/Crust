# Generated files

| File | Printed by | From |
|---|---|---|
| `p384.c`, `p521.c`, `p384Lanes.c`, `p521Lanes.c` | `flatten.py` | `code/c/maps.c` and its headers, for the portable backend and for IFMA |
| `p384Runs.c`, `p521Runs.c` | `flatten.py --runs` | `code/c/runs.c`, for the portable backend |
| `P384.lean`, `P521.lean`, and the same with `Lanes` and `Runs` | `regen.sh` | these files, through the reader in `TCB/ReadC.lean` |
| `Field.lean` | `regen.sh` | `code/c/field/portable.c`, through the same reader |
| `SymbolText.lean` | `symbol.sh` | `code/c/symbol.c`, through note 000002's reader of whole files |
| `Keys.lean`, `Programs.lean` | `keys.py`, `../PrintPrograms.lean` | the tables; hints that the proofs check |
| `include/` | | empty `stdint.h` and `stddef.h`, so that the preprocessor adds no text |
| `Counts.lean` | `counts.py` | `results/counts.txt` |
| `Vectors.lean`, `Small.lean`, `Others.lean` | `vectors.py`, `small.py`, `others.py` | `vectors/`, `code/reference` |

Two scripts test the reading of the C:

- `linked.sh runs` compiles the flattened text and runs the cases of the reference on it (the text for IFMA if the processor has it);
- `linked.sh texts` compares it with that of each backend, and `words.h` with `field/helpers.h`;
- `linked.sh refusals` tries forms that `flatten.py` has to refuse;
- `planted.py` plants faults in the C that the reading or the proofs have to refuse.

[SOUNDNESS.md](../../SOUNDNESS.md#limitations) says what the reading trusts and where it ends.
