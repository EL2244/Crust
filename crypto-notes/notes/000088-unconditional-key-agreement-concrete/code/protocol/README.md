# The protocol: parameters, size and circuits

| Command | What it does |
|:-|:-|
| `python3 check_ranges.py` | Verifies the size, the validity of the parameters, the advantage and the criterion for security, for the 20 ranges of sizes from 2<sup>43</sup> to 2<sup>256</sup>. |
| `python3 check_algebra.py` | Verifies that the base codes with r ≥ 9 lose no entropy, and that the field polynomials are irreducible. |
| `python3 costs.py` | Prints what the parties and the two attacks spend at size 2<sup>43</sup>. |
| `python3 circuit.py toy 0` | Prints a toy instance of the protocol, gate by gate. |
| `python3 test_circuit.py` | Builds and runs six toy instances, compares their sizes with the paper's formula, and recomputes their keys from the transcript alone. |

The first two are part of the proof of Proposition 14.1 of the paper, and stop with `FAILED` if a condition does not hold. They take the constants c and Λ from [../monotone](../monotone) and the entropy loss for r = 8 from `data/blocks.json`, the value that [../collisions](../collisions) verifies. The outputs are in `expected/`.

The size formula is in `parameters.py`. Variables are named as in the paper, with `lam` for λ, `groups` for Γ and `randomiser` for the public string.

## Data

- `data/blocks.json` has one base code for each r. The linear forms 0 to r−1 are the coordinates, and each pair in `sums` appends the sum of two earlier forms. A formula is a pair of lists of forms, one for each child of the root. The list [a, b, c, d] is the tree (((a, b), c), d). The codes with r < 8 serve only the toys.
- `data/ranges.json` has the parameter sets. `lg_range` gives the logarithms of the ends of the range. `S0`, `S1` and the entries of `vartheta` are multiples of q, and `inverse_alpha` and `ten_beta` list 1/α<sub>j</sub> and 10β<sub>j</sub>. `labels` lists the labels of each class in order; if it is absent, they are 00, 01, 10, 11. `sampler_field` lists the exponents of a polynomial of degree w. In `m` and `v`, [d, k] stands for the field given by X<sup>d</sup> + X<sup>k</sup> + 1.
- `data/toys.json` has the toy instances. They test the wiring, and are far too small to be valid or secure.
