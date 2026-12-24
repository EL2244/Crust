# Explore

These programs produce the numbers and the "tested" marks of [proofs.md](../../writeup/proofs.md) and [design-space.md](../../writeup/design-space.md). Python 3 with sympy 1.14.0; seeds are fixed.

    python3 run.py              # runs all, compares with ../../results/explore, ends with PASS or FAIL
    python3 run.py --update     # rewrites the stored outputs

| File | Content |
|---|---|
| `curves.py` | curves with any $a$ and odd order, the two maps and their parts, distances, character sums |
| `counted.py`, `programs.py` | a field that counts operations; the alternative maps as definitions and as straight-line programs |
| `agreement.py` | these maps against `../../vectors` and the vectors of RFC 9380 in note 000014; P-256 serves as a third curve throughout |
| `identities.py`, `ramification.py` | polynomial identities, symbolically |
| `derive_count.py`, `total_branch.py` | preimages, classes, distance, lines and inverse of DERIVE; the total branch |
| `fourth_root_law.py`, `preimages.py` | factorisation, character sums, collisions and preimage counts of the fourth-root map |
| `one_element.py`, `order_four.py`, `dead_ends.py` | laws of one-element maps; the order-4 curve; facts on the two curves |
| `sixth_root.py`, `several_points.py`, `two_symbols.py`, `fourth_root_choices.py`, `comparison.py` | the alternatives: correctness, costs, distances, inverses; `fourth_root_printed` and `fourth_root_affine` are the C's `fourth_root_written` and `fourth_root_inverse_in_power` |
