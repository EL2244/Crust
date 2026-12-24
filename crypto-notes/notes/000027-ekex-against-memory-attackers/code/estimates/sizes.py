"""The attack estimates of the eKEX note, evaluated at the code sizes of eKEX-402.

    python3 sizes.py ../checks/sets/eKEX-402.txt

Every cost is a binary logarithm, rounded down. The program evaluates formulas and runs no attack.
"""
import sys
from math import sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / '000026-ekex-from-code-equivalence' / 'code' / 'attack'))
import estimates
from estimates import (algebraic_attack, codeword_search, discounted, many_copies,
                       one_computation, primal, show, slower_attacks)

p = estimates.p = 53


def main(path):
    lines = [line.split() for line in open(path) if line.strip()]
    triples = sorted(tuple(map(int, w[1:])) for w in lines if w[0] == 'source')
    masks = [tuple(map(int, w[1:4])) for w in lines if w[0] == 'step']

    print('   N    k   P | codewords | discounted | one computation | many copies | algebraic classical   D    m unknowns')
    rows = []
    for N, k, P in triples:
        row = N, k, P, codeword_search(N, k), discounted(N, k), one_computation(N, k), many_copies(N, k)
        algebra = algebraic_attack(N, k) if 20 * k < 7 * N else ()  # at higher rates the codewords are cheaper
        show('%4d %4d %3d | %9.1f | %10.1f | %15.1f | %11.1f |' + ' %9.1f %9.1f %3d %4d %8.1f' * bool(algebra), *row, *algebra)
        rows.append((*row, algebra[0] if algebra else float('inf')))
    print()
    for i, name in enumerate(['codewords', 'discounted', 'one computation', 'many copies', 'algebraic'], 3):
        bits, share = min(rows, key=lambda r: r[i] - r[2]), max(rows, key=lambda r: r[2] / r[i])
        show('%-15s least cost %5.1f; P is below it by at least %5.1f bits, at %s, and %4.1f%%, at %s',
             name, min(r[i] for r in rows), bits[i] - bits[2], bits[:2], 100 - 100 * share[2] / share[i], share[:2])
    show('the Schur square, canonical forms and support splitting cost at least %.1f more than the codewords',
         min(slower_attacks(*r[:2]) - r[3] for r in rows))

    print('\nOne mask of the protocol, with its marked coordinates known')
    costs = [(discounted(N - marked, h - marked), N, h, marked) for N, h, marked in masks]
    assert min(costs) == costs[0]
    for name, (cost, N, h, marked) in ('first', costs[0]), ('middle', max(costs, key=lambda c: c[3])), ('last', costs[-1]):
        show('%-6s (length %d, hull dimension %d, %d marked): discounted %.1f, codewords %.1f',
             name, N, h, marked, cost, codeword_search(N - marked, h - marked))

    print('\nPrimal lattice attack: block size, classical, quantum')
    noise = lambda n: sqrt((2010 + 4 * 32) / n)
    for name, *instance in [('opening of the first commitment', 7436, 1607, .5),
                            ('opening of a last commitment', 1365, 4328, .5),
                            ('noise vector of a sample', 4328, 1365, noise(5693)),
                            ('sign vector in the dual at (9060, 1617)', 7443, 1617, .5),
                            ('noise vector in the dual at (5715, 1368)', 4347, 1368, noise(5715))]:
        show('%-44s %4d %6.1f %6.1f', name, *primal(*instance, p))


if __name__ == '__main__':
    main(sys.argv[1])
