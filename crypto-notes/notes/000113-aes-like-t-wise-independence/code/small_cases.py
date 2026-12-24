"""Computes some of the paper's angles and norms directly, and compares them with what it proves."""
from itertools import permutations, product
import numpy as np

MODULUS = {2: 0x3, 4: 0x7, 8: 0xB, 16: 0x13, 32: 0x25, 256: 0x11D}  # x generates each multiplicative group
rng = np.random.default_rng(0)


def field(q):
    """The tables of multiplication, inversion (with 0 -> 0) and exponents in GF(q)."""
    powers = [1]
    for _ in range(q - 2):
        x = 2 * powers[-1]
        powers.append(x ^ MODULUS[q] if x & q else x)
    powers = np.array(powers)
    index = np.zeros(q, int)
    index[powers] = np.arange(q - 1)
    mul = powers[(index[:, None] + index) % (q - 1)]
    inv = powers[-index % (q - 1)]
    mul[0, :] = mul[:, 0] = inv[0] = 0
    return mul, inv, index


def three_words(q, t):
    """The cosine between x += c y and y += c z on t-tuples, by power iteration."""
    mul = field(q)[0]
    x, y, z = np.array(list(product(range(q), repeat=3))).T
    number = lambda x, y, z: (x * q + y) * q + z
    X = [number(x ^ mul[c, y], y, z) for c in range(q)]
    Y = [number(x, y ^ mul[c, z], z) for c in range(q)]
    Z = [number(x ^ mul[c, z], y, z) for c in range(q)]  # X and Y generate XZY
    average = lambda group, f: sum(f[np.ix_(*[g] * t)] for g in group) / q
    f = rng.normal(size=(q**3,) * t)
    for _ in range(5):
        f = average(Y, f)
        f -= average(X, average(Z, f))
        f = average(X, f / np.linalg.norm(f))
    return np.linalg.norm(f)


def one_word(q, t):
    """The norm of key, inversion, key on functions of t distinct words with mean zero.

    Returns the norm on the functions that scalings fix, and the norm on their complement. A function that
    translations fix and scalings multiply by a character is given by its values at the tuples (0, 1, ...).
    """
    mul, inv, index = field(q)
    tuples = np.array([(0, 1) + rest for rest in permutations(range(2, q), t - 2)])
    digits = q ** np.arange(t - 2)
    rows = np.arange(len(tuples))
    position = np.zeros(q ** (t - 2), int)
    position[tuples[:, 2:] @ digits] = rows
    moves = []
    for key in range(q):
        image = inv[tuples ^ key]
        image = image ^ image[:, :1]
        scale = image[:, 1]
        moves.append((position[mul[image[:, 2:], inv[scale][:, None]] @ digits], index[scale]))
    norms = []
    for character in {min(j * 2**i % (q - 1) for i in range(8)) for j in range(q - 1)}:  # up to squaring
        matrix = np.zeros((len(tuples),) * 2, complex)
        for columns, exponent in moves:
            matrix[rows, columns] += np.exp(2j * np.pi * character * exponent / (q - 1)) / q
        if character == 0:
            fixed = np.linalg.norm(matrix - 1 / len(tuples), 2)
        else:
            norms.append(np.linalg.norm(matrix, 2))
    return fixed, max(norms)


if __name__ == "__main__":
    print('Example "Three words": the cosine is q^(-1/2) for every t')
    for q, t in (2, 1), (2, 2), (2, 3), (2, 4), (4, 1), (4, 2), (8, 1):
        cosine = three_words(q, t)
        print(f"  q = {q}, t = {t}: {cosine:.6f}")
        assert abs(cosine - q**-0.5) < 1e-9

    print("Inversion between two keys: the norm on functions that scalings fix, and on the others")
    for q, t in (256, 3), (32, 3), (32, 4):
        fixed, others = one_word(q, t)
        claim = f"<= 4/q = {4 / q}" if t == 3 else f"= 1 - 4/q = {1 - 4 / q}"
        print(f"  q = {q}, t = {t}: {fixed:.6f} {claim};  {others:.6f} <= q^(-1/2) + t/q = {q**-0.5 + t / q:.6f}")
        assert fixed <= 4 / q + 1e-9 if t == 3 else abs(fixed - (1 - 4 / q)) < 1e-9
        assert others <= q**-0.5 + t / q

    print("The norm on the others in every representation: seven of eight values give the regular representation")
    q, t = 8, 7
    others, theta0 = one_word(q, t)[1], (1 / q + (1 - 1 / q) / (q**0.5 - 1) ** 0.5) ** 0.5
    print(f"  q = {q}, t = {t}: {others:.6f} <= theta0 = {theta0:.6f}")
    assert others <= theta0
