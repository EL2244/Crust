"""The walk and the measured run, simulated exactly on small attackers.

An attacker is a start state psi and a list of blocks (real orthogonal matrices),
with one query between consecutive blocks. The boolean vectors `crucial` and
`accept` mark the basis states whose query lies in S and those that she accepts.
Both oracles act as the identity outside S, since anything else can be made part
of a block. So neither extractor takes an oracle as an argument.
"""
from dataclasses import dataclass

import numpy as np


@dataclass
class Attacker:
    psi: np.ndarray
    blocks: np.ndarray
    crucial: np.ndarray
    accept: np.ndarray


def weight(v):
    return float(np.sum(v * v))


def acceptance(A, query):
    """The probability that she accepts when each query applies the given matrix."""
    v = A.blocks[0] @ A.psi
    for C in A.blocks[1:]:
        v = C @ query @ v
    return weight(v * A.accept)


def measured_run(A):
    """The probability of a catch when every query is measured, out and back."""
    caught, v = 0.0, A.blocks[0] @ A.psi
    for C in A.blocks[1:]:
        caught += weight(v * A.crucial)
        v = C @ (v * ~A.crucial)
    v = np.where(A.accept, -v, v)
    for C in A.blocks[:0:-1]:
        v = C.T @ v
        caught += weight(v * A.crucial)
        v = v * ~A.crucial
    return caught


def walk(A):
    """The probability that the flag is 1 after a geometric number of steps.

    Runs of more than 25 n steps are left out, which can only lower the result.
    """
    n, dim = len(A.blocks), len(A.psi)
    lam = n / (n + 1)
    leak = np.sqrt(1 - lam**2)
    inactive = np.array([A.psi, np.zeros(dim)])  # [flag, state]
    start, end = np.zeros((2, n, 2, dim))  # the active part: [block, flag, state]
    P = 0.0
    for t in range(25 * n):
        flagged = weight(inactive[1]) + weight(start[:, 1]) + weight(end[:, 1])
        P += (1 - lam) * lam**t * flagged
        # Part (1): release at the start, the sign at the end, turn round or cross.
        s, e = np.empty_like(start), np.empty_like(end)
        s[0], inactive = leak * inactive - lam * start[0], lam * inactive + leak * start[0]
        e[-1] = np.where(A.accept, -end[-1], end[-1])
        s[1:] = np.where(A.crucial, start[1:, ::-1], end[:-1])
        e[:-1] = np.where(A.crucial, end[:-1, ::-1], start[1:])
        # Part (2): through the block, forwards or backwards.
        start, end = e @ A.blocks, s @ A.blocks.transpose(0, 2, 1)
    return P


def grover(d, a):
    """d Grover iterations with amplitude a on x. She accepts if her state has moved.

    The basis is: not x or x, times her output qubit.
    """
    u = np.array([np.sqrt(1 - a * a), a])
    same, I, X = np.outer(u, u), np.eye(2), np.eye(2)[::-1]
    diffuse = np.kron(2 * same - I, I)
    decide = np.kron(same, I) + np.kron(I - same, X)
    blocks = [np.eye(4)] + [diffuse] * (d - 1) + [decide @ diffuse]
    A = Attacker(np.kron(u, [1, 0]), np.array(blocks),
                 np.array([0, 0, 1, 1], bool), np.array([0, 1, 0, 1], bool))
    return A, np.eye(4), np.diag([1.0, 1, -1, -1])


def rotation(rng, dim, size):
    """A random orthogonal matrix, close to the identity if `size` is small."""
    K = size * rng.normal(size=(dim, dim))
    K -= K.T
    return np.linalg.solve(np.eye(dim) + K, np.eye(dim) - K)


def random_attacker(rng, n):
    """A slow steady rotation that adds up only if the queries in S get the first oracle."""
    oracles = [np.eye(6), np.eye(6)]
    for O in oracles:
        O[3:, 3:] = rotation(rng, 3, 1)
    drift = rotation(rng, 6, 10 ** rng.uniform(-5, -2))
    blocks = [drift @ oracles[0].T] * (n - 1) + [rotation(rng, 6, 10 ** rng.uniform(-4, -1))]
    A = Attacker(np.eye(6)[0], np.array(blocks), np.arange(6) >= 3, np.arange(6) % 3 > 0)
    return A, *oracles


def losses(A, O0, O1):
    advantage = abs(acceptance(A, O0) - acceptance(A, O1))
    return advantage / measured_run(A), advantage / walk(A)


if __name__ == "__main__":
    print("Loss (advantage / probability of a catch) against Grover search among 2^40 inputs")
    print(f"{'queries':>8} {'measured run':>13} {'walk':>6}")
    for d in (128, 512, 2048):
        print("%8d %13.1f %6.2f" % (d, *losses(*grover(d, 2.0**-20))))

    rng, n = np.random.default_rng(1), 128
    worst = np.max([losses(*random_attacker(rng, n)) for _ in range(100)], axis=0)
    print("Largest loss among 100 random attackers")
    print("%8d %13.1f %6.2f" % (n - 1, *worst))
    assert worst[0] <= np.sqrt((n - 1) * n) and worst[1] <= 30.7
