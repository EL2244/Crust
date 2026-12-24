#!/usr/bin/env python3
"""Runs the scheme and the reduction of Section 2, and the labels of Section 3,
on small random cases. It checks the identities; nothing this small is secure."""
import itertools
import numpy as np

rng = np.random.default_rng(1)
N, J = 12, 3     # an element of V is a list of J + 1 matrices of size N x N
KEY = 3          # length of a pad's key, and of a label
INPUTS = 4       # hidden bits


def bits(*shape):
    return rng.integers(0, 2, shape)


def factors():
    """Uniform P and Q of inner dimension 2."""
    return (bits(N, 1), bits(1, N)), (bits(J + 1, 1, N), bits(J + 1, N, 1))


def product(P, Q):
    return (P[0] @ Q[0] + Q[1] @ P[1]) % 2


def masked(R, a, P):
    """R + aP."""
    return tuple((r + a * p) % 2 for r, p in zip(R, P))


def combine(T, s):
    """T(s)."""
    return np.tensordot(s, np.array(T), 1) % 2


def rank(M):
    basis = []
    for row in M:
        v = int("".join(map(str, row)), 2)
        for e in basis:
            v = min(v, v ^ e)
        if v:
            basis.append(v)
    return len(basis)


class Pad:
    def __init__(self):
        self.G, self.key = bits(KEY, J + 1, N, N), bits(KEY)
        self.P, self.Q = factors()
        self.Y = (combine(self.G, self.key) + product(self.P, self.Q)) % 2


def check_decryption():
    T, s, E = bits(J, J, N, N), bits(J), product(*factors())
    T0 = (combine(T, s) + E[1:]) % 2
    for message in 0, 1:
        z, noise = bits(J), product(*factors())
        C = [combine(row, z) + e for row, e in zip([T0, *T], noise)]
        C[0] += message * np.eye(N, dtype=int)
        assert (rank((C[0] + combine(C[1:], s)) % 2) >= N / 2) == message


# Wire 0 is the constant 1, wires 1 to INPUTS are the hidden bits, and the rest
# are AND gates. A list of wires stands for their XOR, and a gate is two lists.

def xor(wires, value):
    return sum(value[w] for w in wires) % 2


def evaluate(gates, c):
    value = [1, *c]
    for a, b in gates:
        value.append(xor(a, value) * xor(b, value))
    return value


def reduction(gates, outputs, labels):
    """Sees the circuit g and the labels, but no hidden bit. Returns T and A_0,
    and for the check also the extended circuit and its own coins."""
    gates, K = list(gates), bits(J + 1, N, N)
    terms = [([1], K)]           # unknown terms, as (wires, coefficient)
    Y, input_pads, gate_coins = {}, {}, []

    for v in range(1, INPUTS + 1):                       # leaving an input
        pads = input_pads[v] = Pad(), Pad()
        Y[v] = pads[0].Y + pads[1].Y
        terms.append(([0], pads[0].Y))
        for beta, pad in enumerate(pads):
            ciphertext = (pad.key + labels[v][beta]) % 2
            selected = [v] + [0] * (1 - beta)            # the bit [c_v = beta]
            for i in range(KEY):
                gates.append((selected, outputs[v][i] + [0] * ciphertext[i]))
                terms.append(([INPUTS + len(gates)], pad.G[i]))

    for w, (a, b) in enumerate(gates, INPUTS + 1):       # going down through a gate
        pad, (R, R2) = Pad(), factors()
        gate_coins.append((pad, R, R2))
        Y[w] = pad.Y
        terms += [([0], product(R, R2)), (a, product(pad.P, R2)), (b, product(R, pad.Q))]

    A = np.zeros((len(Y) + 1, J + 1, N, N), int)         # what arrives at each wire
    for wires, coefficient in terms:
        for w in wires:
            A[w] ^= coefficient
    T = [(A[w] + Y[w]) % 2 for w in Y]                   # changing the coefficients
    T += [entry for pad, _, _ in gate_coins for entry in pad.G]
    return T, A[0], (gates, K, input_pads, gate_coins)


def check_reduction():
    def some(count):
        return [w for w in range(count) if bits()]
    gates = [(some(w), some(w)) for w in range(INPUTS + 1, INPUTS + 7)]
    outputs = {v: [some(INPUTS + 7) for _ in range(KEY)] for v in range(1, INPUTS + 1)}
    c = bits(INPUTS)
    value = evaluate(gates, c)
    labels = {v: [bits(KEY), bits(KEY)] for v in outputs}
    for v in outputs:
        labels[v][value[v]] = np.array([xor(o, value) for o in outputs[v]])

    T, A0, (gates, K, input_pads, gate_coins) = reduction(gates, outputs, labels)

    # Knowing c, we can say which s and E make A_0 = T(s) + E + c_1 K.
    value = evaluate(gates, c)
    s = value[1:]
    E = sum(product(pads[value[v]].P, pads[value[v]].Q) for v, pads in input_pads.items())
    for (a, b), (pad, R, R2) in zip(gates, gate_coins):
        a, b = xor(a, value), xor(b, value)
        s += list(a * b * pad.key)
        E += product(masked(R, a, pad.P), masked(R2, b, pad.Q))
    assert np.array_equal(A0, (combine(T, np.array(s)) + E + value[1] * K) % 2)


def check_labels(n=8):
    s = bits(n)
    def output(a):
        return (s[a[0]] + s[a[1]] + s[a[2]] + s[a[3]] * s[a[4]]) % 2
    for v, coin in itertools.product(range(n), (0, 1)):
        others = list(rng.integers(0, n, 4))
        c = (s[v] + s[(v + 1) % n]) % 2
        p, y = output([v] + others), output([(v + coin) % n] + others)
        label = y, (y + coin) % 2
        assert label[c] == p and label[1 - c] == (p + coin) % 2


if __name__ == "__main__":
    for check in check_decryption, check_reduction, check_labels:
        for _ in range(100):
            check()
        print(check.__name__, "passed")
