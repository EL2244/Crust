"""Runs the proof of Lemma 2.2 on random circuits with more AND gates than inputs.

A state is an integer whose bits are the inputs, the constant 1, and the gates.
An affine function of these is a mask, and its value is the parity of mask & state.
"""
import random

N, GATES = 13, 15
LATE = (N - 1) // 2
EARLY = GATES - LATE


def value(mask, state):
    return bin(mask & state).count("1") & 1


def random_circuit(rng):
    gates = [(rng.getrandbits(N + 1 + i), rng.getrandbits(N + 1 + i)) for i in range(GATES)]
    return gates, rng.getrandbits(N + 1 + GATES)


def evaluate(gates, x):
    state = x | 1 << N
    for i, (u, v) in enumerate(gates):
        state |= (value(u, state) & value(v, state)) << (N + 1 + i)
    return state


def find_pair(gates, states):
    """Two inputs that leave every late gate inactive."""
    seen = {}
    for y, state in enumerate(states):
        wires = tuple(value(w, state) for gate in gates[EARLY:] for w in gate)
        if wires in seen:
            return seen[wires], y
        seen[wires] = y


def restrict(gates, states, x, y):
    """The inputs that are left after one equation for each early gate."""
    subspace, fixed = range(2**N), []
    for u, v in gates[:EARLY]:
        name, w = next((name, w) for name, w in (("u", u), ("v", v), ("u+v", u ^ v))
                       if value(w, states[x]) == value(w, states[y]))
        subspace = [z for z in subspace if value(w, states[z]) == value(w, states[x])]
        fixed.append(name)
    return subspace, fixed


if __name__ == "__main__":
    rng = random.Random(1)
    print(f"{N} inputs, {EARLY} early and {LATE} late gates")
    print(f"{'direction d':15}{'we fix':32}{'inputs left':13}derivative on them")
    for _ in range(5):
        gates, output = random_circuit(rng)
        states = [evaluate(gates, x) for x in range(2**N)]
        x, y = find_pair(gates, states)
        subspace, fixed = restrict(gates, states, x, y)
        d = x ^ y
        derivative = {value(output, states[z]) ^ value(output, states[z ^ d]) for z in subspace}
        assert len(subspace) >= 2**(N - EARLY) and len(derivative) == 1
        print(f"{d:0{N}b}  {' '.join(fixed):32}{len(subspace):<13}always {derivative.pop()}")
