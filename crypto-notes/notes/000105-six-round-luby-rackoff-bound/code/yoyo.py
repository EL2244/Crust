"""The yoyo walk on five rounds (Section 4).

The walk turns back at each step with probability 1/N. We make this happen in
the middle of the walk, and see what an attacker would count there and elsewhere.
"""
import random
from collections import Counter, defaultdict

N, Q, GAMMA = 2**22, 2**17, 1
rng = random.Random(1)
f = [defaultdict(lambda: rng.randrange(N)) for _ in range(6)]

x = [0] * 7
x1 = []  # all that the attacker needs to keep
for step in range(Q):
    if step % 2 == 0:
        if step == Q // 2:
            f[2][x[2] ^ GAMMA] = f[2][x[2]]
        x[0] ^= GAMMA
        for d in range(1, 6):
            x[d + 1] = x[d - 1] ^ f[d][x[d]]
    else:
        x[6] ^= GAMMA
        for d in range(5, 0, -1):
            x[d - 1] = x[d + 1] ^ f[d][x[d]]
    x1.append(x[1])


def repeats(step, reach=Q // 2 - 100):
    """How often differences across a step repeat, relative to random words."""
    # An encryption step keeps x1, so only every second difference is new.
    diffs = [x1[step + k] ^ x1[step - 1 - k] for k in range(1, reach, 2)]
    pairs = sum(c * (c - 1) for c in Counter(diffs).values())
    return pairs * N / (len(diffs) * (len(diffs) - 1))


print(f"at the step to a twin: {repeats(Q // 2):.2f}")
print("at other steps:", *(f"{repeats(Q // 2 + k):.2f}" for k in (-4, -2, 2, 4)))
