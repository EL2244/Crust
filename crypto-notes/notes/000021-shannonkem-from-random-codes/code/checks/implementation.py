"""The two rare events on which the library's running time depends, the ranges that its decoder needs,
and the number of test inputs for that decoder."""

from fractions import Fraction as Fr
from math import exp, isqrt, log, log2
from sets import agree, fields, sets

EVENTS = fields('implementation/events.out')


def products(s):
    """-lg of the bound on the probability that the registers or accumulators do not suffice, on either back end."""
    rows = [x for x in EVENTS if x[0] == s.name]
    assert [x[5] for x in rows] == ['2', '1'] and all(list(map(int, x[1:4])) == [s.k, s.ta, s.la] for x in rows)
    x = Fr(10102, 10000) * sum(Fr(float.fromhex(y)) for x in rows for y in x[7:9])
    bits = max(e for e in range(900) if x * 2**e < 1)
    assert bits >= s.m0 + 48
    return bits


def rows(s):
    """The number of rows that the sender generates, and the constants in the proof that it suffices."""
    assert (
        (1 + exp(-s.tb / 32)) ** s.lb < 1.09
        and 0.694 > log(2)
        and 1.1 * 1.0102 < 4
        and 8 * (3 * s.tb // 64) + 1 <= s.tb / 2
    )
    lt = s.lb * s.tb
    r = isqrt(lt * (s.m0 + 2) * 347 // 1000)
    assert 1000 * r * r <= 347 * lt * (s.m0 + 2) < 1000 * (r + 1) ** 2
    return -(-(lt // 2 + r + 3) // 8) * 8


if __name__ == '__main__':
    S = sets()
    assert [x[:7] for x in EVENTS] == fields('implementation/rules.txt')
    # The second program agrees with the first.
    SECOND = fields('implementation/second.out')
    assert len(SECOND) == len(EVENTS)
    for x, y in zip(EVENTS, SECOND):
        assert abs(log2(sum(map(float.fromhex, x[7:9]))) - float(y[0])) < 0.05
    agree('-lg Pr[registers or accumulators run out]', map(products, S))
    agree('rows generated, as a percentage of l_B t', [round(100 * rows(s) / (s.lb * s.tb)) for s in S])
    assert all(
        (s.b, s.up['h'], s.low['h']) == (8, 8, 16)
        and s.G == 6
        and s.R < 32
        and s.la <= 128
        and s.la * s.lb < 2**15 - 1
        and s.up['clip'] <= s.M
        and all(4 <= l['most'] <= 7 for l in (s.up, s.low))
        for s in S
    )
    assert all(s.up['clip'] - s.up['lo'] < 256 for s in S)
    ids = [int(x[1], 16) for x in fields('../implementation/vectors/decoder.txt')]
    agree('decoder inputs among the test vectors', [ids.count(s.id) for s in S])
