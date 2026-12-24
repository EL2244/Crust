"""Key recovery from a receiver who reveals whether decapsulation found a candidate (Section 5.4)."""
import numpy as np
from overlap import finish
from toy import G, candidates, encrypt, first, kappa, keygen, n, p, pairs, rest, rng, second, subset, vanishing


def attack(public, has_candidate):
    C0, C1 = public

    def large(I, J):
        """Whether the halves overlap enough for two quarters to determine the message. A random Gamma
        silences the other two. It adds a stray equation about one time in 37, so a yes is confirmed."""
        V, V_perp, _ = encrypt(public, np.zeros(kappa, dtype=np.int64), I, J)
        return all(has_candidate((V, V_perp, rng.integers(p, size=(G, 2 * G + 1)))) for _ in range(3))

    def half(J, answer):
        while large(I := subset(n, n // 2), J) != answer:
            pass
        return I

    # Walk from a half with a large overlap towards one with a small overlap, and bisect for the
    # exchange that changes the answer. It brings in a position, the dud, whose image is outside J.
    J = subset(n, n // 2)
    yes, no = set(half(J, True)), set(half(J, False))
    out, into = sorted(yes - no), sorted(no - yes)
    after = lambda steps: sorted(yes & no) + into[:steps] + out[steps:]
    low, high = 0, len(out)
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if large(after(middle), J) else (low, middle)
    I, dud = after(low), into[low]

    # I is on the threshold, so the answer changes exactly if the dud replaces a position of the overlap.
    S = [i for i in I if not large([dud if x == i else x for x in I], J)]
    X, Y = pairs(vanishing(C0, rest(S)), vanishing(C1, rest(J)), first)
    if len(X) > G - n // 2 + len(S):  # the first block does not determine the partners, so start again
        return attack(public, has_candidate)
    return finish(vanishing(C0, second)[:, :n + G], vanishing(C1, second)[:, :n + G], n, X, Y)


if __name__ == '__main__':
    print('%d positions' % n)
    print('ciphertexts   permutation recovered')
    for _ in range(10):
        public, a, origin = keygen()
        queries = []

        def has_candidate(ciphertext):
            queries.append(ciphertext)
            return bool(candidates(a, ciphertext))

        found = attack(public, has_candidate)
        print('%11d   %s' % (len(queries), found == list(origin)), flush=True)
