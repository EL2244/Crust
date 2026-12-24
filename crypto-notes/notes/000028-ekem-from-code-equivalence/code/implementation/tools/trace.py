"""Checks that the execution trace of a call does not depend on its secrets. Run make.sh and watch.py first.

    python3 tools/trace.py 37 64 9 6     a small set (p, n, w, kappa): many calls, and a deliberate leak as a control
    python3 tools/trace.py               eKEM itself: a few calls

A trace may depend on the bit lists in a public key or ciphertext, so calls are grouped by these, and within a group all checksums must be
equal. It also depends on the public seed sigma, which the test program lets us fix. At full size, encapsulation and decapsulation are
traced in the release program.
"""
import random
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict, namedtuple
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / 'bin'
SMALL = len(sys.argv) > 1
SIZE = sys.argv[1:] or ['37', '12628', '1600', '99']
p, n, w, _ = map(int, SIZE)
G = 2 * w
Result = namedtuple('Result', 'output key log')


def length(bits, symbols=0):
    return -(-bits // 8) + 2 * -(-symbols // 3)


# Where the parts of a ciphertext begin. It starts with the bit list of V.
V_SYMBOLS, GAMMA_BITS = length(2 * G), length(2 * G, G * (G + 2))
GAMMA_SYMBOLS, TAG = GAMMA_BITS + length(G), GAMMA_BITS + length(G, G * (G + 3) // 2)
key_bits = lambda public: public[66:66 + length(n // 2 + w)]
text_bits = lambda ct: ct[:V_SYMBOLS] + ct[GAMMA_BITS:GAMMA_SYMBOLS]


def run(program, call, data=b'', secret=None, **env):
    """Addresses are not randomised, and arguments and environment have the same length in calls that are compared."""
    with tempfile.TemporaryDirectory() as folder:
        files = ['key', 'secret'] if secret else ['key']
        Path(folder, 'secret').write_bytes(secret or b'')
        Path(folder, 'input').write_bytes(data)
        with open(Path(folder, 'input'), 'rb') as inp:
            done = subprocess.run(['setarch', '-R', BIN / program, call, *(SIZE if 'test' in program else []), *files], cwd=folder,
                                  stdin=inp, capture_output=True, env={k: str(v) for k, v in env.items()}, check=True)
        return Result(done.stdout, Path(folder, 'key').read_bytes(), done.stderr.decode().split())


def each(f, items):
    with ThreadPoolExecutor(4) as pool:
        return list(pool.map(f, items))


def outcome(secret, ct, accepted):
    """With LEAK=1 the test program prints, for each of the 15 systems, 1 for a candidate plus 2 once one has had the right tag."""
    systems = [int(x) for x in run('ekem-test', 'decaps', ct, secret, LEAK=1, BYTE=56).log[:15]]
    return 'accepted' if accepted else 'right tag but rejected' if systems[-1] > 1 else 'wrong tag' if any(systems) else 'no candidate'


def changed(ct):
    """Valid encodings that differ from ct."""
    coins = random.Random(1)
    put = lambda at, new: ct[:at] + new + ct[at + len(new):]
    noise = lambda size: b''.join(coins.randrange(p**3).to_bytes(2, 'little') for _ in range(size // 2))

    def one_symbol(at):
        v = int.from_bytes(ct[at:at + 2], 'little')
        return put(at, (v - v % p + (v + 1) % p).to_bytes(2, 'little'))

    yield put(TAG, bytes([ct[TAG] ^ 1]))
    yield put(V_SYMBOLS, noise(length(0, G * G // 2)))
    if SMALL:
        yield from map(one_symbol, (length(2 * G, G), GAMMA_BITS - 4, GAMMA_SYMBOLS + 6, TAG - 4))
        for start, end in (V_SYMBOLS, GAMMA_BITS - 2), (GAMMA_SYMBOLS, TAG - 2):
            yield put(start, bytes(end - start))
            for rows in sorted({1, 2, 3, 4, G // 4, G // 2, G}):
                yield put(start, noise(min(length(0, rows * G), end - start)))


def compare(call, bit_lists, results, leak):
    groups = defaultdict(list)
    for bits, result in zip(bit_lists, results):
        groups[bits].append(result.log[-1])
    equal = all(len(set(sums)) == 1 for sums in groups.values())
    sizes = sorted(map(len, groups.values()), reverse=True)
    print(f'  {call}: groups of {sizes} calls, checksums', 'equal' if equal else 'differ', flush=True)
    assert sizes[0] > 1, 'no two calls had the same bit lists; try other seeds'
    assert equal != leak


def test(calls, leak):
    seeds, env = range(10, 10 + calls), {'LEAK': int(leak), 'BYTE': 56}
    program = 'ekem-test-watched' if SMALL else 'ekem-watched'
    keys = each(lambda s: run('ekem-test-watched', 'keygen', SEED=s, OPEN=7, **env), seeds)
    compare('keygen', [key_bits(k.output) for k in keys], keys, leak)
    public, secret, _ = keys[0]
    sent = each(lambda s: run(program, 'encaps', public, SEED=s, **env), seeds)
    lists = [text_bits(s.output) for s in sent]
    while len(set(lists)) == len(lists):  # the release program draws its own coins, so repeat until two lists agree
        sent.append(run(program, 'encaps', public, SEED=10 + len(sent), **env))
        lists.append(text_bits(sent[-1].output))
    compare('encaps', lists, sent, leak)

    # Honest ciphertexts; other halves I and J; changed ciphertexts; the secret part of another key pair.
    usual = max(lists, key=lists.count)
    ct = sent[lists.index(usual)].output
    halves = each(lambda s: run('ekem-test', 'encaps', public, SEED=10, OPEN=s, BYTE=56), seeds[1:])
    cases = [(secret, s.output) for s in sent + halves] + [(secret, c) for c in changed(ct)]
    cases += [(public + k.key[len(public):], ct) for k in keys[1:]]
    received = each(lambda case: run(program, 'decaps', case[1], case[0], **env), cases)
    compare('decaps', [text_bits(c) for _, c in cases], received, leak)
    if not leak:
        shared = {s.key for s in sent}
        seen = Counter(each(lambda x: outcome(*x), [(*c, r.key in shared) for c, r in zip(cases, received) if text_bits(c[1]) == usual]))
        print('  the largest group of decapsulations:', dict(sorted(seen.items())))
        assert len(seen) == 4, 'an outcome is missing from the group; try other seeds'


print('p, n, w, kappa =', *SIZE, flush=True)
test(24 if SMALL else 2, leak=False)
if SMALL:
    print('control, with a table look-up at a secret index')
    test(6, leak=True)
