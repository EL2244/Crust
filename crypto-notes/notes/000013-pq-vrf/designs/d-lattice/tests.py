"""Writes vectors.json, compares ref.py with the C program, and attacks the scheme. usage: tests.py BUILD_DIRECTORY"""
import sys, subprocess, model
from ref import *
OUT = sys.argv[1]; SEED = bytes(range(32)); rng = np.random.default_rng(1)
def driver(*a): return subprocess.run([OUT + "/driver", *a], capture_output=True, text=True, check=True).stdout
def digest(b): return hashlib.sha256(b).hexdigest()
def numbers(x): return digest(",".join(map(str, x if isinstance(x, list) else x.ravel().tolist())).encode())
def say(*a): print(*a, flush=True)

vectors = {}
for name, count in ("5", 3), ("3", 3), ("1", 12):
    p = VRF(name); sk, pk = p.keygen(SEED); key = p.parse(pk); proofs = []
    for i in range(count):
        x, rnd = bytes([i])*i, bytes([i])*32; proof = p.prove(sk, x, rnd); y = p.evaluate(sk, x); assert p.verify(pk, x, proof) == y
        proofs.append(dict(x=x.hex(), rnd=rnd.hex(), refused=p.log, output=y.hex(), proof=proof.hex()))
    proof = bytes.fromhex(proofs[0]["proof"]); b = p.input(pk, b""); w = p.dot(b, sk["k"][None])[0]; c, z, z2 = p.decode(key, proof[:p.body]); message = p.message(key, b, proof[p.body:], c, z2)[0]
    vectors[name] = dict(seed=SEED.hex(), pk_bytes=len(pk), pk_sha256=digest(pk), tables={k: numbers(getattr(p, k)) for k in ("Gc", "Gz", "Fc", "Fz")},
        matrices=[numbers(a) for a in p.A], secrets=[numbers(s) for s in sk["s"]], noises=[numbers(e) for e in sk["e"]],
        first_proof=dict(w=[hex(y) for y in w], first_state=numbers(np.concatenate(p.draw(p.H(pk, b"", 3, SEED + bytes(34))))), c=numbers(c), z=numbers(z), z_after_layer_2=numbers(z2),
                         responses=numbers(p.fan(key, c, z2)[0]), message_sha256=digest(message), challenge=p.H(pk, b"", 1, message).read(p.T//8).hex()), proofs=proofs)
    say(f"category {name}: {count} of {count} proofs verified")
assert driver("vectors").split() == [v[k] for v in proofs for k in ("output", "proof")]; say("C and Python make the same 12 proofs, byte for byte")

def cheat(p, sk, pk, w, steps, tries):
    """An owner who claims w, and answers a set bit j by steps(state)[j] moves, with no care for secrecy."""
    key, b, claim = p.parse(pk), p.input(pk, b""), p.claim(w)
    for _ in range(tries):
        state = [0*y for y in sk["V"]]; state[1] += rng.integers(-9, 10, state[1].shape)
        bits = p.challenge(pk, b"", p.message(key, b, claim, state[0], p.stretch(key, *state[:2], p.masked(state)))[0]); end = moved(state, bits*steps(state))
        if abs(end[1]).max() <= p.Z and (body := p.encode(key, end)) and p.verify(pk, b"", body + claim): return body + claim
def moved(state, steps): return [y + sum(n*rot(v, j) for j, n in enumerate(steps)) for y, v in zip(state, sk["V"])]
signs = lambda n: lambda _: n*rng.choice([-1, 1], 128); true = p.evaluate(sk, b""); shifted = {}
for d, n in (3, 3), (2, 1), (17, 3), (7681, 1), (J << 34, 1):
    shifted[d] = got = cheat(p, sk, pk, [(w[0] + p.Q//d) % p.Q] + w[1:], signs(n), 12); assert (got and p.verify(pk, b"", got)) == (true if d == 3 else None); say(f"claim shifted by 1/{d}:", "refused 12 times" if not got else f"accepted, same output: {p.verify(pk, b'', got) == true}")

# Edge cases, all on the empty input. Each refused one is wrong in only one way.
def leftover():
    """A valid body but for the coder's starting integer, which is 1."""
    p.start = 1; got = p.prove(sk, b""); p.start = 0; return got
edges = {"longest claim": p.prove(sk, b"", claim=p.prefix(w, p.nmax)), "claim shifted by a third": shifted[3], "claim not clear": p.prove(sk, b"", claim=p.prefix(w, len(proof) - p.body - 1)),
         "coder does not end at zero": leftover(), "one more byte": proof + b"\0", "no claim": proof[:p.body]}
vectors["1"]["edges"] = []
for i, (why, got) in enumerate(edges.items()):
    y = p.verify(pk, b"", got); open(OUT + "/edge", "wb").write(got); assert y == (true if i < 2 else None) and driver("check", OUT + "/edge").strip() == (y or b"").hex()
    vectors["1"]["edges"].append(dict(case=why, x="", output=y and y.hex(), proof=got.hex()))
spec = open("SPEC.md").read(); assert all(h in spec for h in (digest(pk), proof[p.body:].hex(), vectors["1"]["first_proof"]["challenge"], digest(proof), true.hex(), f"{len(p.Gz)} entries"))
json.dump(dict(sorted(vectors.items())), open("vectors.json", "w"), indent=1); say("both verifiers agree on", len(edges), "edge cases")

# A key whose last layer encrypts k + 1/2 in one coefficient. By choosing signs, its owner gets responses for k or for k + 1.
for chosen in True, False:
    p = VRF("1"); honest = p.binding
    if chosen: p.binding = lambda head: honest(head)*(np.arange(36) > 0)[:, None]
    end = len(pk) - 1536*p.bind; at = end - 1536*p.rows[5]; head = pk[:at] + ((le(pk[at:at+6]) + p.D//2) % p.q).to_bytes(6, "little") + pk[at+6:end]
    bad = head + pack((sk["e"][6] - product(spectrum(p.binding(head)), sk["k"][None], p.q)[0]) % p.q, 48); key = p.parse(bad); outputs = set()
    seen = lambda s: p.fan(key, s[0], p.stretch(key, *s[:2], p.masked(s)))[0][:, 0, 0]
    for extra in 0, 1:
        k = sk["k"].copy(); k[0, 0] += extra
        got = cheat(p, sk, bad, p.dot(p.input(bad, b""), k[None])[0], lambda s: np.where(seen(moved(s, [1]*128)) - seen(s) == k[0, 0], 1, -1), 12)
        if got: outputs.add(p.verify(bad, b"", got))
    assert len(outputs) == 1 + chosen; say("half-integer key, binding matrix", "chosen by the owner:" if chosen else "hashed:", len(outputs), "accepted outputs")

# The simulator, under a uniform key, with the challenge programmed.
p = VRF("1"); fake = b"".join(pack(rng.integers(0, q, (n, 256)), (q-1).bit_length()) for n, q in zip(p.rows, p.mod)); key, b = p.parse(fake), p.input(fake, b""); table = {}
p.challenge = lambda pk, x, message: table[message]; ys = np.arange(-40, 41); pr = np.exp(-ys*ys*p.kappa/2/p.v)/(1 + 2.**-p.mu)**(ys % 2); made, sizes = 0, []
for i in range(60):
    state = p.draw(p.xof(9, bytes([i]))); state[0][0, :128] = rng.choice(ys, 128, p=pr/pr.sum()); claim = p.claim([le(rng.bytes(25)) for _ in range(4)])
    if abs(state[0]).max() > C or abs(state[1]).max() > p.Z: continue
    message, safe = p.message(key, b, claim, state[0], p.stretch(key, *state[:2], p.masked(state))); body = p.encode(key, state); sizes.append(p.last_bits/8)
    if safe and body: table = {message: state[0][0, :128] % 2}; assert p.verify(fake, b"", body + claim); made += 1
say(f"simulator: {made} accepted proofs from 60 states; mean coded length {np.mean(sizes):.1f} B")

# One step of the walk: each odd point receives its weight over mu, and no even point sends more than it has.
mu = 1 + mp.mpf(2)**-p.mu; N = int(p.S/model.derive(model.load()['1']).alpha**2); err = most = 0
for I in [N*i//16 for i in range(-160, 161)]:
    flow = lambda start, way: mp.exp(mp.mpf(I*I - start*start)/N/2/p.S)*p.odds(start, N)[(start >= 0) != (way > 0)]
    err = max(err, abs(mu*(flow(I - N, 1) + flow(I + N, -1)) - 1)); most = max(most, sum(p.odds(I, N)))
assert err < 2**-200 and most <= 1 + 2**-200; say(f"walk at the longest allowed move: relative error 2^{float(mp.log(err, 2)):.0f}; greatest chance of going on {float(most):.6f}"); err = 0
for line in driver("odds").splitlines():
    I, N, *o = line.split(); o = [mp.mpf(le(bytes.fromhex(y))) for y in o]; err = max(err, *(abs(y/o[2] - t) for y, t in zip(o, p.odds(int(I), int(N)))))
assert err < 2**-114; say(f"the C program's odds are within 2^{float(mp.log(err, 2)):.1f} of exact")

# The worked example of README.md, with X written as 1j.
mod = lambda x: complex(x.real % 10**4, x.imag % 10**4); a, s, e, y, c = 4172 + 6931j, 1 + 1j, 1 - 1j, 21 - 17j, 2 - 1j; t = mod(300 + e - a*s)
say("example: t", t, "a.y", mod(a*y), "z", y + c*s, "phase", mod(c*t + a*(y + c*s)), [round(x % 1, 4) for x in (3*.7183, 54*.7183, 46*.7183, 60*.7183 - .31, 43*.7183 + .155)])
