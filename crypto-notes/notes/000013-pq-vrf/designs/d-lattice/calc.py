"""Prints every computed number of README.md, SPEC.md and proofs.md. Times come from time.out."""
import sys, re, warnings
sys.dont_write_bytecode = True; warnings.simplefilter("ignore")
from model import *
from sympy import isprime
def level(e, cat=1): return f"block {e.beta}, margin {e.margin(cat):.1f} ({e.binding(cat)})"
SETS = load(); MS = {k: float(v) for k, v in re.findall(r"(\w+) ms: (?:mean )?([\d.]+)", open(HERE + "/time.out").read())}; MAIN = SETS["1"]; main = derive(MAIN)
work = lambda P: P["T"]*P["ranks"][3]*(80 + 4*P["ranks"][2] + 4*P["bind"] + P["m"]*P["places"]/17)          # vector operations, for estimates of time
passes = lambda o: o.attempts*(1.35 + .75*o.walk*o.bounds)
samples = lambda P, rho: derive(P).samples(rho); store = lambda P, rho: samples(P, rho)*(256*P["ranks"][3] + P["m"])*rho/8e9
slow = lambda P, rho: log2(6*samples(P, rho)*(1344 if P["cat"] == 1 else 1088)/153600)                       # six gates an added bit, against one Keccak call
wide = lambda o, P, rho: o.fragile(rho, o.noise(rho)*sqrt((o.samples(rho)*3.2**2/2 + 256*P["ranks"][3])/(o.samples(rho)/3 + 256*P["ranks"][3])))
def steps(P, o):
    """Numbers inside the proofs of Lemma 6 and Theorem 3."""
    p = SimpleNamespace(**P); line = p.v/(p.kappa + p.weight); ends = gauss(p.v/p.kappa, 8, 1/(1 + 2.**-p.mu))[2]**p.T*gauss(p.v, p.Z)[2]**(256*p.ranks[0])
    tau = np.cumprod([1, *p.radices]); floors = 256*(sum(t*r*n for t, r, n in zip(tau, p.radices, [p.ranks[2]]*3 + [p.ranks[3]])) + p.T*p.bind)
    print(f"  inside the proofs: deviation along a line {sqrt(line):.2f}, terms after the 24th 2^{-575/2/line/log(2):.0f}; c and z within bounds {ends:.3f};",
          f"every element of k divisible 2^{p.ranks[3]*(p.m - 1 + 256*log2(2/3)):.0f}; a floor equal to p 2^{log2(floors/p.q):.1f}; 4,096 failures 2^{4096*log2(1 - o.proved):.0f}")
for name, P in SETS.items():
    o = derive(P); p = SimpleNamespace(**P); assert isprime(p.q) and p.q % 2**(p.delta + 2) == 1 and o.bad < -2*p.T and o.gap < -p.T and o.badkey < -128 and all(x[4] % 4 == 0 and x[0] - x[1]*x[2] >= 2 for x in p.layers)
    print(f"Category {name}: proof {o.proof:.2f} B on average, at most {p.body + o.nmax}; over {p.body + round(o.claim) + 4} B with chance 2^{log2(o.longer(round(o.claim) + 4)):.1f}; key {o.pk} B {o.key}")
    print("  bytes:", {k: round(float(v), 1) for k, v in o.parts.items()}, f"padding {p.body - sum(o.parts.values()):.1f}, claim {o.claim:.1f}; {8*o.parts['z']/256/p.ranks[0]:.2f} bits for each coefficient of z")
    print(f"  deviations: c {sqrt(p.v/p.kappa):.2f}, z {sqrt(p.v):.1f}; masks {o.floors}; draws {o.draws}; alpha {o.alpha:.5f}; long key 2^{o.badkey:.1f}")
    print(f"  passes: walk {o.walk:.3f}, bounds {o.bounds:.3f}, guard {o.guard:.3f}, length {o.fits:.3f}; attempts {o.attempts:.2f}")
    print(f"  Lemma 2: a row 2^{o.row:.1f}, exceptions 2^{o.bad:.1f}. Lemma 6: masks 2^{o.conv:.0f}, attempt 2^{o.sampler:.2f}")
    print(f"  Theorem 3: gaps 2^{o.gap:.1f}, Cantelli {o.cantelli:.3f}, good end {o.good:.3f} with at most {o.H} odd, each {o.per_odd:.5f}, guard {1 - o.H*o.per_odd:.3f}; success at least {o.proved:.3f}")
    for rho in p.rho, p.rho - 12:
        f = o.fragile(rho, o.noise(rho)); print(f"  Theorem 4 at 2^{rho}: {o.samples(rho)} samples, noise 2^{log2(o.noise(rho)):.2f}, fragile 2^{f:.2f}, each request 2^{(each := log2(2**f + (2**o.sampler + 2**-108)/o.proved)):.2f};", level(instances(dict(P, rho=rho))["k"][3], p.cat))
        print(f"    the reduction holds {store(P, rho):.0f} GB and hashes 2^{slow(P, rho):.1f} times more slowly; noise of deviation 3.2 gives each request 2^{log2(2**wide(o, P, rho) + (2**o.sampler + 2**-108)/o.proved):.2f}")
    steps(P, o)
    for k, (n, q, m, e) in instances(P).items(): print(f"  {k}: rank {n}, modulus 2^{log2(q):.0f}, {m} samples: {level(e, p.cat)}"); assert e.margin(p.cat) >= 10
    s = work(P)/work(MAIN); t = dict(prove_ms=int(round(MS["prove"]*s*passes(o)/passes(main), 0 if name == "1" else -1)), verify_ms=round(MS["verify"]*s)); print("  ms:", t); assert each < (-90 if name == "1" else -93)
print(f"Our proof is {main.proof/2420:.3f} of an ML-DSA-44 signature")
repay = lambda proof, pk: math.ceil((main.pk - pk)/(proof - main.proof))      # quoted: LaV from 2022/141, the Ascon VRF from ../d-symmetric/README.md
print(f"Sent in full, the 128 responses would take {128*9216*23/8e6:.1f} MB. Proofs after which the key pays for itself: LaV {repay(10640, 5949)}, Ascon VRF {repay(3464, 56)}.",
      f"Times over the Ascon VRF's: prove {MS['prove']/3.3:.0f}, verify {MS['verify']/1.4:.0f}")
r = MAIN["ranks"]; rows = [24, 36, 36, 36, 36, 72]; cols = [3, 4, 9, 9, 9, 9]
print(f"The C program holds {2048*(sum(rows) + 8 + 8*36)/1e6:.1f} MB for a key and {2048*sum(a*b for a, b in zip(rows, cols))/1e6:.1f} MB of shared matrices. Verifying from nothing takes {MS['setup'] + MS['parse'] + MS['verify']:.0f} ms.",
      f"Roundings: {sum(main.floors)} masked, {256*(36*21 + 72*64 + 8*128)/1e6:.1f} million guarded. Scalar samples: {4*main.samples(192)/1e6:.1f} million. A typical claim has {8*main.claim/4:.1f} places.")

print("\nOther sets of the lattice VRF")
for name, change in ("fewer attempts", dict(mu=9)), ("more attempts", dict(mu=5)), ("no margin on the first secret", dict(weight=256)):
    P = tune(dict(MAIN, **change), 1.6); o = derive(P); ms = round(MS["prove"]*passes(o)/passes(main), -1)
    print(f"  {name}: {o.proof:.0f} B, key {o.pk}, {o.attempts:.1f} attempts, {ms} ms; s0 {level(instances(P)['s0'][3])}; {json.dumps({k: v for k, v in P.items() if v != MAIN[k]})}")
P = dict(MAIN, ranks=[3, 4, 9, 44], places=224, rho=220); o = derive(P); s = work(P)/work(MAIN); f = o.fragile(220, o.noise(220))      # proofs.md, section 9
sampler = o.draws*15*sqrt(P["v"])*2.**-159 + P["T"]*2**-143.6; each = log2(2**f + 2**o.gap + (sampler + 2**-138)/o.proved); assert each < -129
t = dict(prove_ms=int(round(MS["prove"]*(s*passes(o) + .35*(1.8 - s)*o.attempts)/passes(main), -1)), verify_ms=round(MS["verify"]*s))    # wider tables slow the sampler by about 1.8
print(f"  2^-128 a request: {o.proof:.0f} B, at most {P['body'] + o.nmax}, key {o.pk}, {o.attempts:.2f} attempts, success at least {o.proved:.3f}, {t}; fragile 2^{f:.2f}, attempt 2^{log2(sampler):.1f}, each request 2^{each:.2f}; {o.samples(220)} samples;", [level(x[3]) for x in instances(P).values()])
print(f"    the reduction holds {store(P, 220):.0f} GB and hashes 2^{slow(P, 220):.1f} times more slowly; noise of deviation 3.2 gives each request 2^{log2(2**wide(o, P, 220) + 2**o.gap + (sampler + 2**-138)/o.proved):.2f}")
n = P["ranks"]; layers = [(1, 4*n[2], n[2]), (4, 4*n[2], n[2]), (16, 4*n[2], n[2]), (64, 2*n[3], n[2]), (128, P["bind"], n[3])]      # responses, rows, columns
gates = o.attempts*o.walk*o.bounds*sum(k*(256*a*(b + 1) + 1024*(a + b)) for k, a, b in layers)*6*48*48                    # products of 48 bits alone, at six gates an added bit
m = [x[3].margin(1) for x in instances(P).values()]; keys = log2(2*gates*(2**-m[0] + 2**-m[1] + 4*2**-m[2])) - 143; last = log2(2*(gates + 6*o.samples(220)*256*n[3]*220)) - m[3] - 143
print(f"    simulating a proof takes 2^{log2(gates):.0f} gates; linear in cost, with 2^143 gates at category 1, twice the six terms for the key are 2^{keys:.0f} a request (2^{64 + keys:.0f} after 2^64), and twice the last 2^{last:.0f} (2^{64 + last:.0f})")
print("  at the hash queries of 2^64 proofs, twice the root in Theorem 4 is 2^%.0f" % (1 + (64 + log2(2 + 2*main.attempts) - 135)/2))
lengths = main.nmax - int(main.claim); print(f"  the term 2^-90: {lengths} lengths of claim, four scalars and two sides take {log2(8*lengths):.1f} bits; the root equals 2^64 such terms at W = 2^{135 - 2*(90 - 64)}; twice seven advantages take {log2(14):.1f} bits")
m = [x[3].margin(1) for x in instances(dict(MAIN, rho=180)).values()]; one = log2(2*(2**-m[0] + 2**-m[1] + 4*2**-m[2] + 2**(slow(MAIN, 180) - m[3])))
print(f"  linear in cost, at the cost of category 1 and the modulus 2^180 with its slower hash, twice the seven advantages are 2^{one:.1f} a key")

print("\nThe sponge on an ideal permutation, by Theorem 1 of note 000012. A call that absorbs and squeezes k blocks in all costs 2k - 1. The input has 32 bytes.")
def sponge(P, coin=16):
    """The costs of honest hashing. Every call of H absorbs pk again. A point counts once, since a game can keep its answers."""
    p, o = SimpleNamespace(**P), derive(P); rate = 168 if p.cat == 1 else 136; size = lambda q: ((q - 1).bit_length() + 7)//8
    blocks = lambda absorbed, read: absorbed//rate + math.ceil(read/rate); call = lambda absorbed, read: 2*blocks(absorbed, read) - 1
    n = p.ranks[:2] + [p.ranks[2]]*4 + p.ranks[3:]; rows = [a*r for a, r in zip(n[1:], [x[2] for x in p.layers] + p.radices)] + [p.bind]; mods = [2**x[0] for x in p.layers] + [p.q]*5
    head = 11 + o.pk + 8 + 32 + 1; cells = p.T*(256*p.bind*size((p.q >> p.delta) + 1) + p.m*p.places//8)
    b, out, coins, challenge = (head, 32*n[6]*p.places), (head + p.m*p.bits//8, 32), (head + 66, coin*(o.draws + p.T)), (head + 2 + round(o.claim) + cells, p.T//8)
    proof = lambda tries, f=call: f(*b) + f(*out) + tries*(f(*coins) + f(*challenge)); delta = lambda s: log2(12*s**1.5*2.**-(800 - 4*rate) + 9*s**1.5*2.**-800)
    shared = sum(call(12, 256*rows[i]*n[i]*size(mods[i])) for i in range(6))
    key = call(43, 24*256*n[0] + 256*(sum(n[1:]) + sum(rows))*256/255) + call(11 + o.pk - o.key["bind"], 256*p.bind*n[6]*size(p.q))
    print(f"  b {call(*b)}, output {call(*out)}, coins {call(*coins)} and challenge {call(*challenge)} an attempt; a verification {call(*b) + call(*challenge) + call(*out)}, at points that the prover has read;",
          f"once for a key {key}, once for all keys {shared}")
    for what, tries in ("mean", o.attempts), ("proved", 1/o.proved), ("a stop at", 3.2), ("a stop at", 6): print(f"    {what} attempts, {tries:.2f}: a proof and its output 2^{log2(proof(tries)):.2f}, after 2^64 of them 2^{delta(2**64*proof(tries) + key + shared):.2f}")
    print(f"    distance 2^{delta(2.**64):.2f} at 2^64 calls, void from 2^{brentq(lambda e: delta(2**e), 10, 300):.2f};",
          f"a prover that keeps the state after pk runs the permutation 2^{log2(proof(o.attempts, lambda a, r: blocks(a, r) - (11 + o.pk)//rate)):.2f} times for a proof")
for name, P in SETS.items(): print(" Category", name); sponge(P)
print(" The set of section 9"); sponge(dict(MAIN, ranks=[3, 4, 9, 44], places=224, rho=220), 20)

print("\nShare of the time")
NS = json.load(open(HERE + "/../../model/timings.json"))["ns"]; hashed = 128*(3*2048 + 100) + 9216*25
print(f"  hashing: {hashed} B, {hashed*NS['shake128_long_byte']/1e6/MS['verify']:.2f} of a verification")
