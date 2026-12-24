"""Prints every computed number in README.md and proofs.md, as tables.md."""
import json, os
from math import log2, log, comb, lgamma, pi
import numpy as np
from scipy.stats import binom
from walk import tables_needed
HERE = os.path.dirname(os.path.abspath(__file__))
M = json.load(open(os.path.join(HERE, "../../model/timings.json"))); NS = M["ns"]
def ms(one=0, many=0, ns=0):
    """SHA-256 compressions in one lane and in sixteen, by the rule of model/timings.md. A wide tree node or an output costs two."""
    return float("%.2g" % (M["overhead_factor"]*(one*NS["sha256_x1"] + many*NS["sha256_x16"] + ns)/1e6))
GATHER, LOG_NS = 10.3, 20            # timings.md; a guess for one logarithm
N, P = 2**20, 1e-3
ROWS = []
def add(name, setting, proof, pk, state, kg, ev, pr, vf):
    ROWS.append(dict(name=name, setting=setting, proof_bytes=proof, pk_bytes=pk, state_bytes=state, keygen_ms=kg, eval_ms=ev, prove_ms=pr, verify_ms=vf))
def size(n, l=0, p=0, lam=16): return (2*lam if l else lam) + 2*lam*max(0, n-l-p)

# ---- trees and chains
for n in (10, 20, 30):
    add("Merkle table", f"2^{n} slots, any order", size(n), 48, 32+64*2**(n//2), ms(many=4*2**n), ms(3), ms(3, 4*2**(n//2)), ms(2*n+3))
    add("Chain tree", f"2^{n} slots, in order; chains of 1,024", size(n, 10), 32, 32+64*2**(n-10)+32*1024,
        ms(many=2**n) if n > 13 else ms(2**n), ms(3), ms(3), ms(1024+2*(n-10)+2))
add("Chain", "2^20 slots, in order", 32, 32, 21*32, ms(N), ms(12), ms(12), ms(3))

# ---- short nodes
add("Self-salting chain", "2^20 slots, all opened in order", 17, 50, 21*34, ms(N), ms(12), ms(12), ms(3))
add("Audited Merkle table", "2^20 slots, any order", 16+16*20, 48, 32+32*1024, ms(many=4*N), ms(3), ms(3, 4096), ms(24))
add("Audited chain tree", "2^20 slots, in order; 32 KiB read", 32+16*10, 32, 32+64*1024, ms(many=N), ms(3), ms(3), ms(1037))

# ---- lotteries: windows of w slots with m secrets, e slots for each beacon, and 2^h chains
def forfeit(w, m): return binom.sf(np.arange(m, m+400), w, P).sum()/(w*P)
def lottery(w, m, e, h, slots=N):
    """Worst case: the chain, the search for the position, and the window's draws."""
    draws = w + 16*m if e == 1 else m + w//e
    return np.array([slots//w*m/2**h + 3, 2*m + draws + (2*h*max(m, 16) if slots == N else 20*h), GATHER*draws + (e > 1)*LOG_NS*draws])
L = next(m for m in range(1049, 2000) if binom.sf(m, N, P) < 2.**-128)
add("Spend-on-win lottery, one beacon", "2^20 slots, rate at most 1/1,000", 32, 32, 32*L, ms(L), ms(6), ms(6), ms(*lottery(N, L, N, 0)))
add("Spend-on-win lottery, one beacon", "2^30 slots; position sent", 34+320, 32, 32*L+64*1024, ms(many=1024*L), ms(6), ms(6), ms(*lottery(N, L, N, 10, 2**30)))
for w, m, h in ((4096, 16, 3), (8192, 24, 0), (256, 6, 4)):
    k = N//w*m
    add("Spend-on-win lottery, a beacon in each slot", f"2^20 slots, rate at most 1/1,000; windows of {w:,} with {m} secrets, forfeiting 2^{log2(forfeit(w, m)):.1f} of the wins",
        32+32*h, 32, 32*k//2**h + 64*2**h, ms(many=k*16/2**h) if h else ms(k), ms(1), ms(3), ms(*lottery(w, m, 1, h)))

# ---- Winternitz leaves
def trials(v, w):
    S = v*(w-1)//2
    return w**v/sum((-1)**j*comb(v, j)*comb(S-j*w+v-1, v-1) for j in range(S//w+1))
T = trials(16, 256); OTS = 16+2+256; SIG = np.array([1023+13+8, 4096, 0])
CLOCKS = 32*8192+8*48+32          # the tree of 8,192 clocked keys, the eight keys of a run with their clocks, and the next seed
add("Spend-on-win lottery with a clocked signature", "2^20 slots, rate at most 1/1,000, one beacon", 32+OTS+16*13, 64, 32*L+CLOCKS,
    ms(L, 8192*(4104+1024)), ms(6), ms(6, 4096+T), ms(*(lottery(N, L, N, 0) + SIG)))
add("The same, with 13 chains of 1,024", "2^20 slots; a three-byte counter, and the clock in a spare lane", 32+16+3+16*13+16*13, 64, 32*L+CLOCKS,
    ms(L, 8192*(14*1024+8)), ms(6), ms(6, 16*1024+trials(13, 1024)), ms(*(lottery(N, L, N, 0) + [13+8, 16*1024, 0])))
add("Lottery with a clocked signature, a beacon in each slot", "2^20 slots", 128+OTS+16*13, 64, 32*512+64*8+CLOCKS, ms(0, 8192*(4104+1024)), ms(1), ms(6, 4096+T), ms(*(lottery(4096, 16, 1, 3) + SIG)))
for l in (10, 11):
    add("Chain tree with a clocked signature", f"2^20 slots; chains of {2**l:,}", size(20, l)+OTS+16*(l-7), 48, 32+64*2**(20-l)+32*2**l+CLOCKS, ms(0, N+8192*(4104+1024)), ms(3), ms(3, 4096+T), ms(2**l+23+1023+11, 4096))
add("Chain tree with a signature in every slot", "2^20 slots, in order", size(20, 10)+OTS+160, 48, 32*N, ms(many=4105*N), ms(3), ms(3, 4096+T), ms(1047+18, 4096))
add("Merkle table with a signature in every slot", "2^20 slots", size(20)+OTS, 48, 64*N, ms(many=4108*N), ms(3), ms(3, 4096+T), ms(51, 4096))
add("VRF inside a stock LMS signature", "2^20 slots, SHA-256, chains of 256", 4+4+32+34*32+4+640, 56, 64*N, ms(many=(34*256+20)*N), ms(20, 34*256), ms(20, 34*256), ms(62, 34*256))
for n, v, w in ((0, 16, 256), (0, 8, 65536), (20, 16, 256), (20, 32, 16)):
    leaf, lanes, t = v*w + v//2 + 3, max(v, 16)*w, trials(v, w)
    add("One-input VRF", f"2^{n} slots, chains of {w:,}", 16+32*v+32*n, 48, 32+(64*2**n if n else 0), ms(many=leaf*2**n if n else lanes),
        ms(v//2+3, lanes+t), ms(v//2+3, lanes+t), ms(v+2*n+6, lanes+t))
add("Two opposite chains", "2^20 slots, one opened in each 1,024", 64+320, 48, 32+64*1024, ms(many=2*N), ms(1026), ms(1026), ms(1023+25))
def blocks(n): return (n+72)//64
for lq, a, flat in ((2, 10, 0), (2, 6, 1), (10, 20, 0), (10, 14, 1), (20, 26, 0)):
    k = tables_needed(2**lq, 2**a); head = 17 if flat else 49        # a listed key enters by two cached states of SHA-256
    ev = sum(blocks(head+44+16*j) for j in range(k)) + k + blocks(head+16*k+40)      # indices, secrets or leaves, and the output, on 32-byte inputs
    add("Secret walk" + ", tables in the key"*flat, f"{2**lq:,} proofs on arbitrary inputs; {k} tables of 2^{a}", k*(16 if flat else 16+32*a), 16+32*k*2**a if flat else 48,
        32+2*32+16 if flat else 32+k*64*2**(a//2), ms(many=(2 if flat else 4)*k*2**a), ms(ev), ms(ev, 0 if flat else 4*k*2**(a-a//2)), ms(ev) if flat else ms(ev+blocks(1+32*k), 2*a*max(k, 16)))

print("# Tables printed by calc.py\n")
print("These are the computed figures behind [the table VRFs](README.md) and [their proofs](proofs.md). Sizes, in bytes, are *computed*, and times, in milliseconds, are *estimated* for SHA-256. Measured times for five rows are in the README of [the C prototype](c/README.md). The prover's state is mostly a cache.\n")
print("Each design commits to secrets by hashing them into its key, and proves an output by opening some of them. Except in the secret walk, an output belongs to a *slot*, an input numbered in advance, which may be paired with any message. In the [chain tree](README.md#1-the-chain-tree) the secrets form hash chains, in which each value is the hash of the next, and the key is the Merkle root of the chains' *heads*, the values computed last. An opening also exposes the earlier values of its chain, so the slots of a chain are used in order. The *chain* is the case of a single chain. In its row the verifier keeps the last proof, and is timed at the next slot. The *Merkle table* is the case of chains of length one, with 16-byte secrets and a salt in the key, and its slots may be opened in any order.\n")
print("Two forms of the VRF use hashes shorter than 256 bits. In the [self-salting chain](README.md#the-self-salting-chain) each 136-bit value is a hash of the next two, and the verifier holds the two values before the one that it checks. In the [audited](README.md#the-audited-table) forms a trusted *registrar* reads the owner's heads, then draws a salt and builds a tree of 128-bit nodes over them. The setting \"32 KiB read\" gives the size of the heads that the registrar reads for the chain tree.\n")
print("The [spend-on-win lottery](README.md#3-the-spend-on-win-lottery) proves only wins. Each slot has a value that depends on the owner's secrets and on a *beacon*, a public random value, and the slot wins if its value is below the owner's rate of winning. The owner registers a *cap* on that rate before the beacons, and the settings give it as \"rate at most\". The slots are cut into *windows*, each with a fixed number of consecutive secrets of one chain, and a secret is spent only at a *candidate*, a slot whose value is below the cap. Wins that come after a window has spent its secrets cannot be proved, and are *forfeited*. The verifier finds the position of a secret on its chain by hashing it until it leads to the key, except in the setting \"position sent\", where the proof carries the position in two more bytes.\n")
print("Some rows add a forward-secure [signature](README.md#6-signatures-and-stock-verifiers) from Winternitz one-time keys, each with 16 chains of 256 values and 128-bit nodes. The signer tries counters until the digits of the digest have a fixed sum. A signature in every slot takes a separate key for each slot. A *clocked signature* gives each run of 1,024 slots eight keys, spent in turn. Each key has a *clock*, a hash chain that the owner moves one step forward in every slot and that a thief cannot wind back. The variant with 13 chains of 1,024 values leaves some of the 16 vector lanes of SHA-256 spare, and the clock is hashed in one of them. The VRF inside a stock, or unmodified, LMS signature (RFC 8554) takes the one-time public key of a leaf as the slot's secret.\n")
print("The last rows serve [several messages in a slot](README.md#5-several-messages-in-a-slot), or have no slots. The *one-input VRF* is a unique Winternitz signature, so that one proof leaves the outputs on the slot's other messages secret. *Two opposite chains* are its form for a ten-bit input i, with the digits i and 1,023 − i, which opens one slot in each 1,024 and hides the rest. In the rows for LMS and the one-input VRF, the chains are those of the Winternitz key. The *secret walk* allows a fixed number of proofs on arbitrary inputs. A proof opens one secret in each of several Merkle tables, at an index hashed from the input and the secrets met so far. With the tables in the key, the public key lists their leaves and the proof needs no paths.\n")
print("| Design | Setting | Proof | Public key | Prover state | Key generation | Evaluate | Prove | Verify |\n" + "|---"*9 + "|")
for e in ROWS: print("| " + " | ".join(e[k] if isinstance(e[k], str) else f"{e[k]:,.10g}" for k in
    "name setting proof_bytes pk_bytes state_bytes keygen_ms eval_ms prove_ms verify_ms".split()) + " |")
print()
print("## Proof bytes for a stateless verifier\n")
print("A stateless verifier stores nothing from earlier proofs. The table shows [the trade-off](README.md#2-the-whole-trade-off) for chain trees whose public key holds one level of the tree, which is the root when it has one node. Each column heading gives the length of the chains and the time to verify at 2^20 slots with one node in the key. A chain is cut short where fewer slots lie under one node of the key.\n")
ls = (0, 5, 8, 10, 11, 12, 16)
print("| Slots | Nodes in the key | " + " | ".join(f"chain 2^{l} ({ms(2**l+2*(20-l)+2):g} ms)" for l in ls) + " |\n" + "|---"*9 + "|")
for n in (10, 20, 30):
    for p in (0, 5, 10): print(f"| 2^{n} | 2^{p} | " + " | ".join(str(size(n, min(l, n-p), p)) for l in ls) + " |")
print("\n## Other figures\n")
for cat, lam in ((3, 24), (5, 32)): print(f"- Proof bytes at NIST category {cat}, with {16*lam}-bit nodes, at 2^20 slots: {size(20, lam=lam):,} for the Merkle table, {size(20, 10, lam=lam)} for the chain tree with chains of 1,024, and {2*lam} for the chain or the lottery.")
def follow(p, l=0): return (32 if l else 16) + 32*sum((1-(1-p)**2**j)/(p*2**j) for j in range(l+1, 21))
print(f"- Mean bytes delivered at 2^20 slots to a *follower*, a verifier that has seen the earlier proofs: the Merkle table needs {follow(1):.0f} if every slot is opened and {follow(P):.0f} at 1 in 1,000, while the chain tree with chains of 1,024 needs {follow(1, 10):.0f} and {follow(P, 10):.0f} in the same two cases. A path occupies {32*20} B, and a follower stores at most one for each key when slots come in order.")
print(f"- A chain verifies in {ms(1000+2)} ms after a gap of 1,000 slots. After the longest search for a counter, of 2^17 trials, the one-input VRF with chains of 256 verifies in {ms(16+40+6, 4096+2**17)} ms.")
print(f"- Trying one key after another on a known message: on average {round((20+2)/P):,} hashes win one chosen slot of a Merkle table of 2^20 slots at 1 in 1,000, or {round(2/P):,} if the owner sacrifices half of its slots.")
print(f"- Lottery over 2^20 slots with a cap of 1/1,000: on average there are {N*P:,.0f} candidates, and a chain of {L:,} secrets is exhausted with chance 2^{log2(binom.sf(L, N, P)):.1f}. Eight clocked keys for each 1,024 slots forfeit 2^{log2(forfeit(1024, 8)):.1f} of the wins.")
lf = lambda t: lgamma(t+1)/log(2)
a, b = 297 - 8*31 - lf(32), 297 + 32*log2(10*2**(126-136)) - 2*lf(32)
print("\nThe next three items concern the self-salting chain and [the proof of Theorem 4](proofs.md#4-the-self-salting-chain-theorem-4), which bounds its *forks*, two values accepted for one slot, with q the number of hash queries. A *load* counts queried inputs at one step of the chain, either those that hash to a given value or those that offer a second value in place of a given one. The proof needs all loads to stay below 32. The chance that one reaches 32 is bounded for up to 2^128 classical or 2^63 quantum queries, and the figure for the mean number of values in a slot is an upper bound too. A *final fork* gives two values for the last slot that the owner can open, which the theorem allows. A fork that *continues* lets the owner open a later slot as well, and this is what the bounds limit. The search for one prepares several values that share a predecessor and each have a valid successor, its *targets*, and then looks for a second value in place of any of them. The second and third items count hashes.\n")
print(f"- Self-salting chain: a load of 32 has chance 2^{a:.1f}·q/2^136, or 2^{b:.1f} for quantum queries. The bounds are {8*(31 + 2**a)/256:.2f}·q/2^128 and {8*(310**.5 + 2**(b/2+68))**2/256:.1f}·q²/2^128. The mean number of provable values over all 2^20 slots is 1 + 2^{log2(30/N):.1f}. A final fork takes 2^{136/3:.0f} quantum queries.")
for n in (128, 136):
    c, t = min((log2(2**((n*(t-1) + lf(t))/t) + 2**n/t), t) for t in range(2, 60))
    print(f"- {n}-bit values: a final fork costs 2^{n/2 + log2(pi/2)/2:.1f}, and one that continues costs about 2^{c:.1f}, using {t} targets.")
print("\nThe remaining items return to the other designs.\n")
print(f"- A [deadline](README.md#the-audited-table) can replace the registrar, with the salt taken from the account and a beacon just before registration. Then 192-bit nodes give the Merkle table of 2^20 slots a proof of {16+24*20} B, and fail with chance 2^{160-193} after 2^80 classical hashes between the beacon and registration.")
print(f"- Winternitz counter for 16 chains of 256: one that fits takes {T:.0f} trials on average. The chance that none fits is 2^{2**17*log2(1-1/T):.0f} among the 2^17 counters of the one-input VRF, and 2^{2**13*log2(1-1/T):.1f} among the 2^13 counters of a clocked key. Two messages with equal digits cost 2^{log2(pi/2*T*2**128)/2:.1f} hashes when the randomiser in the digest is known in advance. The one-input row with eight chains of 65,536 takes about {round(trials(8, 65536), -3):,.0f} trials on average, and so needs a higher limit than 2^17.")
print(f"- Signatures without the VRF's proof: {OTS+320} B with a key for each slot, and {OTS+16*13} B clocked.")
print(f"- The secret walk of 560 B with 35 tables of 2^14 allows 1,024 proofs. After twice as many, 2^{-35*log2(1-(1-2**-14)**2048):.0f} trials of plain search break it, each of which evaluates another input on the exposed secrets.")
print("\nThe next item gives the number q of queries at which each of six quantum bounds of [proofs.md](proofs.md) stops giving a guarantee. In its order, the bounds are those on forging a clocked signature, on forking the self-salting chain, on distinguishing outputs from random when secrets have 128 bits, on the collisions that the bound on bias allows for, on forking a chain tree, and on distinguishing the outputs of chain trees that hold M secrets in all. Its last sentence takes the bound on distinguishing for queries made in d sequential layers. The item after it evaluates one bound at the counts that Lean charges.\n")
print(f"- Quantum bounds reach 1 at q = 2^{(128-log2(24))/2:.1f} for 24q²/2^128, 2^{(128-log2(10))/2:.1f} for 10q²/2^128, 2^{64-1} for 2q/2^64, 2^{(256-log2(30))/3:.1f} for 30q³/2^256, 2^{(256-3)/3:.1f} for 8q³/2^256, and 2^{(256-60)//2-1} for 2q√(M/2^256) at M = 2^60 secrets. At depth d = 2^40, 2√(qd/2^128) reaches 1 at q = 2^{128-2-40}.")
print(f"- Beside the signing keys of the 514 B lottery, [the quantum bound on forks](proofs.md#7-clocked-keys-theorem-7) is 30q³/2^256. It is 2^{log2(30)+3*log2(2**36*2**26+2**64*2**17)-256:.1f} if 2^36 owners count as 2^26 queries each and 2^64 requests as 2^17 each.")
print("\nThe last two items concern what a dishonest owner can gain.\n")
print(f"- For wanted outputs that occur with chance 1 in 1,000, [the bounds on bias](proofs.md#1-the-chain-tree-theorem-1) are q/1,000, or 10q²/1,000 for quantum queries, apart from collisions. Both are soon trivial: a verification counts as {1024+10+1:,} queries for chains of 1,024 at 2^20 slots, and 10q²/1,000 reaches 1 at q = {(1/(10*P))**.5:.0f}.")
print(f"- Accounts whose outputs are equal [are elected together](README.md#1-the-chain-tree): there is then a {1.5*.2:.0%} chance that 20% of the stake, split into 200 accounts, fills a quorum of 200 in a committee with a mean of 300 seats.")
