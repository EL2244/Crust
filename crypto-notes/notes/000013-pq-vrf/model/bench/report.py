# Turns the passes in raw/ into ../timings.md and ../timings.json.
import json, glob, os, collections
os.chdir(os.path.dirname(os.path.abspath(__file__)))
raw=collections.defaultdict(lambda:collections.defaultdict(list))
for p in sorted(glob.glob("raw/*.jsonl")):
    for l in open(p): r=json.loads(l); raw[r["id"]][p[4:-6]].append(r["ns"])
T={}; D={}
for k,v in raw.items():
    b=min(v,key=lambda c:min(v[c])); T[k]=float("%.3g"%min(v[b]))
    D[k]=dict(basis="measured",build=b,passes=len(v[b]),slowest_pass_ns=float("%.3g"%max(v[b])))
spread=sorted(D[k]["slowest_pass_ns"]/T[k] for k in T); passes=min(d["passes"] for d in D.values())
def f(x):
    x=T[x] if isinstance(x,str) else float("%.3g"%x)
    for u,s in (("s",1e9),("ms",1e6),("µs",1e3),("ns",0)):
        if x>=s: return ("%.2g %s" if x<1 else "%.3g %s")%(x/(s or 1),u)
def g(x): return f(float("%.2g"%x))
def tab(head,rows):
    o=["| "+head.replace("|"," | ")+" |","|---"*len(head.split("|"))+"|"]
    for r in rows:
        for h,c in zip(head.split("|")[1:],r[1:]):
            if c in T: D[c]["what"]=r[0]+("" if h=="Time" else "; "+h)
        o.append("| "+" | ".join([r[0]]+[f(c) if c in T else c for c in r[1:]])+" |")
        assert not any("_" in c and c not in T for c in r[1:]),r
    return "\n".join(o)
def est(k,what,ns,basis="estimated"): T[k]=float("%.2g"%ns); D[k]=dict(basis=basis,what=what); return k
C=dict(haswell=.28,skylake=.35,icelake_or_later=.5); OVER=2
E=11441*C["skylake"]; X=T["x25519"]  # E: one exponentiation mod 2^255-19, ePrint 2017/264 Table 3
est("ecvrf_prove_openssl","",2*X+T["ed25519_sign"]+2*E); est("ecvrf_verify_openssl","",2*T["ed25519_verify"]+2*E)
est("ecvrf_prove","",2.5*X+2*E); est("ecvrf_verify","",2.4*X+4*E); est("ecvrf_keygen","",.5*X)
def pub(n,cyc,c): return [est(f"{n}_{o}","",x*C[c],"quoted cycles, converted") for o,x in zip(("keygen","sign","verify"),cyc)]
cal=[("SHA-256, per byte (2016/770, Table 2)",6.91,"sha256_long_byte"),("SHAKE128, per byte (same table)",5.56,"shake128_long_byte"),
     ("Four-lane AVX2 Keccak, per block (same table, ParallelHash128 × 168)",388,"shake_x4_avx2"),("X25519 (2017/264, Table 4)",107831,"x25519")]
K=T["shake128_x1"]
chk=[("ML-DSA-44 verification, scalar: 89 Keccak, 13 NTTs, 20 products",89*K+13*T["ntt256_32_scalar"]+20*T["pointwise256_32_scalar"],T["mldsa44_verify"],"measured"),
     ("The same in AVX2, with the key hashed: 80 Keccak in four lanes and 19 in one, AVX-512 NTTs and products",80*T["shake_x4_avx2"]+19*K+9*T["ntt256_32"]+4*T["intt256_32"]+20*T["pointwise256_32"],79e3*.5,"2023/1683, converted"),
     ("SPHINCS+-SHA2-128s signing: 2.22 million compressions, eight lanes at a time",(7*512*(35*16+11)+14*4096*3)*T["sha256_x8_avx2"],298746e3*.5,"2023/1683, converted")]
md=f"""# Unit costs on our test machine

These are the costs of basic operations on a single machine. We use them to estimate a design's running time from a count of its operations, and to compare it with published timings.

Times are for a single core and *measured*, except where marked otherwise. The machine is a virtual Intel Xeon that reports itself as Cascade Lake. Its clock is {1/T['cycle_scalar']:.1f} GHz in scalar code and {1/T['cycle_avx512']:.1f} GHz under AVX-512 multiplication, and it lacks SHA-NI, VAES, GFNI and IFMA. Scripts load the same figures, in nanoseconds, with ~T = json.load(open("model/timings.json"))["ns"]~, and the field ~detail~ explains what each key means. References are by ePrint number.

## How to estimate a running time

1. **Count the operations, sum their unit costs, and multiply the result by {OVER}.** The unit costs are those of tight loops in cache, and the factor allows for additions, packing, copying and cache misses. The three checks under [Evidence for the rules](#evidence-for-the-rules) found it between {min(r[2]/r[1] for r in chk):.1f} and {max(r[2]/r[1] for r in chk):.1f}. Times found this way carry the mark *estimated*.
2. **Convert published cycles at 0.35 ms per million for Skylake-family processors** (including Kaby, Coffee, Comet and Cascade Lake), 0.28 for Haswell, and **0.5 for Ice Lake or later, Zen 3 or later, and Apple M**. Multiply published milliseconds by the paper's clock to get cycles, and take the turbo clock as that clock unless the paper says turbo was off. Leave out the factor of {OVER} for these.
3. Reserve multi-lane and pipelined figures for cases with that many independent operations ready simultaneously. A Merkle path, one hash chain or one long transcript uses the single-lane figure.
4. Cost both sides of a comparison with the same primitives. Just the choice of hash and lane count changes a time by a factor of {K/T['sha256_x16']:.0f}. Count two estimates within a factor of 2 of each other as a tie.

## Yardsticks

{tab("Scheme|Key generation|Sign or prove|Verify",[
("Ed25519, OpenSSL 3.0","","ed25519_sign","ed25519_verify"),
("ECVRF on edwards25519, tuned (*estimated*; our yardstick for ECVRF)","ecvrf_keygen","ecvrf_prove","ecvrf_verify"),
("ECVRF from OpenSSL's routines (*estimated*)","","ecvrf_prove_openssl","ecvrf_verify_openssl"),
("ML-DSA-44, OpenSSL 4.0","mldsa44_keygen","mldsa44_sign","mldsa44_verify"),
("Dilithium2, AVX2 (*quoted*, 2023/1683 Table 2, converted; our yardstick for ML-DSA-44)",*pub("dilithium2_avx2",(81e3,219e3,79e3),"icelake_or_later")),
("SPHINCS+-SHA2-128s, AVX2 (*quoted*, 2023/1683 Table 2, converted)",*pub("sphincs128s_avx2",(39554e3,298746e3,517e3),"icelake_or_later"))])}

The Ed25519 and ECVRF rows are for edwards25519, and are not timings of [the P-521 combiner](../designs/d-hybrid/README.md).

A single X25519 multiplication X runs in {f('x25519')}. The tuned ECVRF row is 0.5 X for a key, 2.5 X + 2 E to prove and 2.4 X + 4 E to verify, where E = {g(E)} is a field exponentiation (converted from the inversion in 2017/264, Table 3). It counts a base-point multiplication as 0.5 X and a double multiplication as 1.2 X. The OpenSSL row is 2 X + one Ed25519 signature + 2 E to prove, and two Ed25519 verifications + 2 E to verify. The measured ML-DSA row was taken with the OpenSSL bundled inside Python's ~cryptography~ package. The Dilithium2 and SPHINCS+ rows are Ice Lake counts, so they are converted at the estimated rate of 0.5.

## Hashing one short block

Each figure is the cost of one call on 64 bytes, amortised over the lanes.

{tab("Function|One lane|AVX2 (4 Keccak lanes, else 8)|AVX-512 (8 Keccak lanes, else 16)",[
("SHAKE128 (one permutation, 168-byte rate)","shake128_x1","shake_x4_avx2","shake128_x8"),
("SHAKE256 (one permutation, 136-byte rate)","shake256_x1","shake_x4_avx2","shake256_x8"),
("SHA-256 compression","sha256_x1","sha256_x8_avx2","sha256_x16")])}

The lanes are held transposed; gathering 64 bytes in and scattering 32 out adds {f('lane_transpose')} per hash. Padded SHA-256 needs a second compression for inputs longer than 55 bytes. Four Keccak lanes under AVX-512VL cost {f('shake_x4_avx512vl')} apiece. OpenSSL hashes one long stream at {f('shake128_long_byte')} per byte in SHAKE128, {f('shake256_long_byte')} in SHAKE256 and {f('sha256_long_byte')} in SHA-256, and a single short hash through its ordinary interface costs {f('shake256_openssl_evp')} (SHAKE256) or {f('sha256_openssl_oneshot')} (SHA-256).

## AES and GGM trees

{tab("Operation|AES-128|AES-256",[("One block under a fixed key, eight in flight","aes128_block","aes256_block"),("One block in a dependent chain","aes128_block_latency","aes256_block_latency"),
("One key schedule in a dependent chain","aes128_keyschedule","aes256_keyschedule"),("Fresh key and one block, many keys","aes128_rekey_1block",""),("Fresh key and twice its length in output, many keys","aes128_rekey_2blocks","aes256_rekey_4blocks")])}

Like an Ice Lake, this machine completes {T['cycle_scalar']/T['aesenc_throughput']:.0f} AES rounds per cycle. A Skylake completes one (2023/1683, Section 6.1, whose limit of 0.625 cycles a byte amounts to ten cycles for the ten rounds of a block), so fixed-key AES costs half as much here as the Skylake rate implies.

The next table prices the seed trees of [VOLE-in-the-head](../../000006-faest/README.md#how-faest-signs). In a half-tree (2022/1431, and 2024/097 for these proofs), a single hash call produces both children of a node: one is the hash of the parent, and the other its XOR with the parent. In the last two rows AES in counter mode, keyed by a leaf's seed, also produces a long string, the leaf's *tape*. The tapes are then *folded*, that is, added by XOR into the VOLE vectors: the sum of all tapes and, for each bit of the leaf's index, the sum of the tapes whose index has that bit set.

{tab("Cost per leaf, 4,096 leaves of 128 bits, inner nodes included|Time",[("Correlated half-tree from fixed-key AES, seeds only","ggm_leaf_halftree"),("GGM tree with AES rekeyed at each node, seeds only","ggm_leaf_aes"),("GGM tree with eight-lane SHAKE, seeds only","ggm_leaf_shake_x8"),
("Rekeyed AES tree, two AES blocks as each leaf's commitment, all absorbed by eight-lane SHAKE128","ggm_committed_leaf_aes"),("Tree, leaf commitments and absorption all in eight-lane SHAKE128","ggm_committed_leaf_shake_x8"),
("VOLE-in-the-head leaf: the committed AES leaf, and a 2,048-bit tape expanded and folded","vole_leaf_2048bit"),("VOLE-in-the-head leaf with a 16,384-bit tape","vole_leaf_16384bit")])}

It follows that a VOLE-in-the-head leaf costs about {T['vole_leaf_2048bit']-(T['vole_leaf_16384bit']-T['vole_leaf_2048bit'])/7:.0f} ns, plus {(T['vole_leaf_16384bit']-T['vole_leaf_2048bit'])/112:.1f} ns per 128 bits of tape. Absorbing a leaf's 32-byte commitment in a single lane of SHAKE128 costs another {32/168*(K-T['shake128_x8']):.0f} ns. These rows do not tell us which leaf commitment binds a malicious key owner. That argument must come from the design.

## Binary fields

{tab("Multiplication|Independent|In a dependent chain|Inner product, per term",[("GF(2^128)","gf128_mul","gf128_mul_latency","gf128_mac")])}

## Lattice arithmetic

These figures serve the checks of the factor of 2 below.

{tab("One polynomial of degree 256|32-bit words (q < 2^30)",[(w,k%32) for w,k in (("NTT, AVX-512","ntt256_%d"),("Inverse NTT, AVX-512","intt256_%d"),("Pointwise multiply and add, AVX-512","pointwise256_%d"),("NTT, scalar","ntt256_%d_scalar"),("Pointwise product, scalar","pointwise256_%d_scalar"))])}

## Memory

Reading main memory costs {f('dram_read_byte')} per byte, and a dependent random access within 256 MB takes {f('dram_random_access')}.

## Evidence for the rules

The Skylake rate relates published Skylake cycle counts to timings, on this machine, of different implementations of the same algorithms.

{tab("Algorithm (ePrint source)|Cycles, quoted|Here|ms per million cycles",[(w,f"{c:,}",f(k),"%.2f"%(T[k]/c)) for w,c,k in cal])}

The other two rates are *estimated*. Skylake spends 0.75 to 0.85 of Haswell's cycles on the four algorithms above (0.78 for X25519, from the same Table 4), so we take the Haswell rate as 0.8 times the Skylake rate. MAYO-1 runs in 1.3 to 2.0 times as many cycles on Skylake as on Ice Lake (2023/1683, Table 1), and extending that one ratio to all later processors is a guess that is good to perhaps 40%. The upper end of that range belongs to the expansion of its keys by AES, where this machine performs like Ice Lake. The ratio is 1.2 to 1.3 with keys already expanded, and a rate of about 0.44 would follow from it. Published code that makes heavy use of SHA-NI, GFNI, IFMA or wide carry-less multiplication may run 2 to 4 times slower still on this machine, and for such code counting operations is the safer course.

{tab("Check of the factor of 2|Sum of units|Whole implementation|Ratio",[(w,g(a),f"{(f if s=='measured' else g)(b)} ({s})","%.1f"%(b/a)) for w,a,b,s in chk])}

Two of these three checks rest on the cycle conversion, at the Ice Lake rate. None of the checks covers a whole proof system, and provers that use a lot of memory may well exceed this factor.

## Method

The sources are kept in bench/. ~build.sh~ builds them, ~run.sh~ performs one pass, ~report.py~ produces this page and timings.json from the passes kept in bench/raw, and ~compare.py~ checks that a new pass stays within a factor of ten of the stored ones. A figure is the lowest median over at least {passes} passes, from whichever of gcc 13 and clang 18 gave the faster build, and thus describes a quiet machine. The slowest pass took {spread[len(spread)//2]:.2f} times as long as the figure on the median row, and {spread[-1]:.1f} times as long on the worst row, even on cores reserved for timing. Hence a prototype's timing is comparable only if it, too, is the lowest median of repeated runs. gcc's builds of the AVX-512 hashes were up to {max(min(raw[k]['sym-clang'])/min(raw[k]['sym-gcc']) for k in ('shake128_x8','shake256_x8','sha256_x16')):.1f} times faster than clang's.

Before timing, the code cross-checks AES, SHA-256 and SHAKE with OpenSSL, and the field and the NTTs with plain reference code. The AVX2 and four-lane hashes use the same source code at another width. No separate test covers the tree or inner-product loops. The commands are in [runs.toml](runs.toml), and running ~python3 run.py model~ in the note's folder repeats them.
"""
open("../timings.md","w").write(md.replace("~",chr(96)))
for k,w in dict(cycle_scalar="One clock cycle in scalar code",cycle_avx512="One clock cycle under AVX-512 multiplication",alu_add_throughput="One of four independent additions",aesenc_latency="One dependent AES round",aesenc_throughput="One independent AES round",
  sha256_long_byte="SHA-256, per byte of a long stream",shake128_long_byte="SHAKE128, per byte of a long stream",shake256_long_byte="SHAKE256, per byte of a long stream",sha256_openssl_oneshot="OpenSSL SHA256() on 32 bytes",shake256_openssl_evp="OpenSSL SHAKE256 on 64 bytes",
  shake_x4_avx512vl="One SHAKE block, four lanes with AVX-512VL",lane_transpose="Gather 64 bytes and scatter 32, per hash",dram_read_byte="Main memory, per byte read",dram_random_access="One dependent random access in 256 MB",
  x25519="X25519, OpenSSL 3.0").items(): D[k]["what"]=w
assert all(d.get("what") for d in D.values())
json.dump(dict(about="Single-core nanoseconds per operation. Estimate = overhead_factor * sum(count * ns[key]). See timings.md.",overhead_factor=OVER,ms_per_million_published_cycles=C,ns=T,detail=D),open("../timings.json","w"),indent=1,ensure_ascii=False)
