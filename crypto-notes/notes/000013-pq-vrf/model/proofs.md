# Proof-size calculator

Our AES and Ascon VRFs send a general-purpose zero-knowledge proof. The Python module `voleith` gives the size of such a proof and the time it takes, so that these designs are priced in the same way. It models VOLE-in-the-head the way version 2 of the [FAEST](../../000006-faest/README.md#how-faest-signs) signature (2026/164) uses it, with proofs that grow linearly with the witness. Part of such a proof commits to *masks*, random field elements that hide the prover's constraint polynomial. [Version 3](../../000006-faest/README.md#security-proof) commits to them more cheaply, through their residues modulo polynomials over F_2 and small garbled gates. [Our page on VRFs built on such proofs](../designs/d-symmetric/README.md), in the folder d-symmetric, prices these [residue masks](../designs/d-symmetric/README.md#residue-masks). Sizes from the module count as *computed* and times as *estimated*, and [the page on soundness](../SOUNDNESS.md#words) explains these marks. We cite papers by ePrint number.

The module matches all 30 FAEST v2, FAEST-EM, SDitH v2 and MQOM v2 sizes [tested](#validation), to the byte. FAEST-EM is the Even–Mansour variant of FAEST, and SDitH and MQOM are two other in-the-head signatures ([note 000008](../../000008-threshold-mpc-in-the-head/README.md)).

In VOLE-in-the-head the prover grows trees of seeds, commits to their leaves, and opens every leaf except those that the last challenge hides. *Grinding* is a proof of work on that challenge. Threshold computation in the head (TCitH, 2023/1573) shares the witness by Shamir's scheme, and commits to the shares with such trees. Three options of the calls below need defining, and the next section gives their details. A *preset*, "small" or "fast", limits the prover's work by reference to FAEST's small or fast parameter set. `leaf="aes3"` picks FAEST's commitment to a leaf, made with AES and three times as long as a seed. `tree="correlated"` picks trees whose leaves sum to the first bits of the witness, which then need not be sent. Run the calls from the note's folder, the one that contains `model/`.

```python
import sys; sys.path.insert(0, "model")
import voleith as V

p = V.best(960, degree=3, preset="small")     # witness BITS; or "fast"; level=1, 3 or 5
p.bytes, p.prove_ms, p.verify_ms              # also p.parts, p.params, p.counts, p.work
V.optimise(960, 3, budget=20)                 # fewest bytes within 20 ms; V.curve(960, 3)
V.voleith(1280, 3, tau=11, grind=7, t_open=102, leaf="aes3")    # FAEST-128s, version 2
V.tcith(160, 2, tree="correlated")            # MQOM's trees
```

**The calculator has two presets, "small" and "fast".** Other points trade bytes against the prover's time, so sizes are comparable only at the same time and with the same options. A call with a numeric budget returns `None` if nothing fits.

## VOLE-in-the-head and threshold computation in the head (TCitH)

Take λ = 128, 192 or 256 for categories 1, 3 and 5, ℓ witness bits, constraints of degree d, τ repetitions and at most T opened seeds. With commitments of 2λ bits to the leaves, a VOLE-in-the-head proof over F_2 then has τ(ℓ + dλ + 16 + 2λ) + Tλ + λ + 160 bits (2026/1722, Section 5.1). The number of constraints costs nothing. At category 1 and degrees 2 and 3 this is:

- **small** (τ = 11): 2,394 B, plus 1.375 B per witness bit, plus 176 B per degree above 2;
- **fast** (τ = 16): at most 2,852 B, plus 2 B per witness bit, plus 256 B per degree above 2.

One more degree therefore pays only if it saves more than 128 witness bits. For soundness, each doubling of the degree beyond 3 costs about 32 B more at "small", and 128 B or more at "fast". TCitH drops the 144-bit *consistency check* between the repetitions, but has error d/N in each repetition of N leaves. At equal work and degree 2 it comes out slightly larger even for tiny witnesses (2,672 B against 2,614 B at 160 bits); `best` tries both. The table gives bytes, with the prover's time at the two presets. Its last four columns give the fewest bytes within a budget of prover time, as `optimise` finds them.

<!-- table vole -->

| Witness bits, degree | small | fast | within 0.5 ms | within 10 ms | within 100 ms | within 1,000 ms |
| --- | --- | --- | --- | --- | --- | --- |
| 128, 2 | 2,570 (2.1 ms) | 3,030 (0.28 ms) | 2,866 | 2,391 | 2,194 | 2,057 |
| 256, 2 | 2,746 (2.2 ms) | 3,302 (0.29 ms) | 3,106 | 2,550 | 2,306 | 2,157 |
| 512, 2 | 3,098 (2.3 ms) | 3,846 (0.32 ms) | 3,602 | 2,838 | 2,546 | 2,349 |
| 512, 4 | 3,482 (2.4 ms) | 4,422 (0.35 ms) | 4,146 | 3,158 | 2,802 | 2,560 |
| 1,024, 3 | 3,978 (2.5 ms) | 5,156 (0.39 ms) | 4,866 | 3,574 | 3,122 | 2,832 |
| 2,048, 3 | 5,386 (3 ms) | 7,204 (0.49 ms) | 7,172 | 4,742 | 4,034 | 3,616 |
| 4,096, 3 | 8,202 (3.8 ms) | 11,300 (0.7 ms) | 13,002 | 7,560 | 5,842 | 5,152 |
| 8,192, 2 | 13,658 (5.5 ms) | 19,236 (1.1 ms) | 37,686 | 12,568 | 9,410 | 8,144 |

<!-- end -->

- **Presets.** A preset caps the leaves and grinding hashes at those of FAEST v2's sets 128s (22,528 and 5,527) or 128f (3,072 and 387), and minimises bytes under that cap. At categories 3 and 5 the caps come from FAEST's sets for those categories, except that the grinding allowed is never less than at category 1. Run with `leaf="aes3"` on the statement that FAEST itself proves, a preset returns FAEST's parameters and work at categories 1 and 3. At category 5 the extra grinding lets it open fewer seeds. Since the work of expanding the leaves rises with the witness, `p.work` states the prover's total work as a multiple of FAEST-128s's. To hold total work strictly equal, call `optimise(budget="small")`.
- **Soundness.** A false statement passes the last challenge with probability at most 3/2^λ per classical hash query, which is what FAEST v2 accepts (2026/164, Theorem 38). At degree 7, FAEST v3 has 7/2^λ. `slack=0` asks for 1/2^λ, as SDitH and MQOM do. FAEST's theorem is for a statement fixed in advance. In a VRF the key owner chooses the statement. d-symmetric covers that case for proofs with residue masks, with the errors of the leaves and of the earlier challenges: [Theorem 1](../designs/d-symmetric/proofs.md#theorem-1-soundness-proved) and [Theorem 2](../designs/d-symmetric/proofs.md#theorem-2-soundness-proved) for hashed trees, [Theorem B](../designs/d-symmetric/proofs.md#10-the-aes-trees-are-sound-for-an-ideal-cipher) for the AES trees of its slim proof under an ideal cipher, and [its section 8](../designs/d-symmetric/proofs.md#8-quantum-queries) for quantum queries. Sizes with FAEST v2's masks serve as baselines, and these theorems do not cover them.
- **Leaf commitments.** The default commitment is FAEST-EM's 2λ-bit AES commitment, and its binding needs an ideal cipher or the non-standard Definition 27 of 2026/164. A design claiming uniqueness from nothing but the random oracle must pass `leaf="aes3"`, FAEST's 3λ-bit commitment, which binds statistically (176 B more at "small"), or `leaf="shake"`, a hash (the size of the default, with about four times the work for short witnesses at category 1). Shorter [commitments that do not bind](../designs/d-symmetric/README.md#leaf-commitments-that-do-not-bind) are left to d-symmetric, which prices them.
- **Correlated trees** are an option of `tcith`, disabled by default. They need the first λ witness bits to be secret and unguessable, and their proof (2026/615) establishes unforgeability, not pseudorandomness. [d-symmetric](../designs/d-symmetric/proofs.md#theorem-3-hiding-proved) simulates its own proofs up to a correct guess of those bits.
- **Other fields.** The option `field` gives the size of the witness's field, for rows of the validation. Masks are rounded up to whole elements, and we assume that elements pack perfectly. A power of two means GF(2^k).
- **Times** are fitted to Tables 4 and 5 of 2026/164, and so are for its Ryzen 7 PRO 4750U. They agree with [timings.md](timings.md), whose rule gives 3.0 ms for FAEST-128s against 3.3 ms here. They include constraints about as dense as those of AES. For denser ones, pass the verifier's number of GF(2^λ) products as `mults`; otherwise a high-degree design will look too fast.

## Validation

Published figures are *quoted* from the sources named, and "T5" stands for Table 5. `python3 voleith.py validate`, run in this folder, prints each comparison, and `proofs_tables.py` regenerates the tables here. `test_proofs.py` checks the tree counts against brute force and simulation, and computes the figures in the text. [runs.toml](runs.toml) contains the commands, and running `python3 run.py model` from the note's folder repeats them. The table gives bytes.

<!-- table check_vole -->

| Scheme (small / fast) | Model | Published | Error | Signing-time error | Source |
| --- | --- | --- | --- | --- | --- |
| FAEST-128 | 4,506 / 5,924 | 4,506 / 5,924 | 0 / 0 | -14% / -3% | 2026/164 T5 |
| FAEST-192 | 11,260 / 14,948 | 11,260 / 14,948 | 0 / 0 | -7% / -2% | 2026/164 T5 |
| FAEST-256 | 20,696 / 26,548 | 20,696 / 26,548 | 0 / 0 | -7% / +4% | 2026/164 T5 |
| FAEST-EM-128 | 3,906 / 5,060 | 3,906 / 5,060 | 0 / 0 | -16% / -18% | 2026/164 T5 |
| FAEST-EM-192 | 9,340 / 12,380 | 9,340 / 12,380 | 0 / 0 | -4% / -2% | 2026/164 T5 |
| FAEST-EM-256 | 17,984 / 23,476 | 17,984 / 23,476 | 0 / 0 | +4% / -3% | 2026/164 T5 |
| SDitH2-L1 | 3,705 / 4,484 | 3,705 / 4,484 | 0 / 0 |  | 2026/1722 T9 |
| SDitH2-L3 | 7,964 / 9,916 | 7,964 / 9,916 | 0 / 0 |  | 2026/1722 T9 |
| SDitH2-L5 | 14,121 / 17,540 | 14,121 / 17,540 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L1-gf2 | 2,820 / 3,144 | 2,820 / 3,144 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L1-gf16 | 2,916 / 3,280 | 2,916 / 3,280 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L3-gf2 | 6,280 / 7,414 | 6,280 / 7,414 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L3-gf16 | 6,496 / 7,738 | 6,496 / 7,738 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L5-gf2 | 11,564 / 13,124 | 11,564 / 13,124 | 0 / 0 |  | 2026/1722 T9 |
| MQOM2-L5-gf16 | 12,014 / 13,772 | 12,014 / 13,772 | 0 / 0 |  | 2026/1722 T9 |
| FAESTER-128s | 4,594 | 4,594 | 0 |  | 2026/164 T5 |
| Kyber512 key | 11,593 | 11,754 | -1.4% |  | 2025/1085 T4 |
| Dilithium2 key | 35,415 | 36,241 | -2.3% |  | 2025/1085 T4 |
| 2^12 gates, 64-bit field | 371,642 | 364,500 | +2.0% |  | 2025/1085 T3 |

<!-- end -->

Each of the first 30 sizes uses that scheme's own parameters and its own length of header, the fixed part of a proof that holds such items as the salt, the last challenge and the grinding counter. FAEST's and FAEST-EM's parameters are those of Table 3.2 of the specification (version 2.0), SDitH's those of 2026/1722, Table 12, and MQOM's those of Table 6 of its specification (version 2.1). With d + 3 masks of 55 B in place of τ(dλ + 16) bits, the count gives the [four sizes](../../000006-faest/faest-v3-security/tex/checks.tex) of FAEST v3 at 128 bits exactly, at [its parameters](../../000006-faest/lean/Faest/Spec/Instances.lean). MQOM is the five-round variant. The last four rows use the "small" preset unadjusted. FAESTER is the AES-based signature of 2024/490, and the Kyber512 and Dilithium2 rows prove knowledge of the secret behind a public key. The signing times were used in the fit and are no independent test. The model's cost of rejecting large openings, 2^5.4 tries at T = 102 and 2^7.2 at T = 99, equals that in 2025/1077, Table 1.
