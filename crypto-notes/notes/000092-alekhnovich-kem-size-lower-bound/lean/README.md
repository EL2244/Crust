# Why encryption from random codes is so large, in Lean

Every theorem of the paper is proved here, with its constants, and so is the remark that the constant 6.32 is attained if Prange's exponent is optimal. No result from the literature is assumed. The hardness of decoding and of LPN appear only where the paper's theorems have them. The main statement is

```lean
def SizeBound : Prop :=
  LowNoiseLPN → ∀ c : ℕ, ∀ᶠ lam : ℕ in atTop, ∀ (k ℓA ℓB t : ℕ) (K : AlekhnovichKEM (.square k ℓA ℓB t)), K.Achieves lam c →
    (K.failure ≤ 1 / 2 → 6.32 * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ K.pkLength + K.ctLength) ∧
    (K.failure ≤ 1 / 2 ^ lam → 12.44 * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ K.pkLength + K.ctLength)
```

Here `K.Achieves lam c` says that the vectors and the parties' circuits have size at most λ<sup>c</sup>, and that the KEM and its decoding problem have λ bits of security. It also has the limits of the paper's definition: `t`, `ℓA` and `ℓB` lie between 1 and `k`/2, and the key has at least λ bits. The sender's circuit `encaps` sees its table of shared bits and nothing else.

To trust the results, read [Definitions](AlekhnovichSize/Definitions.lean) and [Statements](AlekhnovichSize/Statements.lean), about 350 lines together. Matrices, subspaces, Hamming weight, limits and real functions are Mathlib's. The shared library supplies finite probability (`Law`) with entropy and bias, Boolean circuits (`HasCirc`) and the standard problems (`syndromeDecoding`, `lpn`). Every reduction is a circuit, and its gates are counted.

| Paper | Theorem | What it says |
|-|-|-|
| Theorem 3.1 | `size_bound` | No efficient decryption gets below 6.32 λ<sup>5/2</sup> bits, or 12.44 λ<sup>5/2</sup> if it almost never fails. |
| Theorem A.2 | `product_bound`, `sum_bound` | The same with the constant *c*(φ), for a rectangular matrix and unequal weights. With few vectors LPN is not needed. |
| (2.2), (A.2) | `matches_count`, `constants` | *c*(0) is the optimum of the count. *c*(0) = 6.32…, *c*(½) = 10.64… and *c*(1) = 12.44…. |
| Remark A.12 | `tightness` | If Prange's exponent is optimal, the KEM of Section 2 attains *c*(0). |
| Theorem 4.2 | `length_bound` | An efficient one-bit scheme has length *n* = Ω(λ²/lg λ), however the *O*(lg λ) words of its key are made. |
| Theorem 4.3 | `decoding_necessary`, `usual_key_suffices` | Such a scheme is infinitely-often secure only if decoding is infinitely-often hard, and then the usual one is. |
| Lemma B.4(ii), first claim | `key_hides_sparse_vector` | With noticeable probability, some sum of the words of a secure scheme's key hides a few errors. |
| Theorem B.3 | `any_key` | The quantitative form. For polynomial parameters, decoding *O*(√(*n* lg *n*)) errors is as hard as breaking the scheme, up to *O*(lg *n*) bits. |
| Theorem C.1 | `linear_tests` | Linear tests force the square for every code. |

The hypotheses can be met if decoding is hard enough: see `tightness` and [Tightness/Example](AlekhnovichSize/Tightness/Example.lean) for the size bound, at every φ with few vectors and at φ ≤ 1 with many, and [Keys/Example](AlekhnovichSize/Keys/Example.lean) for Theorem 4.2. The size bound needs an efficient recipient: `unlimited_time_beats_count` gets below it with an unbounded one. [LinearTests/Example](AlekhnovichSize/LinearTests/Example.lean) meets those of Theorem C.1 with no assumption. [Sanity](AlekhnovichSize/Sanity.lean) has further checks on the definitions, among them broken schemes that fail them.

## The proofs

Start from [Size](AlekhnovichSize/Size.lean) or [Keys](AlekhnovichSize/Keys.lean). In the size bound, security yields two facts with no circuits in them: the weights are large (`Size/Weights`), and the recipient is no better than a channel decoder (`Size/Recipient`). `Size/FewVectors` gets the constant from these, and `Size/ManyVectors` handles the other case by the reduction from LPN.

| Step | File | Step | File |
|-|-|-|-|
| (2.1) | `Size/Noise` | Lemma A.9 | `Size/FewVectors/Orders` |
| Lemma A.3 | `Size/Weights` | Lemma A.10 | `Size/FewVectors/Channel` |
| Lemma A.4 | `Size/Recipient/Independence`, `Size/FewVectors/Bias` | Lemma A.11 | `Size/ManyVectors/Decoder` |
| Lemma A.5 | `Size/Recipient/UniformNoise` | Lemma B.2 | `Keys/EverySparse` |
| Lemma A.7 | `Size/Recipient/Syndromes` | Lemma B.4 | `Keys/HiddenWord` |

The reduction from search to decision (Lemmas A.6 and B.1) is `syndrome_pseudorandom_of_search` in the shared library.

## Where Lean and the paper differ

- An asymptotic bound reads "for all large λ, every scheme satisfies …", which implies the bound for every family. The *o*(1) of Theorem 3.1 is absorbed in the rounding of the constants.
- A randomized circuit is any distribution on circuits, as in Appendix B. The two schemes that are constructed, `usualKEM` and `usualScheme`, are written out.
- The lemmas are proved in the form that the theorems need, sometimes with other constants. Linear algebra is charged *O*(*n*⁵) gates in place of *O*(*n*³), and Lemma B.2 loses *N*² in place of (*t* + 1)². Lemma A.3 omits the bound on *t*<sub>A</sub>*t*<sub>B</sub>. Lemma A.7 is the upper bound on Γ₁ alone, with error 1/8. The bound on finding *f* in Lemma B.4(i) has an extra term 2e<sup>−*n*/800</sup>. Lemma B.4(ii) is proved for one sum of the key's words, where the paper averages over all of them. Fact A.8 is not needed.
- Some steps take another route, and the opening comment of each file says so. For example, the code for Remark A.12 puts short concatenated codewords on the diagonals of the table, where the noise is exactly independent.
- The best overlap θ = 0.487…, the estimates at λ = 128, the comparisons with other schemes and the remark after Theorem C.1 on other prime fields are not formalized.

The project uses Lean 4.34.1 and Mathlib.

To check these proofs, run `python3 check.py alekhnovich-kem-size-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
