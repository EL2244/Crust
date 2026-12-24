import Mathlib
import Shared.Complexity.Definitions.Circuit
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Probability.Measure.Definitions

/-!
# The cipher, the assumption and the conclusion

This file follows Section 7 of the paper. Probability distributions (`Law`), Boolean circuits (`HasCirc`), LPN, syndrome
decoding and public-key encryption are those of the shared library.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Matrix

/-! ## The cipher at one block length -/

/-- Blocks and keys: `n` bits, whose positions are read modulo `n`. -/
abbrev Block (n : ℕ) : Type := ZMod n → F2

/-- Daemen's map `χ`, the nonlinear part of Keccak, on one row of `n` bits. -/
def chi {n : ℕ} (u : Block n) : Block n := fun i => u i + (u (i + 1) + 1) * u (i + 2)

/-- The S-box layer applies `χ` to each word of three consecutive bits. -/
def sboxes {n : ℕ} (v : Block n) : Block n := fun i =>
  chi (fun j : ZMod 3 => v (3 * (i.val / 3) + j.val : ℕ)) (i.val : ℕ)

/-- The parameters of the cipher: the block length, which is an odd multiple of 3, the number of rounds, and the key
schedule. Each round key, and the final key, is the image of the key under a fixed bijection. -/
structure Cipher where
  n : ℕ
  n_mod_six : n % 6 = 3
  rounds : ℕ
  rounds_pos : 0 < rounds
  roundKey : Fin (rounds + 1) → Block n ≃ Block n
  finalKey : Block n ≃ Block n

namespace Cipher
variable (E : Cipher)

instance : NeZero E.n := ⟨by have := E.n_mod_six; omega⟩

/-- The public matrices, one invertible matrix for each round. -/
abbrev Matrices : Type := Fin E.rounds → GL (ZMod E.n) F2

/-- An instance of the cipher consists of a key and the matrices. -/
abbrev Instance : Type := Block E.n × E.Matrices

/-- The state after `i` rounds, on the plaintext `P`. Beyond the last round it stays the same. -/
def state (ω : E.Instance) (P : Block E.n) : ℕ → Block E.n
  | 0 => P + E.roundKey 0 ω.1
  | i + 1 =>
    if h : i < E.rounds then (ω.2 ⟨i, h⟩).val *ᵥ sboxes (state ω P i) + E.roundKey ⟨i + 1, by omega⟩ ω.1
    else state ω P i

/-- Encryption runs all the rounds and then the last step, which applies `χ` to the whole block and adds the final
key. -/
def encrypt (ω : E.Instance) (P : Block E.n) : Block E.n := chi (E.state ω P E.rounds) + E.finalKey ω.1

/-- A list of `q` plaintexts, each with a ciphertext. -/
abbrev Pairs (q : ℕ) : Type := Fin q → Block E.n × Block E.n

/-- `q` known pairs: independent uniform plaintexts with their ciphertexts. -/
def knownPairs (ω : E.Instance) (q : ℕ) : Law (E.Pairs q) := examples q (E.encrypt ω)

/-- An attacker is given the entries of the matrices and `q` pairs. -/
abbrev View (q : ℕ) : Type := (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × E.Pairs q

/-- The attacker's view together with the key that it has to find. The key is uniform, and the matrices are drawn from
`matrices`. -/
def keyRecovery (matrices : Law E.Matrices) (q : ℕ) : Law (E.View q × Block E.n) :=
  ((unif (Block E.n)).prod matrices).bind fun ω =>
    (E.knownPairs ω q).map fun pairs => ((fun i => (ω.2 i).val, pairs), ω.1)

end Cipher

/-! ## The cipher at all block lengths -/

/-- `f` has a circuit of size `n ^ c` and depth `c log² n`, with gates of fan-in two. -/
def Shallow {n : ℕ} (c : ℕ) (f : Block n → Block n) : Prop :=
  MapInSizeDepth .binary (fun x i => decide (f (fun j => if x j then 1 else 0) i = 1)) (n ^ c) (c * Nat.log 2 n ^ 2)

/-- The cipher with `y log n + O(1)` rounds (Definition 7.1). The block lengths meet `[x, 2x]` for all large `x`, and
the key schedule is shallow in both directions. -/
structure Family (y : ℝ) where
  member : ℕ → Cipher
  increasing : StrictMono fun i => (member i).n
  no_gaps : ∀ᶠ x in atTop, ∃ i, x ≤ (member i).n ∧ (member i).n ≤ 2 * x
  rounds : ∃ c : ℝ, ∀ i, |(member i).rounds - y * Real.logb 2 (member i).n| ≤ c
  schedule : ∃ c, ∀ i, ∀ f ∈ insert (member i).finalKey (Set.range (member i).roundKey), Shallow c f ∧ Shallow c f.symm

/-- The cipher of the introduction, at the block length `n = 6 i + 3`. It has `⌊log n⌋` rounds, and all its round keys
are the key itself. -/
def simpleCipher (i : ℕ) : Cipher where
  n := 6 * i + 3
  n_mod_six := by omega
  rounds := Nat.log 2 (6 * i + 3)
  rounds_pos := Nat.log_pos (by omega) (by omega)
  roundKey _ := .refl _
  finalKey := .refl _

/-! ## The assumption -/

/-- The cost `2 ^ n ^ γ`, rounded down. -/
def subexp (γ : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (n : ℝ) ^ γ⌋₊

/-- **Key recovery is `(q, B)`-hard** (Definition 7.2): for some `δ > 0` and all large block lengths `n`, no circuit of
size `B n` that is given the matrices and `q n` known pairs finds the key with probability above `1 - δ`. Unless stated
otherwise, the matrices are uniform and independent. -/
def KeyRecoveryHard (E : ℕ → Cipher) (q B : ℕ → ℕ) (matrices : ∀ i, Law (E i).Matrices := fun _ => unif _) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, Unpredictable ((E i).keyRecovery (matrices i) (q (E i).n)) (B (E i).n) (1 - δ)

/-! ## The conclusion -/

/-- **Low-noise decoding is hard** (Definition 7.3): circuits of polynomial size have negligible success, in the search
and in the decision form, on LPN with `N` unknowns and the noise rate `N ^ (-φ)`, and on decoding `N ^ θ` errors in a
random code of length `N` with `c N` parity checks. -/
structure LowNoiseDecodingHard : Prop where
  searchLPN : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, SearchLPN Polynomially fun N => (N : ℝ) ^ (-φ)
  decisionLPN : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, DecisionLPN Polynomially fun N => (N : ℝ) ^ (-φ)
  searchDecoding : ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
    Polynomially fun N => Unpredictable (syndromeDecoding ⌊c * N⌋₊ (fixedWeight N ⌊(N : ℝ) ^ θ⌋₊))
  decisionDecoding : ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
    Polynomially fun N => Pseudorandom ((syndromeDecoding ⌊c * N⌋₊ (fixedWeight N ⌊(N : ℝ) ^ θ⌋₊)).map Prod.fst)

/-- Alekhnovich's scheme for one bit (Cryptosystem 1), with codes of length `2 n` and `w` errors. The public key is
a random code together with a noisy codeword, and the secret key is the noise. An encryption of 0 is a noisy word of the
code that is dual to the public key, and an encryption of 1 is a uniform word. -/
def alekhnovichScheme (n w : ℕ) :
    Encryption (Matrix (Fin (2 * n)) (Fin n) F2 × Str (2 * n)) (Str (2 * n)) F2 (Str (2 * n)) where
  gen := (unif (Matrix (Fin (2 * n)) (Fin n) F2)).bind fun A => (unif (Str n)).bind fun x =>
    (fixedWeight (2 * n) w).map fun e => ((A, A *ᵥ x + e), e)
  enc := fun (A, b) m =>
    if m = 0 then ((unif _).cond fun y => y ᵥ* A = 0 ∧ y ⬝ᵥ b = 0).bind fun y => (fixedWeight (2 * n) w).map (y + ·)
    else unif _
  dec e c := some (e ⬝ᵥ c)

/-! ## Notions for the further results

The main theorem needs nothing below this line. -/

/-- The last round. -/
def Cipher.last (E : Cipher) : Fin E.rounds := ⟨E.rounds - 1, by have := E.rounds_pos; omega⟩

/-- Draw the matrices from `others`, and replace the last of them by an independent uniform invertible matrix. -/
def Cipher.withRandomLast (E : Cipher) (others : Law E.Matrices) : Law E.Matrices :=
  others.bind fun L => law fun A => Function.update L E.last A

open MeasureTheory in
/-- Draw the matrices once for every block length, uniformly and independently. At one length, every set of matrices is
measurable. -/
def Family.drawMatrices {y : ℝ} (E : Family y) : Measure (∀ i, (E.member i).Matrices) :=
  .infinitePi fun _ => ProbabilityTheory.uniformOn Set.univ
deriving IsProbabilityMeasure

/-- The monomials of degrees 1 to `d` in the bits of a block. -/
abbrev Monomial (n d : ℕ) : Type := {S : Finset (ZMod n) // 1 ≤ S.card ∧ S.card ≤ d}

/-- The values of these monomials on the block `P`. -/
def mon {n : ℕ} (d : ℕ) (P : Block n) : Monomial n d → F2 := fun S => ∏ i ∈ S.val, P i

/-- A linear model for `q` texts (Definition 17.1). It gives each text `N` features, keeps at least `8 N` of the texts,
and tolerates errors on a fraction `η` of these. -/
structure LinearModel (q : ℕ) where
  N : ℕ
  features : Matrix (Fin q) (Fin N) F2
  kept : Finset (Fin q)
  enough : 8 * N ≤ kept.card
  η : ℝ
  η_mem : η ∈ Set.Icc (0 : ℝ) (1 / 2)

/-- Up to the tolerated errors, the bits `f` are a linear function of the features on the texts that are kept. -/
def LinearModel.Fits {q : ℕ} (M : LinearModel q) (f : Fin q → F2) : Prop :=
  ∃ c, (M.kept.filter fun i => f i ≠ (M.features *ᵥ c) i).card ≤ M.η * M.kept.card

/-- An inner bit is a non-zero linear form of the state in some round, either after the S-boxes or at the end of the
round. -/
structure Cipher.InnerBit (E : Cipher) where
  round : Fin E.rounds
  atEnd : Bool
  form : Block E.n
  form_ne_zero : form ≠ 0

/-- The value of an inner bit on the plaintext `P`. -/
def Cipher.InnerBit.value {E : Cipher} (b : E.InnerBit) (ω : E.Instance) (P : Block E.n) : F2 :=
  b.form ⬝ᵥ if b.atEnd then E.state ω P (b.round + 1) else sboxes (E.state ω P b.round)

end CipherToDecoding
