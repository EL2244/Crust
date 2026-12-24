import CipherToDecoding.Cipher.Chains
import CipherToDecoding.Cipher.Ensemble

/-!
# The cipher is a permutation

Each step of the cipher can be undone. The file also singles out the last matrix, and defines pseudorandomness.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Function Matrix

/-- On three bits `χ` is its own inverse, and hence so is the S-box layer. -/
theorem sboxes_involutive {n : ℕ} [NeZero n] (three : n % 3 = 0) : Involutive (sboxes : Block n → Block n) := by
  intro v
  funext i
  have word : (fun j : ZMod 3 => sboxes v (3 * (i.val / 3) + j.val : ℕ)) =
      chi fun j : ZMod 3 => v (3 * (i.val / 3) + j.val : ℕ) := by
    funext j
    have := ZMod.val_lt i
    have := ZMod.val_lt j
    rw [sboxes, ZMod.val_natCast_of_lt (by omega), show (3 * (i.val / 3) + j.val) / 3 = i.val / 3 by omega]
    congr 1
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  have twice (w : Block 3) (j : ZMod 3) : chi (chi w) j = w j := by
    have shifts : ∀ j : ZMod 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 := by decide
    simp only [chi, shifts j]
    generalize w j = a, w (j + 1) = b, w (j + 2) = c
    revert a b c
    decide
  rw [sboxes, word, twice, ZMod.val_natCast, Nat.div_add_mod, ZMod.natCast_zmod_val]

namespace Cipher
variable (E : Cipher) (ω : E.Instance)

theorem three_le : 3 ≤ E.n := by have := E.n_mod_six; omega

theorem sboxes_involutive : Involutive (sboxes : Block E.n → Block E.n) :=
  CipherToDecoding.sboxes_involutive (by have := E.n_mod_six; omega)

theorem chi_bijective : Bijective (chi : Block E.n → Block E.n) :=
  Finite.injective_iff_bijective.1 (chi_injective (by have := E.n_mod_six; omega))

/-- The entries of the matrices, as an attacker sees them. -/
abbrev entries (L : E.Matrices) : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2 := fun i => (L i).val

theorem state_zero (P : Block E.n) : E.state ω P 0 = P + E.roundKey 0 ω.1 := rfl

theorem state_succ (P : Block E.n) (i : Fin E.rounds) :
    E.state ω P (i + 1) = (ω.2 i).val *ᵥ sboxes (E.state ω P i) + E.roundKey i.succ ω.1 := dite_eq_left i.2

/-- The state after `i` rounds depends only on the first `i` matrices. -/
theorem state_congr (K P : Block E.n) {L L' : E.Matrices} {i : ℕ} (h : ∀ j : Fin E.rounds, j < i → L j = L' j) :
    E.state (K, L) P i = E.state (K, L') P i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [state, ih fun j hj => h j (by omega)]
    split_ifs with hi
    exacts [by rw [h ⟨i, hi⟩ (Nat.lt_succ_self i)], rfl]

theorem state_bijective (i : ℕ) : Bijective fun P => E.state ω P i := by
  refine Finite.injective_iff_bijective.1 ?_
  induction i with
  | zero => exact fun P Q h => add_right_cancel h
  | succ i ih =>
    intro P Q h
    simp only [state] at h
    split_ifs at h with hi
    · exact ih (E.sboxes_involutive.injective (mulVec_injective_of_isUnit (ω.2 ⟨i, hi⟩).isUnit (add_right_cancel h)))
    · exact ih h

theorem encrypt_bijective : Bijective (E.encrypt ω) :=
  Finite.injective_iff_bijective.1 fun _ _ h => (E.state_bijective ω _).1 (E.chi_bijective.1 (add_right_cancel h))

/-- The input `G` of the last matrix. -/
def beforeLast (P : Block E.n) : Block E.n := sboxes (E.state ω P E.last)

theorem beforeLast_bijective : Bijective (E.beforeLast ω) := E.sboxes_involutive.bijective.comp (E.state_bijective ω _)

/-- Encryption as a function of the last matrix. -/
theorem encrypt_update_last (K P : Block E.n) (L : E.Matrices) (A : GL (ZMod E.n) F2) :
    E.encrypt (K, update L E.last A) P =
      chi (A.val *ᵥ E.beforeLast (K, L) P + E.roundKey E.last.succ K) + E.finalKey K := by
  have step := E.state_succ (K, update L E.last A) P E.last
  rw [show E.last.val + 1 = E.rounds from Nat.sub_add_cancel E.rounds_pos] at step
  rw [encrypt, step, beforeLast, E.state_congr K P (L := update L E.last A) (L' := L) (i := E.last)
    fun j hj => update_of_ne (Fin.ne_of_lt hj) _ _]
  simp only [update_self]

/-- Decryption. -/
def decrypt : Block E.n → Block E.n := invFun (E.encrypt ω)

@[simp] theorem decrypt_encrypt (P : Block E.n) : E.decrypt ω (E.encrypt ω P) = P :=
  leftInverse_invFun (E.encrypt_bijective ω).1 P

@[simp] theorem encrypt_decrypt (C : Block E.n) : E.encrypt ω (E.decrypt ω C) = C :=
  rightInverse_invFun (E.encrypt_bijective ω).2 C

/-- The key schedule is shallow in both directions, and there are at most `c log n` rounds. -/
structure Bounded (c : ℕ) : Prop where
  rounds : E.rounds ≤ c * Nat.log 2 E.n
  roundKey : ∀ i, Shallow c (E.roundKey i) ∧ Shallow c (E.roundKey i).symm
  finalKey : Shallow c E.finalKey ∧ Shallow c E.finalKey.symm

/-- Definition 7.2(b), for instances drawn from `μ`: circuits of size `B` that are given the matrices tell `q` known
pairs from uniform pairs with advantage at most `1 / B`. -/
def PairsLookUniform (μ : Law E.Instance) (q B : ℕ) : Prop :=
  (μ.bind fun ω => (E.knownPairs ω q).map fun pairs => (E.entries ω.2, pairs)) ≈[B, 1 / B]
    μ.bind fun ω => (unif (E.Pairs q)).map fun pairs => (E.entries ω.2, pairs)

end Cipher

/-- The cipher is `(2 ^ n ^ α, 2 ^ n ^ α)`-pseudorandom on a distribution of instances that is dense in those of some
ensemble (Section 9.3). -/
def Family.PseudorandomOnDense {y : ℝ} (E : Family y) (α : ℝ) : Prop :=
  ∃ C : ℕ, ∀ᶠ i in Filter.atTop, ∃ (𝓛 : (E.member i).Ensemble) (μ : Law (E.member i).Instance),
    (∀ ω, μ.mass ω ≤ C * 𝓛.instances.mass ω) ∧
      (E.member i).PairsLookUniform μ (subexp α (E.member i).n) (subexp α (E.member i).n)

end CipherToDecoding
