import BlockCiphers.LargeSBoxes.PseudorandomTable.XorLemma
import BlockCiphers.Standard.Translation.Foundations
import Mod2Mod3.Prediction.Basic
import Mod2Mod3.Scheme.Lookups

/-! # The XOR of independent copies is pseudorandom

By Yao's XOR lemma, the sum of a mildly unpredictable bit over many independent keys and inputs is very unpredictable, and a
string of such sums is pseudorandom. This is proved in the project on block ciphers, and here put in our terms. So the XOR of many
copies of a mildly unpredictable sum of products is a weak pseudorandom function, and it is still a short sum of products. -/

namespace Mod2Mod3
open Pke BlockCiphers.Standard

/-- Lemma 10.6, for uniform inputs. The sums of ν copies, together with their inputs, are pseudorandom at level Λ. -/
theorem xor_is_pseudorandom : ∃ c, 0 < c ∧ ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} {F : Ω → V p → F2}
    (I : Type) [Fintype I] {l Λ ν : ℕ}, 0 < l → 0 < Λ → Fintype.card I ≤ 2 ^ Λ → l * (c * Λ) ≤ ν → ν ≤ 2 ^ Λ →
    MildlyUnpredictable F uniformInputs (2 ^ (c * Λ)) (1 / l) →
    Pseudorandom (2 ^ Λ) (1 / 2 ^ Λ) fun ω : (Fin ν → I → V p) × (Fin ν → Ω) =>
      (ω.1, fun i : I => ∑ h, F (ω.2 h) (ω.1 h i)) := by
  obtain ⟨c, xorLemma⟩ := BlockCiphers.LargeSBoxes.xorLemmaStep
  refine ⟨3 * c + 5, by omega, ?_⟩
  intro Ω _ _ p F I _ l Λ ν l_pos Λ_pos few enough notTooMany hard
  refine xorLemma Ω (V p) I F (2 ^ Λ) l ν Λ Λ ((3 * c + 5) * Λ) Λ few few notTooMany l_pos
    ((Nat.mul_le_mul_left l (by nlinarith)).trans enough) (by nlinarith) fun A small => ?_
  have errs := hard (Fin (2 ^ Λ)) ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith)))
    (fun w => A ((fun i => (w.1 i).1, fun i => (w.1 i).2), w.2)) (hasCirc_iff.1 (small.comp_proj (by fun_prop)))
  rw [Pke.pr_unif_prod]
  simp only [ex_unif_eq, pr_unif_eq_pr]
  exact errs

variable {Ω X : Type}

/-- The XOR of ν copies of F, each with its own key and input. -/
def xorOfCopies (F : Ω → X → F2) (ν : ℕ) (k : Fin ν → Ω) (x : Fin ν → X) : F2 := ∑ h, F (k h) (x h)

theorem SumOfProducts.xorOfCopies [Bits X] {F : Ω → X → F2} {K b : ℕ} (h : SumOfProducts F K b) :
    SumOfProducts (xorOfCopies F (2 ^ b)) K (b + b) := by
  obtain ⟨Term, Pointer, _, _, table, pointer, terms, entries, cheap, form⟩ := h
  have longer : 2 ^ b ≤ 2 ^ (b + b) := Nat.pow_le_pow_right two_pos (Nat.le_add_right b b)
  refine ⟨Fin (2 ^ b) × Term, Pointer, inferInstance, ‹_›, fun k t => table (k t.1.1) (t.1.2, t.2),
    fun x i => pointer (x i.1) i.2, by simpa [pow_add] using terms, entries.trans longer,
    fun i a T => ((cheap i.2 a T).comp_proj (IsProj.apply (δ := fun _ => X) i.1)).mono longer, fun k x => ?_⟩
  simp only [Mod2Mod3.xorOfCopies, form, lookups, Fintype.sum_prod_type]

/-- If predictors err with probability 1/l, then the XOR of O(lΛ) copies is a weak pseudorandom function at level Λ. -/
theorem pseudorandomValues_xorOfCopies : ∃ c, ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} {F : Ω → V p → F2} {l Λ ν : ℕ},
    0 < l → 0 < Λ → l * (c * Λ) ≤ ν → ν ≤ 2 ^ Λ → MildlyUnpredictable F uniformInputs (2 ^ (c * Λ)) (1 / l) →
    PseudorandomValues (xorOfCopies F ν) Λ := by
  obtain ⟨c, -, xorLemma⟩ := xor_is_pseudorandom
  refine ⟨c, ?_⟩
  intro Ω _ _ p F l Λ ν l_pos Λ_pos many ν_le hard I _ few
  have transpose (A B C : Type) [Finite A] [Finite B] [Finite C] [Nonempty C] :=
    Pke.law_bijective ((Equiv.piComm fun (_ : A) (_ : B) => V p).prodCongr (Equiv.refl C)).bijective
  have free : IsProj fun w : (Fin ν → I → V p) × (I → F2) => (fun i h => w.1 h i, w.2) := by fun_prop
  have random := ((xorLemma I l_pos Λ_pos few many ν_le hard).map_proj free (transpose (Fin ν) I (I → F2))).comp_key
    (transpose I (Fin ν) (Fin ν → Ω))
  exact random

end Mod2Mod3
