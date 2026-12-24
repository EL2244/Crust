import Tanner.Girth.Group
import Tanner.Girth.Hereditary

/-!
# Hypergraphs of large girth (Section 5)

A twisted step by `t` adds `t` to the evaluation point, so the code on `H (q, s, m)` is one of the codes of Section 3.
Its rate is hereditary by symmetry (`Girth/Hereditary.lean`). The girth is large because the steps satisfy no short
relation (`Girth/Group.lean`, `Girth/Words.lean`).
-/

namespace Tanner
open Finset Hypergraph LinearCode

namespace LargeGirth

variable {F : Type} [Field F] [Fintype F] {s m : ℕ} {θ : Fin s → F} {h : Fin s → ℕ} (hq : ∏ i, h i = Fintype.card F)
include hq

/-- The exponent of the evaluation point undoes the twist. -/
theorem pow_pow_twist (i : Fin s) (t : F) : (t ^ ∏ k with k ≤ i, h k) ^ twist h i = t := by
  have := prod_filter_mul_prod_filter_not univ (· ≤ i) h
  simp only [not_le] at this
  rw [← pow_mul, twist, this, hq, FiniteField.pow_card]

theorem point_mul_steps (i : Fin s) (g : group m θ) (t : F) :
    point m θ h i (g * steps m θ i t) = point m θ h i g + t ^ ∏ k with k ≤ i, h k := by
  refine (add_pow_of_dvd_card (F := F) (hq ▸ ⟨_, (prod_filter_mul_prod_filter_not univ (· ≤ i) h).symm⟩) (counters g i)
    ((Pi.single i t : Fin s → F) i)).trans ?_
  rw [Pi.single_eq_same]
  rfl

/-- The code of Definition 5.1 is the twisted code of Definition 3.1. -/
theorem code_eq (d : Fin s → ℕ) : code m θ h d = (ofAction (twisted h (steps m θ)) (group m θ)).code d := by
  refine Submodule.ext fun f => forall_congr' fun ⟨i, g⟩ => ?_
  show (fun t => f (g * steps m θ i t)) ∈ reedSolomon (id ∘ fun t => point m θ h i (g * steps m θ i t)) _ ↔
    (fun t => f (g * steps m θ i (t ^ twist h i))) ∈ reedSolomon id _
  rw [← restrict_reedSolomon, mem_restrict]
  simp only [point_mul_steps hq, funext_iff, Function.comp_apply]
  constructor
  · rintro ⟨L, hL, agree⟩
    simpa only [← agree, pow_right_comm _ (twist h i), pow_pow_twist hq] using
      comp_add_mem_reedSolomon hL (point m θ h i g)
  · exact fun hf => ⟨_, comp_add_mem_reedSolomon hf (-point m θ h i g), fun t => by
      rw [neg_add_cancel_left, pow_pow_twist hq]⟩

/-- A codeword that vanishes over a box with sides `d i + 1` is zero: the zeros spread along one part after another. -/
theorem eq_zero_of_box {d : Fin s → ℕ} {f : group m θ → F} (hf : f ∈ code m θ h d) {A : Fin s → Finset F}
    (size : ∀ i, #(A i) = d i + 1) (zero : ∀ g, (∀ i, counters g i ∈ A i) → f g = 0) : f = 0 := by
  have spread (I : Finset (Fin s)) : ∀ g, (∀ i ∉ I, counters g i ∈ A i) → f g = 0 := by
    induction I using Finset.induction_on with
    | empty => exact fun g hg => zero g fun i => hg i (notMem_empty i)
    | insert i I _ ih =>
      intro g hg
      have distinct : Function.Injective fun t => point m θ h i (g * steps m θ i t) := fun t t' same => by
        simp only [point_mul_steps hq, add_right_inj] at same
        rw [← pow_pow_twist hq i t, same, pow_pow_twist hq]
      have line := eq_zero_of_mem_reedSolomon distinct (hf (i, g))
        (T := (A i).map (Equiv.addLeft (-counters g i)).toEmbedding) (by rw [card_map, size]) fun _ ht => by
          obtain ⟨a, ha, rfl⟩ := mem_map.1 ht
          refine ih _ fun j hj => ?_
          by_cases same : j = i
          · simpa [same] using ha
          · simpa [same] using hg j (by simp [same, hj])
      exact (congrArg f ((isAdditive_ofAction (isSquareZero m θ).map_add).zero i g)).symm.trans (congrFun line 0)
  exact funext fun g => spread univ g (by simp)

end LargeGirth

open LargeGirth

/-- **Theorem 5.3 (a).** -/
theorem hereditary_rate : HereditaryRate := by
  intro F _ _ s m θ h hq o l ho hl
  refine hasHereditaryRate_of_invariant (fun f hf a => ?_)
    ((rate_bound F _ (group m θ) s _ h (isSquareZero m θ) hq l hl).trans ?_)
  · rw [code_eq hq, mem_code] at hf ⊢
    exact fun i g => by simpa only [ofAction_line, op_smul_eq_mul, mul_assoc] using hf i (a * g)
  · rw [code_eq hq]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.2 (Submodule.finrank_mono (code_mono fun i => by have := ho i; omega))) (Nat.cast_nonneg _)

/-- **Theorem 5.3 (b).** -/
theorem logarithmic_girth : LogarithmicGirth := by
  intro F _ _ s m θ hs hθ
  have additive := (isSquareZero m θ).map_add
  refine ⟨fun i g t t' same => ?_, (isFreeUpTo hθ).lt_egirth additive, (isFreeUpTo hθ).le_card additive hs, card_le⟩
  simpa [hypergraph] using congrArg (counters · i) same

/-- **Remark 5.4.** -/
theorem rate_upper_bound : RateUpperBound := by
  classical
  intro F _ _ s m θ h d hq hd
  choose A _ size using fun i => exists_subset_card_eq (s := (univ : Finset F)) (Nat.succ_le_of_lt (hd i))
  let overBox : Finset (group m θ) := {g | counters g ∈ Fintype.piFinset A}
  have trivial : (code m θ h d).vanishingOn overBox = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
    eq_zero_of_box hq hf.1 size fun g hg => hf.2 g (mem_filter.2 ⟨mem_univ g, Fintype.mem_piFinset.2 hg⟩)
  have dimension := (code m θ h d).dim_le_dim_vanishingOn_add overBox
  rw [trivial, dim.eq_1 ⊥, finrank_bot, zero_add] at dimension
  -- The same number of edges lie over every translate of the box.
  have translate (x : Fin s → F) : #{g : group m θ | Equiv.addLeft (counters g) x ∈ Fintype.piFinset A} = #overBox := by
    obtain ⟨a, rfl⟩ := counters_surjective (m := m) (θ := θ) x
    rw [card_filter, card_filter]
    exact Equiv.sum_comp (Equiv.mulRight a) fun g => if counters g ∈ Fintype.piFinset A then 1 else 0
  have count := sum_card_filter_mem (fun g : group m θ => Equiv.addLeft (counters g)) univ (Fintype.piFinset A)
  simp only [translate, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, Fintype.card_piFinset,
    size] at count
  rw [rate, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (pow_pos (Nat.cast_pos.2 Fintype.card_pos) s), mul_comm,
    mul_comm (∏ _, _)]
  exact_mod_cast (Nat.mul_le_mul_left _ dimension).trans_eq count

end Tanner
