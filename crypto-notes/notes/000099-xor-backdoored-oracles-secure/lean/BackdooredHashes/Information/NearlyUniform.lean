import BackdooredHashes.Information.Extrinsic
import Shared.Probability.Coupling

/-!
# A few unpredictable bits are nearly uniform

This is Lemma 5.3, without the side information `x̂_{U ∖ S}`, and its use in Lemma 8.2: on a few unpredictable
positions, the XOR of two independent tables takes every value almost as often as a uniform string does.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {η : ℝ}

/-- With probability `(1 - η) ^ |A|`, nothing in `A` is erased. -/
theorem pow_mul_le_ex_survivors (h0 : 0 ≤ η) (h1 : η ≤ 1) (A : Finset I) {φ : Finset I → ℝ} (nonneg : ∀ B, 0 ≤ φ B) :
    (1 - η) ^ A.card * φ A ≤ (survivors η A).ex φ := by
  induction A using Finset.induction_on generalizing φ with
  | empty => simp [survivors]
  | insert i A hi ih =>
    rw [ex_survivors h0 h1 (mem_insert_self i A), erase_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact le_add_of_nonneg_of_le (mul_nonneg h0 (Law.ex_nonneg _ _ nonneg))
      (mul_le_mul_of_nonneg_left (ih fun B => nonneg (insert i B)) (sub_nonneg.2 h1))

/-- **Lemma 5.3.** A small set is unlikely to contain an erasure, so any dependence among its bits shows in their
extrinsic information. -/
theorem deficiency_le_sum_extrinsic (X : Source I) (h0 : 0 ≤ η) (h1 : η ≤ 1) {S U : Finset I} (h : S ⊆ U) :
    (1 - η) ^ S.card * deficiency X S ≤ ∑ j ∈ S, extrinsic η X U j := by
  induction S using Finset.induction_on with
  | empty => simpa [deficiency] using Law.entropy_nonneg _
  | insert j S hj ih =>
    have last : (1 - η) ^ S.card * leak X S j ≤ extrinsic η X U j := by
      refine le_trans ?_ (extrinsic_mono X η h j)
      rw [extrinsic_eq, erase_insert hj]
      exact pow_mul_le_ex_survivors h0 h1 S fun A => leak_nonneg X A j
    calc (1 - η) ^ (insert j S).card * deficiency X (insert j S)
        ≤ (1 - η) ^ S.card * deficiency X (insert j S) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (sub_nonneg.2 h1) (by linarith) (card_le_card (subset_insert j S)))
            (deficiency_nonneg X _)
      _ ≤ _ := by
          rw [deficiency_insert X hj, sum_insert hj]
          linarith [ih ((subset_insert j S).trans h)]

/-- Independent samples from two nearly uniform laws are equal almost as often as two uniform samples are. -/
theorem le_card_mul_ex_mass {Ω : Type} [Fintype Ω] [Nonempty Ω] (μ ν : Law Ω) :
    1 - statDist μ (unif Ω) - statDist ν (unif Ω) ≤ Fintype.card Ω * μ.ex ν.mass := by
  have pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have overlap (ρ : Law Ω) := sum_min_mass (μ := ρ) (ν := unif Ω) (subset_univ _) (subset_univ _)
  have pointwise (a : Ω) : min (μ.mass a) ((unif Ω).mass a) + min (ν.mass a) ((unif Ω).mass a) - (unif Ω).mass a ≤
      Fintype.card Ω * (μ.mass a * ν.mass a) := by
    have one : Fintype.card Ω * (unif Ω).mass a = 1 := by rw [mass_unif, mul_one_div_cancel pos.ne']
    have smaller := mul_le_mul (min_le_left (μ.mass a) ((unif Ω).mass a)) (min_le_left (ν.mass a) ((unif Ω).mass a))
      (le_min (ν.mass_nonneg a) (Law.mass_nonneg _ a)) (μ.mass_nonneg a)
    have gaps := mul_nonneg (sub_nonneg.2 (min_le_right (μ.mass a) ((unif Ω).mass a)))
      (sub_nonneg.2 (min_le_right (ν.mass a) ((unif Ω).mass a)))
    rw [← one_mul (_ - _), ← one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) pos.le
  have total := sum_le_sum fun a (_ : a ∈ univ) => pointwise a
  rw [sum_sub_distrib, sum_add_distrib, overlap, overlap, Law.sum_mass, ← mul_sum, ← Law.ex_eq_sum_mass] at total
  linarith

omit [Fintype I] in
/-- **The real experiment in Lemma 8.2.** If both tables have almost full entropy on `S`, then their XOR takes any given
value there with probability almost `2 ^ (-|S|)`, or more. -/
theorem le_pr_xor_eq (X Y : Source I) (S : Finset I) (z : I → Bit) :
    1 - √(deficiency X S / 2) - √(deficiency Y S / 2) ≤
      2 ^ S.card * X.ex fun x => Y.pr fun y => ∀ i ∈ S, x i + y i = z i := by
  have card : (Fintype.card (S → Bit) : ℝ) = 2 ^ S.card := by simp
  have pinsker (X : Source I) : statDist (X.map S.restrict) (unif _) ≤ √(deficiency X S / 2) := by
    simpa [deficiency, Real.logb_pow] using statDist_unif_le_sqrt_deficiency (X.map S.restrict)
  have shift := statDist_map_le (X.map S.restrict) (unif _) (· + S.restrict z)
  rw [unif_map, law_add_right] at shift
  have collide := le_card_mul_ex_mass ((X.map S.restrict).map (· + S.restrict z)) (Y.map S.restrict)
  have solve (u w b : Bit) : w = u + b ↔ u + w = b := by grind
  simp only [card, Law.ex_map, Law.mass_map, funext_iff, Subtype.forall, Pi.add_apply, Finset.restrict, solve]
    at collide
  linarith [pinsker X, pinsker Y]

end BackdooredHashes
