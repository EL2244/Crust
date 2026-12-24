import ShamirLeakage.Leakage.Arc
import ShamirLeakage.Leakage.Cosets
import ShamirLeakage.Leakage.LongTerms

/-!
# The estimate for product sets (Proposition 13.3)

We apply the expansion to the indicator functions of the sets, and bound each factor of each term by the arc bound. All
the theorems about leakage are deduced from this one estimate.
-/

namespace ShamirLeakage

open Finset Real Resilience

theorem Resilience.pr_affine_mem {p : ℕ} [Fact p.Prime] {v : ZMod p} (hv : v ≠ 0) (y : ZMod p) (A : Finset (ZMod p)) :
    (unif (ZMod p)).pr (fun x => y + v * x ∈ A) = #A / p := by
  have bijective : Function.Bijective fun x => y + v * x := (Equiv.addLeft y).bijective.comp (mulLeft_bijective₀ v hv)
  rw [pr_unif_comp (law_bijective bijective) (· ∈ A), pr_unif_mem, ZMod.card]

/-- The term of a relation, for indicator functions: each party that it involves costs the factor of an arc. -/
theorem Resilience.norm_term_indicator_le {p d k B : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {ε : ℝ} (hB : 0 < B)
    (large : d * ((18 * B) ^ 2) ^ 2 ^ d + 18 * B < p) (hε : (B : ℝ)⁻¹ ≤ ε) (R : Relation I d k)
    (A : ZMod p → ZMod p → Prop) [∀ z, DecidablePred (A z)] :
    ‖R.term fun z x => if A z x then 1 else 0‖ ≤ ∏ z ∈ I,
      let μ := (unif (ZMod p)).pr (A z)
      if z ∈ involved R then min μ (sin (π * μ) / π + ε) else μ := by
  have density (z : ZMod p) : (unif (ZMod p)).ex (fun x => ‖if A z x then (1 : ℂ) else 0‖) = (unif _).pr (A z) := by
    simp only [apply_ite norm, norm_one, norm_zero, ← Law.pr_eq]
  have trivially (z : ZMod p) : ‖corr (fun x => if A z x then 1 else 0) (R.poly z)‖ ≤ (unif _).pr (A z) := by
    rw [corr_eq_mean]
    exact (norm_cex_le _ _).trans_eq (by simp only [norm_mul, AddChar.norm_apply, mul_one, density])
  refine (R.norm_term_le _).trans (prod_le_prod₀ (fun z _ => ?_) fun z _ => ?_) <;> simp only [density]
  · split_ifs
    exacts [Law.pr_nonneg _ _, norm_nonneg _]
  by_cases mem : z ∈ involved R
  · obtain ⟨-, root, ne⟩ := mem_filter.1 mem
    rw [ite_eq_right root, ite_eq_left mem]
    have arc := norm_corr_indicator_le hB large (Nat.pos_of_ne_zero (mt (R.isPhase z).eq_zero ne)) (R.isPhase z).1 (A z)
    exact le_min (trivially z) (by linarith)
  · rw [ite_eq_right mem]
    split_ifs
    exacts [le_rfl, trivially z]

/-- **Proposition 13.3,** as it is used: the error of the arc bound is `2 ^ (-C / γ)`, and not `3 d / √p`. -/
theorem few_long_relations : FewLongRelations := by
  obtain ⟨a, large⟩ :=
    (exists_long_terms.and (ForLargeK.le fun d K => d * ((18 * 2 ^ K) ^ 2) ^ 2 ^ d + 18 * 2 ^ K + 72)).exists_const
  refine ⟨a, fun n k d C γ pos le steps hC hγ hγ' hk p _ hp z v y hz hv B _ choices A => ?_⟩
  have hd := one_le_steps (pos.trans le) steps
  obtain ⟨terms, large⟩ := large d k (C / γ) hd ((one_le_div hγ).2 (hγ'.trans hC)) hk
  -- Name each party by its point, and absorb the map `x ↦ y + v x` into its sets.
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨party, party_point⟩ : ∃ party : ZMod p → Fin n, ∀ i, party (z i) = i := ⟨_, Function.leftInverse_invFun hz⟩
  set φ := fun (i : Fin n) (b : B) (x : ZMod p) => if y i + v i * x ∈ A i b then (1 : ℂ) else 0
  obtain ⟨r, R, count, long, error⟩ := terms hd C γ hC hγ hγ' (Nat.le_ceil _) p (univ.image z)
    (.of_steps (by simp [card_image_of_injective _ hz]) (by omega) le steps hp) (fun w => univ.image (φ (party w)))
    (fun w => le_trans (Nat.cast_le.2 card_image_le) choices) fun w _ mem x => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 mem
      simp only [φ]
      split_ifs <;> simp
  refine ⟨r, fun j => {i | z i ∈ involved (R j)}, count, fun j => (long j).trans (Nat.cast_le.2 ?_), fun b => ?_⟩
  · refine (card_le_card fun w hw => ?_).trans (card_image_le (f := z))
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 hw).1
    exact mem_image_of_mem z (mem_filter.2 ⟨mem_univ i, hw⟩)
  -- For these indicator functions, the average is the probability and the main term is the product of the densities.
  set ψ := fun w => φ (party w) (b (party w))
  have probability : productMean (univ.image z) k ψ = (grsCoset k z v y).pr fun x => ∀ i, x i ∈ A i (b i) := by
    rw [productMean_eq_mean, grsCoset_eq, Law.pr_map, Law.pr_eq, ← cex_ofReal]
    refine mean_congr fun f _ => ?_
    simp [prod_image hz.injOn, ψ, φ, party_point, prod_boole, apply_ite Complex.ofReal]
  have main : ∏ w ∈ univ.image z, 𝔼 x ∼ unif (ZMod p), ψ w x = (∏ i, (#(A i (b i)) / p : ℝ) : ℝ) := by
    rw [prod_image hz.injOn, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← pr_affine_mem (hv i) (y i), Law.pr_eq, ← cex_ofReal]
    simp [ψ, φ, party_point, apply_ite Complex.ofReal]
  have error := error ψ fun w => mem_image_of_mem _ (mem_univ _)
  rw [probability, main, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at error
  -- In each of the other terms, every share costs a factor.
  refine error.trans (add_le_add le_rfl (sum_le_sum fun j _ => ?_))
  have fine : ((2 ^ ⌈C / γ⌉₊ : ℕ) : ℝ)⁻¹ ≤ 2 ^ (-(C / γ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil _))
  refine (norm_term_indicator_le (by positivity) (by omega) fine (R j)
    fun w x => y (party w) + v (party w) * x ∈ A (party w) (b (party w))).trans_eq ?_
  simp only [prod_image hz.injOn, party_point, pr_affine_mem (hv _), mem_filter, mem_univ, true_and]

end ShamirLeakage
