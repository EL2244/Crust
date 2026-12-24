import EKEX.Masks.Resampling
import EKEX.Geometry.Growth

/-! # Bad candidates become rarer with every image that is found

A coordinate whose image is known can join those on which the random isometry acts. Each one that joins removes a fixed share of the
variance of the averaged gap. So only the first few dozen coordinates have bad candidates. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Masks
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T β y scale z : ℝ} {H : ℕ} {A B : Finset I}
  {f : Pointed p I → Pointed p I → ℝ} {o o' i i' : I} {g Δ : Code p I → ℝ}

/-- An isometry of some coordinates commutes with a permutation of the others. -/
theorem smul_restrict {γ : Isom p I} {σ : Equiv.Perm I} (within : Fixes (space p B).dual γ) (fix : ∀ i ∈ B, σ i = i) (Y : Code p I) :
    γ • Y.restrict σ = LinearCode.restrict (γ • Y) σ := by
  have other : Fixes (space p B) (Isom.ofPerm σ) := fixes_ofPerm fix
  rw [← Isom.ofPerm_smul_code, ← Isom.ofPerm_smul_code, ← mul_smul, ← mul_smul]
  refine congrArg (· • Y) (Isom.ext fun x => ?_)
  have a := within _ (other.sub_mem x)
  have b := other _ ((LinearCode.dual_dual _).le (within.sub_mem x))
  rw [smul_sub, sub_eq_iff_eq_add] at a b
  rw [mul_smul, mul_smul, a, b]
  abel

/-- If the gap is steady at one pair of coordinates, it is at every pair. -/
theorem steady_everywhere (d : O.Distinguisher T A f) (steady : Steady H A o o' (gap f o o') β y g scale z)
    (ho : o ∉ A) (ho' : o' ∉ A) (ne : o ≠ o') (hi : i ∉ A) (hi' : i' ∉ A) (ne' : i ≠ i') :
    ∃ g, Steady H A i i' (gap f i i') β y g scale z := by
  obtain ⟨σ, fix, rfl, rfl⟩ : ∃ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) ∧ σ o = i ∧ σ o' = i' :=
    ⟨Equiv.swap (Equiv.swap o i o') i' * Equiv.swap o i,
      fun a m => by rw [Equiv.Perm.mul_apply, swap_fixes ho hi a m, swap_fixes (apply_notMem (swap_fixes ho hi) ho') hi' a m], by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => ne ((Equiv.swap o i).injective (by rwa [Equiv.swap_apply_left]))) ne', by simp⟩
  refine ⟨fun Y => g (Y.restrict σ), fun _ => steady.bounded _, fun γ a Y => ?_, fun π fix' fo fo' Y => ?_, steady.scale_pos,
    fun Y => (steady.below _).trans_eq ?_, steady.deviation, by rw [ex_randomCode_restrict]; exact steady.mean,
    ((stable_randomCode ⊥ H).variance (fixes_bot (.ofPerm σ)) g).trans_le steady.variance⟩
  · simp only [← smul_restrict a fix, steady.invariant γ a]
  · rw [← steady.symmetric (σ⁻¹ * (π * σ)) (fun a m => by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, fix a m, fix' a m, inv_fixes fix a m])
      (by simp [fo]) (by simp [fo']) (Y.restrict σ), restrict_mul, restrict_mul, mul_inv_cancel_left]
  · simp only [averageOn_restrict fix, d.gap_restrict fix ho ho']

/-- Chebyshev's inequality, once the images of the coordinates in `B` are known too. -/
theorem pr_bad_le {d k c : ℕ} {r : ℝ} (steady : Steady H A o o' Δ β y g scale z) (decays : Decays p c H d k 150)
    (sizes : 2 * H ≤ Fintype.card I ∧ 130 ≤ Fintype.card I ∧ 8 ≤ A.card ∧ Fintype.card I ≤ c + 8)
    (rate : 1 - 0.99997 * (d : ℝ) / c ≤ r) (sub : B ⊆ Aᶜ \ {o, o'}) :
    ((randomCode p I H).pr fun Y => averageOn (A ∪ B) (fun Y => Δ Y ^ 2) Y < y ^ 2) ≤ β * r ^ B.card + 1 / 2 ^ 60 := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) steady.deviation
  have r0 : 0 ≤ 1 - 0.99997 * (d : ℝ) / c := by
    have : (d : ℝ) ≤ c := by exact_mod_cast decays.1.trans decays.2.1
    exact sub_nonneg.2 (div_le_one_of_le₀ (by linarith [d.cast_nonneg (α := ℝ)]) c.cast_nonneg)
  have variance := decays.variance_le (M := {o, o'}) sizes.1 sizes.2.1 steady.bounded Finset.card_le_two sizes.2.2.1
    ((Finset.card_le_card Finset.sdiff_subset).trans (by rw [Finset.card_compl]; omega)) (fun i hi j hj => by
      simp only [Finset.mem_sdiff, Finset.mem_compl] at hi hj
      exact steady.symmetric _ (swap_fixes hi.1 hj.1) (swap_fixes hi.2 hj.2 _ (by simp)) (swap_fixes hi.2 hj.2 _ (by simp))) sub
  rw [show averageOn A g = g from steady.invariant.average_eq] at variance
  have main := mul_le_mul (pow_le_pow_left₀ r0 rate B.card) steady.variance (Law.variance_nonneg _ _) (pow_nonneg (r0.trans rate) _)
  have floor := pow_le_pow_left₀ (by positivity) steady.deviation 2
  refine (Law.pr_le_ex _ (φ := fun Y => (averageOn (A ∪ B) g Y - (randomCode p I H).ex (averageOn (A ∪ B) g)) ^ 2 / z ^ 2)
    (fun _ => by positivity) fun Y bad => ?_).trans ?_
  · have below : scale * averageOn (A ∪ B) g Y ≤ averageOn (A ∪ B) (fun Y => Δ Y ^ 2) Y := by
      rw [averageOn, averageOn, ← average_average (LinearCode.dual_le_dual (space_mono Finset.subset_union_left)) fun Y => Δ Y ^ 2]
      exact (Law.ex_const_mul _ _ _).symm.trans_le (Law.ex_mono _ fun _ => steady.below _)
    have far := lt_of_mul_lt_mul_left (below.trans_lt (bad.trans_le steady.mean)) steady.scale_pos.le
    rw [(stable_randomCode _ _).ex_average, one_le_div (by positivity)]
    nlinarith only [far, z0]
  · rw [Law.ex_div_const, div_le_iff₀ (by positivity)]
    refine variance.trans (max_le ?_ (by linarith only [main, floor]))
    linarith only [main, floor, mul_nonneg (pow_nonneg r0 B.card) ((randomCode p I H).variance_nonneg g)]

/-- Let the numbers of bad candidates have means that fall geometrically. One use of Markov's inequality, on a tangent of the
logarithm, bounds the product that they cost. -/
theorem pr_costly_le {α : Type} (μ : Law α) {bad : ℕ → α → ℝ} {ξ : ℕ → ℝ} {ς : ℝ} (b : ℕ) (nonneg : ∀ i a, 0 ≤ bad i a)
    (pos : ∀ i, 0 < ξ i) (ς0 : 0 ≤ ς) (mean : ∀ i < b, μ.ex (bad i) ≤ ς * ξ i) :
    (μ.pr fun a => ∏ i ∈ Finset.range b, (1 + ξ i) < ∏ i ∈ Finset.range b, (1 + bad i a)) ≤ ς := by
  rcases b.eq_zero_or_pos with rfl | some
  · simpa using ς0
  have pos' (i) : 0 < 1 + ξ i := by linarith [pos i]
  have total : 0 < ∑ i ∈ Finset.range b, ξ i / (1 + ξ i) := Finset.sum_pos (fun i _ => div_pos (pos i) (pos' i)) ⟨0, Finset.mem_range.2 some⟩
  refine (μ.pr_mono fun a costly => ?_).trans ((μ.pr_gt_le (φ := fun a => ∑ i ∈ Finset.range b, bad i a / (1 + ξ i))
    (fun a => Finset.sum_nonneg fun i _ => div_nonneg (nonneg i a) (pos' i).le) total).trans ?_)
  · refine not_le.1 fun light => not_le.2 costly ?_
    calc _ ≤ ∏ i ∈ Finset.range b, (1 + ξ i) * Real.exp (bad i a / (1 + ξ i) - ξ i / (1 + ξ i)) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [nonneg i a]) fun i _ =>
            le_trans (le_of_eq (by have := (pos' i).ne'; field_simp; ring)) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (pos' i).le)
      _ ≤ _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib]
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (pos' i).le) (Real.exp_le_one_iff.2 (sub_nonpos.2 light))
  · rw [div_le_iff₀ total, Law.ex_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i m => by
      rw [Law.ex_div_const, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (mean i (Finset.mem_range.1 m)) (pos' i).le

end EKEX.Inverter
