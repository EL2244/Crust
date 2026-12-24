import Majority.ParityLeaves.SpectralNorm

/-!
# The inner product needs quadratically many parity leaves

The first step of Remark 14.2. The inner product of u and v has exponentially small correlation with every product of a
function of u and a function of v, and so with every parity. Hence its approximations have exponential spectral norm.
-/

namespace Majority.Limits
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The correlation of `φ` with the inner product of the coordinates in `K`. -/
noncomputable def correlation (K : Finset κ) (φ : (κ → Bool) → (κ → Bool) → ℝ) : ℝ :=
  (unif (κ → Bool)).ex fun u => (unif (κ → Bool)).ex fun v => φ u v * bitSign (parity K fun k => u k && v k)

/-- Lindsey's lemma, for a product of signs in place of a rectangle. -/
theorem abs_correlation_mul_le (K : Finset κ) {α β : (κ → Bool) → ℝ} (hα : ∀ u, α u ^ 2 = 1) (hβ : ∀ v, β v ^ 2 = 1) :
    |correlation K fun u v => α u * β v| ≤ √((1 / 2) ^ #K) := by
  have inner (u : κ → Bool) : ((unif (κ → Bool)).ex fun v => α u * β v * bitSign (parity K fun k => u k && v k)) =
      α u * Cube.coeff β {k ∈ K | u k} := by
    simp only [Cube.coeff, ParityLeaves.chi_eq_parity, ← Law.ex_const_mul, mul_assoc, parity_eq_decide, filter_filter,
      Bool.and_eq_true]
  have rare (S : Finset κ) : ((unif (κ → Bool)).pr fun u => {k ∈ K | u k} = S) ≤ (1 / 2) ^ #K := by
    refine (Law.pr_mono _ (E' := fun u => ∀ k ∈ K, u k = decide (k ∈ S)) fun u e k hk => by simp [← e, hk]).trans ?_
    rw [unif_fun, Law.iid, Law.pr_pi_forall_mem _ K fun k b => b = decide (k ∈ S)]
    simp only [pr_unif_eq, Fintype.card_bool, prod_const, Nat.cast_ofNat, le_refl]
  refine Real.abs_le_sqrt ?_
  calc _ ≤ (unif (κ → Bool)).ex fun u => Cube.coeff β {k ∈ K | u k} ^ 2 :=
        (Law.ex_sq_le _ _).trans_eq (by simp only [inner, mul_pow, hα, one_mul])
    _ ≤ ∑ S, (1 / 2) ^ #K * Cube.coeff β S ^ 2 :=
        (((unif (κ → Bool)).map fun u => {k ∈ K | u k}).ex_eq_sum (Cube.coeff β · ^ 2)).trans_le
          (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (rare S) (sq_nonneg _))
    _ = _ := by simp only [← mul_sum, Cube.parseval, hβ, Law.ex_const, mul_one]

/-- If `g` turns into the inner product of `K` pairs when some variables are set from u and the others from v, then it
needs Ω(|K|²) parity leaves. -/
theorem card_le_sqrt_Lxor {g : BoolFn ι} {K : Finset κ} (R : Finset ι) (σ : (κ → Bool) → ι → Bool) (b : Bool)
    (embeds : ∀ u v, g (fun i => if i ∈ R then σ v i else σ u i) = (parity K (fun k => u k && v k) ^^ b)) :
    #K ≤ 110 * √(Lxor g) + 8 := by
  obtain ⟨φ, close, norm⟩ := exists_small_spectralNorm g
  have parities (S : Finset ι) :
      |correlation K fun u v => Cube.chi S fun i => if i ∈ R then σ v i else σ u i| ≤ √((1 / 2) ^ #K) := by
    have split (u v) : Cube.chi S (fun i => if i ∈ R then σ v i else σ u i) =
        Cube.chi (S \ R) (σ u) * Cube.chi (S ∩ R) (σ v) := by
      rw [← Cube.chi_inter_mul_chi_sdiff S R, mul_comm]
      exact congrArg₂ _ (Cube.chi_congr fun i hi => ite_eq_right (mem_sdiff.1 hi).2)
        (Cube.chi_congr fun i hi => ite_eq_left (mem_inter.1 hi).2)
    simp only [split]
    exact abs_correlation_mul_le K (fun _ => Cube.chi_sq ..) fun _ => Cube.chi_sq ..
  have small : |correlation K fun u v => φ fun i => if i ∈ R then σ v i else σ u i| ≤ spectralNorm φ * √((1 / 2) ^ #K) := by
    rw [spectralNorm, sum_mul]
    refine le_trans ?_ (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (parities S) (abs_nonneg _))
    simp only [← abs_mul]
    refine le_of_eq_of_le (congrArg _ ?_) (abs_sum_le_sum_abs _ _)
    simp only [correlation, ← Law.ex_const_mul, ← Law.ex_sum, ← mul_assoc, ← sum_mul, Cube.sum_coeff_mul_chi]
  have large : 1 / 3 ≤ bitSign b *
      (correlation K (fun _ _ => 1) - 2 * correlation K fun u v => φ fun i => if i ∈ R then σ v i else σ u i) := by
    simp only [correlation, ← Law.ex_const_mul, ← Law.ex_sub]
    refine Law.const_le_ex _ fun u => Law.const_le_ex _ fun v => ?_
    have h := abs_le.1 (close fun i => if i ∈ R then σ v i else σ u i).2.2
    rw [embeds] at h
    cases b <;> cases e : parity K (fun k => u k && v k) <;> simp [e] at h ⊢ <;> linarith [h.1, h.2]
  have constant := parities ∅
  simp only [Cube.chi_empty] at constant
  have one : (1 : ℝ) ≤ 2 ^ (55 * √(Lxor g)) := Real.one_le_rpow one_le_two (by positivity)
  have root := Real.sqrt_nonneg ((1 / 2) ^ #K)
  have key : (2 : ℝ) ^ (0 : ℝ) ≤ 2 ^ ((4 : ℕ) + (55 * √(Lxor g) + -(#K : ℝ) * (1 / 2))) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_mul zero_le_two (-_), ← Real.sqrt_eq_rpow,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← one_div, Real.rpow_zero]
    rw [abs_le] at small constant
    cases b <;> simp only [bitSign_true, bitSign_false] at large <;>
      linarith [small.1, small.2, constant.1, constant.2,
        mul_le_mul_of_nonneg_right norm root, mul_le_mul_of_nonneg_right one root]
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at key
  push_cast at key
  linarith

end Majority.Limits
