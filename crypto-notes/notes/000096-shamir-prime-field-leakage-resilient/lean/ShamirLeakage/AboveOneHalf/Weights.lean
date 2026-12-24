import ShamirLeakage.Leakage.Arc
import ShamirLeakage.Leakage.Cosets
import ShamirLeakage.Relations.Linear

/-!
# The advantage is at most a sum over the linear relations (Inequality (10.1))

Expand the probability of each value of the leakage in its Fourier series. There is one term for each linear relation
among the shares, and the term of the trivial relation does not depend on the secret. Summed over the values of the
leakage, the size of any other term is a product of one weight for each party.
-/

noncomputable section

namespace ShamirLeakage.AboveOneHalf

open Finset Polynomial Real Resilience

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- The paper's `w_i(ξ)`: how much use the leakage function `L` can make of the coefficient `ξ` in a relation. -/
def weight (L : ZMod p → Fin m → Bool) (ξ : ZMod p) : ℝ := ∑ b, ‖fourier (fun x => if L x = b then 1 else 0) ξ‖

/-- The paper's properties (a), (b) and (c) of a weight. -/
structure IsWeight (c M : ℝ) (w : ZMod p → ℝ) : Prop where
  nonneg : ∀ ξ, 0 ≤ w ξ
  le_one : ∀ ξ, w ξ ≤ 1
  le_of_ne_zero : ∀ ξ ≠ 0, w ξ ≤ c
  sum_sq_le : ∑ ξ, w ξ ^ 2 ≤ M

theorem isWeight (L : ZMod p → Fin m → Bool) : IsWeight (arcFactor m + 2 ^ m * (2 * π / p)) (2 ^ m) (weight L) := by
  have total : ∑ b, (unif (ZMod p)).pr (fun x => L x = b) = 1 := by
    simpa only [Law.mass_map] using ((unif (ZMod p)).map L).sum_mass
  refine ⟨fun _ => sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_, fun ξ ne => ?_, ?_⟩
  · simp only [weight, fourier_eq_mean]
    refine (sum_le_sum fun b _ => (norm_cex_le _ _).trans_eq ?_).trans_eq total
    simp only [norm_mul, AddChar.norm_apply, mul_one, apply_ite norm, norm_one, norm_zero, ← Law.pr_eq]
  · refine (sum_le_sum fun b _ => norm_fourier_indicator_le ne (L · = b)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (by simpa only [Law.mass_map] using sum_sin_le_arcFactor ((unif (ZMod p)).map L)) (by simp)
  calc ∑ ξ, weight L ξ ^ 2 ≤ ∑ ξ, 2 ^ m * ∑ b, ‖fourier (fun x => if L x = b then 1 else 0) ξ‖ ^ 2 :=
        sum_le_sum fun ξ _ => sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
    _ = 2 ^ m := by
        rw [← Finset.mul_sum, sum_comm]
        simp only [parseval]
        simp only [apply_ite norm, norm_one, norm_zero, apply_ite (fun y : ℝ => y ^ 2), one_pow, zero_pow two_ne_zero,
          ← Law.pr_eq, total, mul_one]

/-- The Fourier expansion for the sharings of `s`, with the main term taken to the left. -/
theorem norm_mean_sub_main_le (I : Finset (ZMod p)) (k : ℕ) (φ : ZMod p → ZMod p → ℂ) (s : ZMod p) :
    ‖𝔼 f ∼ randomPoly (ZMod p) k, ∏ z ∈ I, φ z (s + z * f.eval z) - ∏ z ∈ I, fourier (φ z) 0‖ ≤
      ∑ ξ ∈ (dualWords I X k).erase 0, ∏ z ∈ I, ‖fourier (φ z) (ξ z)‖ := by
  have expand := fourier_expansion (J := I) (s := k) X_ne_zero φ fun _ => s
  rw [← add_sum_erase _ _ zero_mem_dualWords] at expand
  simp only [randomMultiple, cex_map, eval_mul, eval_X, Pi.zero_apply, zero_mul, map_zero_eq_one, mul_one] at expand
  rw [expand, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_prod, norm_mul, AddChar.norm_apply, mul_one])

/-- **Inequality (10.1).** Here a party's leakage function is indexed by its evaluation point. -/
theorem advantage_le_sum {n : ℕ} {z : Fin n → ZMod p} (hz : Function.Injective z) (k : ℕ)
    (L : ZMod p → ZMod p → Fin m → Bool) (s s' : ZMod p) : (shamir (k + 1) z).advantage (fun i => L (z i)) s s' ≤
      ∑ ξ ∈ (dualWords (univ.image z) X k).erase 0, ∏ y ∈ univ.image z, weight (L y) (ξ y) := by
  set leaked := fun s => (shamir (k + 1) z s).map fun x i => L (z i) (x i)
  set size := fun (ξ : ZMod p → ZMod p) i b => ‖fourier (fun x => if L (z i) x = b then 1 else 0) (ξ (z i))‖
  have value (b : Fin n → Fin m → Bool) : |(leaked s).mass b - (leaked s').mass b| ≤
      (∑ ξ ∈ (dualWords (univ.image z) X k).erase 0, ∏ i, size ξ i (b i)) * 2 := by
    obtain ⟨b, rfl⟩ : ∃ b' : ZMod p → Fin m → Bool, (fun i => b' (z i)) = b :=
      ⟨Function.extend z b default, _root_.funext (hz.extend_apply _ _)⟩
    have probability (s) : 𝔼 f ∼ randomPoly (ZMod p) k,
        ∏ y ∈ univ.image z, (if L y (s + y * f.eval y) = b y then 1 else 0) = (leaked s).mass fun i => b (z i) := by
      rw [Law.mass_map, shamir_eq, Law.pr_map, Law.pr_eq, ← cex_ofReal]
      refine mean_congr fun f _ => ?_
      simp [prod_image hz.injOn, prod_boole, apply_ite Complex.ofReal, funext_iff (g := fun i => b (z i))]
    have near (s) := norm_mean_sub_main_le (univ.image z) k (fun y x => if L y x = b y then 1 else 0) s
    simp only [probability] at near
    simp only [prod_image hz.injOn] at near
    have := (norm_sub_le _ _).trans (add_le_add (near s) (near s'))
    rwa [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_two] at this
  rw [Scheme.advantage, statDist_eq_half_sum, div_le_iff₀ two_pos]
  refine (sum_le_sum fun b _ => value b).trans_eq ?_
  rw [← Finset.sum_mul, sum_comm]
  refine congrArg (· * 2) (sum_congr rfl fun ξ _ => ?_)
  simp only [prod_image hz.injOn, weight, Fintype.prod_sum, size]

end ShamirLeakage.AboveOneHalf
