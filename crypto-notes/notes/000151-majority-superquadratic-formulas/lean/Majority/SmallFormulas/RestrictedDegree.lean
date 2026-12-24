import Majority.SmallFormulas.FourierTails
import Majority.SmallFormulas.TwoStages
import Shared.LinearAlgebra.Sums

/-!
# The degree of a restricted formula

Lemma 11.2(a), which is due to Tal. Throughout, γ is a bound on p √L. After the restriction, the expected Fourier weight
at level d is O(γ)^d. A Boolean function of degree d has weight at least 4^(-d) there.
-/

namespace Majority.SmallFormulas
open Complexity Finset
open Cube (coeff levelWeight)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : BoolFn ι} {p γ : ℝ}

/-- The weight of a set `S` moves to level d if exactly d of its variables stay free. -/
theorem ex_levelWeight_restrict (g : BoolFn ι) (d : ℕ) : ((ℛ ι p).ex fun ρ => levelWeight (toReal (g ↾ ρ)) d) =
    ∑ S, coeff (toReal g) S ^ 2 * (randomSubset ι p).pr fun J => #(S ∩ J) = d := by
  have fill (ρ : Restriction ι) (z x : ι → Bool) : (free ρ).piecewise x (ρ.fill z) = ρ.fill x :=
    funext fun i => by cases h : ρ i <;> simp [Finset.piecewise, Restriction.fill, mem_free, h]
  have h := ex_free_fill (p := p) fun J z => levelWeight (fun x : ι → Bool => toReal g (J.piecewise x z)) d
  simp only [fill, Law.ex_const] at h
  refine h.trans ?_
  simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
  refine Law.ex_congr _ fun J => ?_
  simp only [levelWeight, Law.ex_sum, Cube.ex_coeff_restrict_sq, sum_filter]
  rw [sum_comm]
  simp

/-- **Lemma 11.2(a).** The restricted function has degree d with probability O(γ)^d. -/
theorem pr_degree_eq_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) (small : p ^ 2 * L g ≤ γ ^ 2) (d : ℕ) :
    ((ℛ ι p).pr fun ρ => degree (g ↾ ρ) = d) ≤ (2 ^ 14 * γ) ^ d := by
  obtain rfl | hd := d.eq_zero_or_pos
  · simpa using Law.pr_le_one _ _
  obtain hL | hL := (L g).eq_zero_or_pos
  · have const (ρ : Restriction ι) : degree (g ↾ ρ) = 0 := degree_eq_zero_iff.2 fun _ _ => isConstant_of_L_eq_zero hL _ _
    rw [Law.pr_eq_zero _ fun ρ => (const ρ).trans_ne hd.ne]
    positivity
  have one : 1 ≤ √(L g) := Real.one_le_sqrt.2 (by exact_mod_cast hL)
  have rate : p * √(L g) ≤ γ :=
    le_of_pow_le_pow_left₀ two_ne_zero hγ (by rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
  obtain ⟨D, pos, lower, upper⟩ : ∃ D : ℕ, 0 < D ∧ 15 * √(L g) ≤ D ∧ D < 15 * √(L g) + 1 :=
    ⟨_, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  calc _ ≤ (ℛ ι p).ex fun ρ => 4 ^ d * levelWeight (toReal (g ↾ ρ)) d := by
        refine Law.pr_le_ex _ (fun ρ => mul_nonneg (by positivity) (Cube.levelWeight_nonneg _ _)) ?_
        rintro ρ rfl
        obtain ⟨S, card, large⟩ := exists_large_coeff hd
        exact large.trans <| mul_le_mul_of_nonneg_left (single_le_sum (f := fun S => coeff (toReal (g ↾ ρ)) S ^ 2)
          (fun _ _ => sq_nonneg _) (mem_powersetCard.2 ⟨subset_univ S, card⟩)) (by positivity)
    _ ≤ 4 ^ d * ((∑ S, coeff (toReal g) S ^ 2 * (#S).choose d) * p ^ d) := by
        rw [Law.ex_const_mul, ex_levelWeight_restrict, sum_mul]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => ?_) (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((Law.pr_mono _ fun _ => Eq.ge).trans (pr_le_card_inter h0 h1 S d)) (sq_nonneg _)
    _ ≤ 4 ^ d * (12 ^ d * (18 * D) ^ d * p ^ d) := by
        have := (sum_coeff_sq_mul_choose_le lower pos hd).trans
          (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hd.ne') (by positivity))
        gcongr
    _ ≤ _ := by
        simp only [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

/-- A formula counts as small if p √L is at most 1 / C₁. -/
def C₁ : ℝ := 2 ^ 47

theorem C₁_pos : 0 < C₁ := by unfold C₁; positivity

/-- **Equation (11.1).** The degree of a small restricted formula has bounded exponential moments, and the degrees from
k on contribute O(γ^k) to them. -/
theorem ex_pow_degree_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : C₁ * γ ≤ 1) (small : p ^ 2 * L g ≤ γ ^ 2) (k : ℕ) :
    ((ℛ ι p).ex fun ρ => if k ≤ degree (g ↾ ρ) then (256 ^ 4) ^ degree (g ↾ ρ) else 0) ≤ 2 * (C₁ * γ) ^ k := by
  have nonneg := mul_nonneg C₁_pos.le hγ
  calc _ = ∑ d ∈ Ico k (Fintype.card ι + 1), (256 ^ 4) ^ d * (ℛ ι p).pr fun ρ => degree (g ↾ ρ) = d := by
        simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
        refine Law.ex_congr _ fun ρ => ?_
        simp [Nat.lt_succ_of_le (degree_le_iff.2 (Cube.degreeLE_card (toReal (g ↾ ρ))))]
    _ ≤ ∑ d ∈ Ico k (Fintype.card ι + 1), (C₁ * γ / 2) ^ d := sum_le_sum fun d _ =>
        (mul_le_mul_of_nonneg_left (pr_degree_eq_le h0 h1 hγ small d) (by positivity)).trans_eq
          ((mul_pow _ _ d).symm.trans (congrArg (· ^ d) (by unfold C₁; ring)))
    _ ≤ 2 * (C₁ * γ / 2) ^ k := Real.sum_pow_le_two_mul_pow (by linarith) (by linarith) fun _ hd => (mem_Ico.1 hd).1
    _ ≤ _ := by gcongr; linarith

end Majority.SmallFormulas
