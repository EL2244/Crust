import Shared.LinearAlgebra.MeanValue

/-!
# A function of a random set of colors (Section 11.3)

Let `S` contain each color independently with probability `p`. By the Margulis–Russo formula, the mean of `y S` changes
with `p` at a rate equal to the total influence of the colors. So if the colors always lower `y`, in total, by a fixed
multiple of its value, then the mean decays exponentially.
-/

noncomputable section

namespace ThreeQueryLCC.AnyField

open Finset

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The probability that the random set agrees with `S` on the colors in `T`. -/
def chance (p : ℝ) (T S : Finset K) : ℝ := ∏ c ∈ T, if c ∈ S then p else 1 - p

/-- The mean of `y` at the random set, as a polynomial in `p`. -/
def mean (p : ℝ) (y : Finset K → ℝ) : ℝ := ∑ S, chance p univ S * y S

theorem mean_zero (y : Finset K → ℝ) : mean 0 y = y ∅ := by
  rw [mean, sum_eq_single ∅ _ (by simp)]
  · simp [chance]
  · intro S _ hS
    obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 hS
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ c) (by simp [hc])) _

/-- At `p = 1 / 2`, a set and its complement are equally likely. -/
theorem exists_add_compl_le_mean (y : Finset K → ℝ) : ∃ S, y S + y Sᶜ ≤ 2 * mean (1 / 2) y := by
  have half (S : Finset K) : chance (1 / 2) univ S = (2 ^ Fintype.card K)⁻¹ := by
    rw [chance, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; simp
  have compl : ∑ S, y Sᶜ = ∑ S, y S := compl_bijective.sum_comp y
  obtain ⟨S, -, hS⟩ := exists_le_of_sum_le (f := fun S => y S + y Sᶜ) (g := fun _ => 2 * mean (1 / 2) y)
    univ_nonempty (le_of_eq (by
      simp only [sum_add_distrib, compl, mean, half, ← mul_sum, sum_const, card_univ, Fintype.card_finset,
        nsmul_eq_mul]
      push_cast; field_simp; ring))
  exact ⟨S, hS⟩

/-- The Margulis–Russo formula. -/
theorem hasDerivAt_mean (y : Finset K → ℝ) (p : ℝ) :
    HasDerivAt (mean · y) (mean p fun S => ∑ c, (y (insert c S) - y (S.erase c))) p := by
  have factor (S : Finset K) (c : K) :
      HasDerivAt (fun p => if c ∈ S then p else 1 - p) (if c ∈ S then 1 else -1) p := by
    split_ifs <;> differentiate <;> ring
  refine (HasDerivAt.fun_sum fun S _ =>
    (HasDerivAt.fun_finsetProd fun c _ => factor S c).mul_const (y S)).congr_deriv ?_
  simp only [mean, sum_mul, mul_sum, smul_eq_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Finset K)))]
  refine sum_congr rfl fun c _ => ?_
  -- Pair each set that lacks `c` with the set that has it.
  have pair (f : Finset K → ℝ) : ∑ S, f S = ∑ S ∈ (univ.erase c).powerset, (f S + f (insert c S)) := by
    rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase c _), insert_erase (mem_univ c), powerset_univ]
  have split (S : Finset K) : chance p univ S = (if c ∈ S then p else 1 - p) * chance p (univ.erase c) S :=
    (mul_prod_erase _ _ (mem_univ c)).symm
  have others (S : Finset K) : chance p (univ.erase c) (insert c S) = chance p (univ.erase c) S :=
    prod_congr rfl fun c' hc' => by simp [ne_of_mem_erase hc']
  change ∑ S, chance p (univ.erase c) S * _ * _ = _
  rw [pair, pair]
  refine sum_congr rfl fun S hS => ?_
  have hc : c ∉ S := fun h => notMem_erase c _ (mem_powerset.1 hS h)
  simp only [split, others, hc, mem_insert_self, ite_true, ite_false, insert_idem, erase_insert hc,
    erase_eq_of_notMem hc]
  ring

/-- If the colors lower `y` at the rate `θ`, then they can be split into two sets at both of which `y` is small. -/
theorem exists_split_of_influence {y : Finset K → ℝ} {θ : ℝ}
    (h : ∀ S, θ * y S ≤ ∑ c, (y (S.erase c) - y (insert c S))) :
    ∃ S, (y S + y Sᶜ) * Real.exp (θ / 2) ≤ 2 * y ∅ := by
  have rate {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
      (mean p fun S => ∑ c, (y (insert c S) - y (S.erase c))) + mean p y * θ ≤ 0 := by
    rw [mean, mean, sum_mul, ← sum_add_distrib]
    refine sum_nonpos fun S _ => ?_
    have hp : 0 ≤ chance p univ S := prod_nonneg fun c _ => by split_ifs <;> linarith
    have := mul_le_mul_of_nonneg_left (h S) hp
    simp only [sum_sub_distrib] at this ⊢
    linarith
  have growth (p : ℝ) : HasDerivAt (fun p => Real.exp (θ * p)) (Real.exp (θ * p) * θ) p := by differentiate <;> ring
  have decay := ge_of_hasDerivAt_nonpos (a := 0) (b := 1 / 2) (by norm_num)
    (fun p _ => (hasDerivAt_mean y p).fun_mul (growth p))
    (fun p hp => by linarith [mul_nonpos_of_nonpos_of_nonneg (rate hp.1 hp.2) (Real.exp_pos (θ * p)).le])
  simp only [mean_zero, mul_zero, Real.exp_zero, mul_one, mul_one_div] at decay
  obtain ⟨S, hS⟩ := exists_add_compl_le_mean y
  exact ⟨S, by linarith [mul_le_mul_of_nonneg_right hS (Real.exp_pos (θ / 2)).le]⟩

end ThreeQueryLCC.AnyField
