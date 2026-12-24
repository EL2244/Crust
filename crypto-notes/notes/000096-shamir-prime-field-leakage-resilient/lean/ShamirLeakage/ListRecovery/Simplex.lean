import Mathlib

/-!
# Lattice points in a weighted simplex

The interpolation needs two facts about the exponent vectors of weight at most `W`: how large a coordinate is on
average, and how fast their number grows with `W`. The paper gets them from volumes. Here both come from one symmetry.
The unused weight of a point, its slack, behaves like one more coordinate: exchanging it with a true coordinate is an
involution of the simplex. So on average the weight is shared equally among the coordinates and the slack.
-/

namespace ShamirLeakage.ListRecovery

open Finset

variable {J : Type} [Fintype J]

/-- The weight of the exponent vector `β`, when the variable `j` has weight `w j`. -/
def weight (w β : J → ℕ) : ℕ := w ⬝ᵥ β

variable [DecidableEq J] {w : J → ℕ}

/-- The exponent vectors of weight at most `W`, for positive weights. -/
@[irreducible] def simplex (w : J → ℕ) (W : ℕ) : Finset (J → ℕ) :=
  {β ∈ Fintype.piFinset fun _ => range (W + 1) | weight w β ≤ W}

/-- The unused weight, summed over the simplex. -/
def totalSlack (w : J → ℕ) (W : ℕ) : ℕ := ∑ β ∈ simplex w W, (W - weight w β)

theorem weight_update (β : J → ℕ) (j : J) (t : ℕ) :
    weight w (Function.update β j t) + w j * β j = weight w β + w j * t := by
  have others : ∑ i ∈ univ.erase j, w i * Function.update β j t i = ∑ i ∈ univ.erase j, w i * β i :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp only [weight, dotProduct, ← add_sum_erase _ _ (mem_univ j), others, Function.update_self]
  omega

variable (hw : ∀ j, 0 < w j)
include hw

theorem mem_simplex {W : ℕ} {β : J → ℕ} : β ∈ simplex w W ↔ weight w β ≤ W := by
  unfold simplex
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, h⟩⟩
  have : w j * β j ≤ weight w β := single_le_sum (f := fun j => w j * β j) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have := Nat.le_mul_of_pos_left (β j) (hw j)
  omega

theorem card_simplex_pos (W : ℕ) : 0 < #(simplex w W) :=
  card_pos.2 ⟨0, (mem_simplex hw).2 (by simp [weight])⟩

/-- The symmetry: a coordinate is distributed like the number of times that its weight fits into the slack. -/
theorem sum_coord_eq_sum_slack_div (W : ℕ) (j : J) :
    ∑ β ∈ simplex w W, β j = ∑ β ∈ simplex w W, (W - weight w β) / w j := by
  let swap (β : J → ℕ) := Function.update β j ((W - weight w β) / w j)
  have key (β) (hβ : β ∈ simplex w W) : weight w (swap β) + ((W - weight w β) % w j + w j * β j) = W := by
    have := (mem_simplex hw).1 hβ
    have : weight w (swap β) + _ = _ := weight_update β j _
    have := Nat.div_add_mod (W - weight w β) (w j)
    omega
  have mem (β) (hβ : β ∈ simplex w W) : swap β ∈ simplex w W := (mem_simplex hw).2 (Nat.le.intro (key β hβ))
  have back (β) (hβ : β ∈ simplex w W) : β j = (W - weight w (swap β)) / w j := by
    rw [Nat.sub_eq_of_eq_add' (key β hβ).symm, Nat.add_mul_div_left _ _ (hw j),
      Nat.div_eq_of_lt (Nat.mod_lt _ (hw j)), zero_add]
  have twice (β) (hβ : β ∈ simplex w W) : swap (swap β) = β := by
    change Function.update (swap β) j ((W - weight w (swap β)) / w j) = β
    rw [← back β hβ]
    simp [swap]
  exact sum_nbij' swap swap mem mem twice twice back

theorem mul_sum_coord_le (W : ℕ) (j : J) : w j * ∑ β ∈ simplex w W, β j ≤ totalSlack w W := by
  rw [sum_coord_eq_sum_slack_div hw, mul_sum]
  exact sum_le_sum fun _ _ => Nat.mul_div_le _ _

theorem totalSlack_le_mul_sum_coord (W : ℕ) (j : J) :
    totalSlack w W ≤ w j * ∑ β ∈ simplex w W, β j + w j * #(simplex w W) := by
  rw [sum_coord_eq_sum_slack_div hw, card_eq_sum_ones, ← mul_add, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun _ _ => (Nat.lt_mul_div_succ _ (hw j)).le

/-- With `m` coordinates, the mean slack is `W / (m + 1)`, up to rounding. -/
theorem totalSlack_bounds (W : ℕ) :
    W * #(simplex w W) ≤ (Fintype.card J + 1) * totalSlack w W ∧
      (Fintype.card J + 1) * totalSlack w W ≤ (W + ∑ j, w j) * #(simplex w W) := by
  have total : ∑ j, w j * ∑ β ∈ simplex w W, β j + totalSlack w W = W * #(simplex w W) := by
    simp only [mul_sum]
    rw [sum_comm, totalSlack, ← sum_add_distrib, card_eq_sum_ones, mul_sum, mul_one]
    exact sum_congr rfl fun β hβ => Nat.add_sub_cancel' ((mem_simplex hw).1 hβ)
  have lower := sum_le_sum fun j (_ : j ∈ univ) => mul_sum_coord_le hw W j
  have upper := sum_le_sum fun j (_ : j ∈ univ) => totalSlack_le_mul_sum_coord hw W j
  rw [sum_const, card_univ, smul_eq_mul] at lower upper
  rw [sum_add_distrib, ← sum_mul] at upper
  constructor <;> linarith

theorem totalSlack_succ (W : ℕ) : totalSlack w (W + 1) = totalSlack w W + #(simplex w W) := by
  rw [totalSlack, totalSlack, card_eq_sum_ones, ← sum_add_distrib, ← sum_subset (s₁ := simplex w W)]
  · exact sum_congr rfl fun β hβ => Nat.sub_add_comm ((mem_simplex hw).1 hβ)
  · exact fun β hβ => (mem_simplex hw).2 (Nat.le_succ_of_le ((mem_simplex hw).1 hβ))
  · intro β _ hβ
    rw [mem_simplex hw] at hβ
    omega

/-- The mean over the simplex of a second weight `c`. -/
theorem sum_weight_le (c : J → ℕ) (W : ℕ) :
    (Fintype.card J + 1) * ∑ β ∈ simplex w W, (weight c β : ℝ) ≤
      (∑ j, (c j / w j : ℝ)) * ((W + ∑ j, w j : ℕ) * #(simplex w W)) := by
  conv_lhs => simp only [weight, dotProduct, Nat.cast_sum, Nat.cast_mul]
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < w j := by exact_mod_cast hw j
  have bound : (Fintype.card J + 1) * (w j * ∑ β ∈ simplex w W, (β j : ℝ)) ≤ (W + ∑ j, w j : ℕ) * #(simplex w W) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (mul_sum_coord_le hw W j)).trans (totalSlack_bounds hw W).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [← mul_sum]
  field_simp

/-- The number of points grows no faster than the volume of a simplex with one more dimension. -/
theorem card_simplex_add_le {W M : ℕ} (hW : 0 < W) (hM : ∑ j, w j ≤ M) :
    #(simplex w (W + M)) ≤ Real.exp (M * ((Fintype.card J + 1) / W)) * #(simplex w W) := by
  have pos : (0 : ℝ) < W := by exact_mod_cast hW
  set m : ℝ := Fintype.card J + 1 with hm
  have lower (u : ℕ) : (W + u : ℝ) * #(simplex w (W + u)) ≤ m * totalSlack w (W + u) := by
    rw [hm]
    exact_mod_cast (totalSlack_bounds hw (W + u)).1
  have upper : m * totalSlack w W ≤ (W + M : ℝ) * #(simplex w W) := by
    rw [hm]
    exact_mod_cast (totalSlack_bounds hw W).2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hM W))
  have grows (u : ℕ) : totalSlack w (W + u) ≤ Real.exp (u * (m / W)) * totalSlack w W := by
    rw [Real.exp_nat_mul]
    refine le_geom (u := fun u => totalSlack w (W + u)) (Real.exp_pos _).le u fun u _ => ?_
    have step : #(simplex w (W + u)) ≤ m / W * totalSlack w (W + u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ pos]
      have : (0 : ℝ) ≤ u * #(simplex w (W + u)) := by positivity
      linarith [lower u]
    grw [← Real.add_one_le_exp, ← add_assoc, totalSlack_succ hw, Nat.cast_add]
    linarith
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < W + M by positivity)
  have := mul_le_mul_of_nonneg_left (grows M) (show 0 ≤ m by rw [hm]; positivity)
  have := mul_le_mul_of_nonneg_left upper (Real.exp_pos (M * (m / W))).le
  linarith [lower M]

end ShamirLeakage.ListRecovery
