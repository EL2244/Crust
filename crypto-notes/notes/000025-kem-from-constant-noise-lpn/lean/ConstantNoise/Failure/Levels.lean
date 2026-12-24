import ConstantNoise.Failure.Biases
import ConstantNoise.Failure.Block
import ConstantNoise.Failure.Tables

/-!
# The tables for the levels are upper bounds

`Scores.lean` bounds the probability of each single score. Here these bounds are added up over a range of levels.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real
variable {edges : List ℕ} {lo hi : ℕ}

/-- The level of a score that does not wrap around. -/
theorem level_eq {s : ℤ} (lo : -8192 ≤ s) (hi : s < 13654) : level s = min 1023 (3 * s / 16).toNat := by
  rw [level, Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel_right]

/-- Add up the bounds for single scores. -/
theorem pr_between (μ : Law Pattern) {G : Pattern → Prop} {c : ℝ} {f : ℕ → ℕ}
    (inside : ∀ e, G e → 2 * lo ≤ signSum e ∧ signSum e < 2 * hi)
    (each : ∀ h < hi, (μ.pr fun e => G e ∧ signSum e = 2 * h) ≤ c * value (f h)) :
    μ.pr G ≤ c * value (sumBetween lo hi f) := by
  rw [sumBetween, value_sum, mul_sum]
  refine (μ.pr_mono fun e he => ?_).trans ((μ.pr_exists_mem_le _ _).trans
    (sum_le_sum fun i hi => each (lo + i) (by have := mem_range.1 hi; omega)))
  have := inside e he
  have := signSum_even e
  exact ⟨(signSum e / 2).toNat - lo, mem_range.2 (by omega), he, by omega⟩

/-! ## A wrong symbol -/

theorem pr_wrong_between (lo hi : ℕ) :
    ((unif Pattern).pr fun y => (2 * lo ≤ signSum y ∧ signSum y < 2 * hi) ∧ signSum y < 6000) ≤ value (wrongWeight lo hi) := by
  refine (pr_between _ (c := 0.0017) (f := fun h => expUp (h ^ 2) 110592 4) (fun _ => And.left) fun h _ => ?_).trans
    (le_trans (by rw [value_mul]; push_cast; linarith) (div_le_value_divUp _ _))
  by_cases small : h ≤ 3000
  · refine (Law.pr_mono _ fun _ => And.right).trans ((pr_wrong_eq small).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact le_trans (by push_cast; rfl) (exp_le_value_expUp _ (by norm_num) 4)
  · rw [Law.pr_eq_zero _ fun y hy => by omega]
    exact mul_nonneg (by norm_num) (value_nonneg _)

theorem pr_wrongTail (j : ℕ) :
    ((unif Pattern).pr fun y => 2 * half (entry edges j) ≤ signSum y ∨ 6000 ≤ signSum y ∨ signSum y ≤ -6000) ≤
      value (wrongTail edges j) := by
  induction j with
  | zero =>
    rw [wrongTail, value_add]
    exact (Law.pr_le_add _ fun y hy => by omega).trans
      (add_le_add (pr_wrong_between _ _) (pr_wrong_far.trans (by norm_num [value, one])))
  | succ j ih =>
    rw [wrongTail, value_add]
    exact (Law.pr_le_add _ fun y hy => by omega).trans (add_le_add (pr_wrong_between _ _) ih)

/-- Whatever the error pattern is, a wrong symbol reaches a level with probability at most q. -/
theorem pr_reaches (e : Pattern) (edges : List ℕ) (j : ℕ) :
    (unif Pattern).pr (Reaches e (entry edges j)) ≤ value (reach edges j) := by
  rw [reach]
  split_ifs with last
  · exact (Law.pr_le_one _ _).trans value_one.ge
  refine (pr_unif_comp (law_add_left e) fun y => entry edges j ≤ level (signSum y)).le.trans
    ((Law.pr_mono _ fun y hy => ?_).trans (pr_wrongTail j))
  by_contra! low
  rw [level_eq (by omega) (by omega)] at hy
  rw [half] at low
  have : 16 * entry edges j ≤ 3 * signSum y := by omega
  obtain ⟨h, even⟩ := signSum_even y
  omega

/-! ## The true symbol -/

theorem entry_length (v : List ℕ) : entry v v.length = 0 := by simp [entry_eq]

/-- The range that the score `s` lies in. -/
def rangeOf (edges : List ℕ) (s : ℤ) : ℕ :=
  Nat.find (p := fun j => entry edges j = 0 ∨ 2 * half (entry edges j) ≤ s) ⟨_, .inl (entry_length edges)⟩

theorem rangeOf_spec (edges : List ℕ) (s : ℤ) :
    entry edges (rangeOf edges s) = 0 ∨ 2 * half (entry edges (rangeOf edges s)) ≤ s :=
  Nat.find_spec (p := fun j => entry edges j = 0 ∨ 2 * half (entry edges j) ≤ s) _

theorem rangeOf_le {s : ℤ} {j : ℕ} (h : entry edges j = 0 ∨ 2 * half (entry edges j) ≤ s) : rangeOf edges s ≤ j :=
  Nat.find_le h

/-- A score reaches the lowest level of its range. -/
theorem edge_le_level (edges_le : ∀ l ∈ edges, l ≤ 1023) {s : ℤ} (noWrap : s < 13654) :
    entry edges (rangeOf edges s) ≤ level s := by
  have small (j : ℕ) : entry edges j ≤ 1023 := by
    by_cases hj : j < edges.length
    · exact edges_le _ (by simp [entry_eq, hj])
    · simp [entry_eq, hj]
  have := small (rangeOf edges s)
  rcases rangeOf_spec edges s with last | above
  · omega
  rw [half] at above
  have : 16 * entry edges (rangeOf edges s) ≤ 3 * s := by omega
  rw [level_eq (by omega) noWrap]
  omega

theorem exp_le_chernoff (V : ℕ) {h : ℕ} (le : h ≤ hi) {α : ℝ} (hα : α = tilt V hi / 1000000) :
    exp (α * (2 * h) + (V * α ^ 2 - 5259 * α)) ≤ value (chernoff V (tilt V hi) h) := by
  refine le_trans (le_of_eq (congrArg exp ?_)) (exp_le_value_expUp _ (by norm_num) 4)
  have best : tilt V hi ≤ (5259 - 2 * hi) * 1000000 / (2 * V) := min_le_right _ _
  generalize tilt V hi = a at best hα
  by_cases below : 2 * hi ≤ 5259
  · have := Nat.mul_le_of_le_div _ _ _ best
    rw [Nat.mul_left_comm, Nat.mul_comm a] at this
    rw [hα, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [show 5259 - 2 * hi = 0 by omega, Nat.zero_mul, Nat.zero_div] at best
    rw [hα, Nat.le_zero.1 best, Nat.zero_mul]
    simp

/-- The true score lies in a range with at most its weight, up to a tame factor. -/
theorem pr_range {m : ℕ} (hm : m ≤ 6) (edges : List ℕ) (j : ℕ) : ∃ Λ, Tame sharedNoise m Λ ∧ ∀ E, Typical E →
    ((errorPattern (syndromeNoise E)).pr fun e => rangeOf edges (signSum e) = j) ≤
      exp (Λ E) * value (trueWeight (halfVariance m) edges j) := by
  obtain _ | j := j
  · exact ⟨_, tame_zero, fun E _ => (Law.pr_le_one _ _).trans (by rw [trueWeight, value_one, exp_zero, mul_one])⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, half (entry edges j) = hi := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = tilt (halfVariance m) hi / 1000000 := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have α1 : α ≤ 0.02 := by
    have : (tilt (halfVariance m) hi : ℝ) ≤ (20000 : ℕ) := Nat.cast_le.2 (min_le_left _ _)
    push_cast at this
    linarith
  obtain ⟨Λ, tame, exponent_le⟩ := exists_tame_exponent hm α0 α1
  refine ⟨Λ, tame, fun E typical => ?_⟩
  have curve (h : ℕ) (le : h ≤ hi) : exp (α * ((2 * h : ℤ) : ℝ) + exponent (syndromeNoise E) α) ≤
      exp (Λ E) * value (chernoff (halfVariance m) (tilt (halfVariance m) hi) h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_chernoff _ le hα) (exp_pos _).le)
    rw [← exp_add, exp_le_exp, halfVariance]
    push_cast
    linarith only [exponent_le E typical]
  have under {s : ℤ} (h : rangeOf edges s = j + 1) : s < 2 * hi :=
    not_le.1 fun le => by have := rangeOf_le (.inr (hhi ▸ le)); omega
  simp only [trueWeight, hhi]
  split_ifs with last
  · exact (Law.pr_mono _ fun e he => (under he).le).trans ((typical.mild.pr_le α0 α1 _).trans (curve hi le_rfl))
  refine (pr_between _ (lo := half (entry edges (j + 1))) (c := 0.00181 * exp (Λ E))
    (f := chernoff (halfVariance m) (tilt (halfVariance m) hi))
    (fun e he => ⟨(he ▸ rangeOf_spec edges (signSum e)).resolve_left last, under he⟩) fun h lt => ?_).trans ?_
  · refine (Law.pr_mono _ fun _ => And.right).trans ((typical.mild.pr_eq α0 α1 (dvd_mul_right 2 _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (curve h lt.le) (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_value_divUp _ _) (exp_pos _).le)
    rw [value_mul]
    push_cast
    linarith only []

end ConstantNoise.Failure
