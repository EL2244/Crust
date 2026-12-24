import BackdooredHashes.Information.Extrinsic

/-!
# An exponential bound on the deficiency

Section 7 shows that the deficiency stays small by means of a quantity `Φ` that is at least `2 ^ d`, does not grow on
average when a position is fixed, and at most doubles on average with an answer. The paper's `Φ` counts the symbols in
the transcript. Here its part is played by the largest density of the free bits, which depends only on the state.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} {η : ℝ}

/-- The largest density of `x_U` relative to a uniform string. -/
def peak (X : Source I) (U : Finset I) : ℝ := ⨆ a : I → Bit, 2 ^ U.card * X.pr fun x => ∀ i ∈ U, x i = a i

variable (X : Source I) {U : Finset I} {j : I}

/-- If each of the two values of `f` contributes at most `c` to the density of `x_U`, then after `f(x)` is revealed the
peak is at most `2 c` on average. -/
theorem ex_peak_cond_le (f : (I → Bit) → Bit) {c : ℝ}
    (h : ∀ v (a : I → Bit), 2 ^ U.card * (X.pr fun x => f x = v ∧ ∀ i ∈ U, x i = a i) ≤ c) :
    (X.ex fun x => peak (X.cond (f · = f x)) U) ≤ 2 * c := by
  have each (v : Bit) : X.pr (f · = v) * peak (X.cond (f · = v)) U ≤ c := by
    rcases (X.pr_nonneg (f · = v)).eq_or_lt with never | pos
    · rw [← never, zero_mul]
      exact le_trans (by positivity) (h v 0)
    · refine (le_div_iff₀' pos).1 (ciSup_le fun a => ?_)
      rw [Law.pr_cond pos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h v a) pos.le
  refine ((X.map f).ex_eq_sum fun v => peak (X.cond (f · = v)) U).trans_le ?_
  rw [sum_bit, two_mul]
  exact add_le_add (each 0) (each 1)

variable [Fintype I]

theorem le_peak (U : Finset I) (a : I → Bit) : 2 ^ U.card * (X.pr fun x => ∀ i ∈ U, x i = a i) ≤ peak X U :=
  le_ciSup (f := fun a : I → Bit => 2 ^ U.card * X.pr fun x => ∀ i ∈ U, x i = a i) (Finite.bddAbove_range _) a

theorem peak_nonneg (U : Finset I) : 0 ≤ peak X U := le_trans (by positivity) (le_peak X U 0)

positivity_lemma peak_nonneg

theorem peak_unif (U : Finset I) : peak (unif (I → Bit)) U = 1 := by
  have flat (a : I → Bit) : 2 ^ U.card * ((unif (I → Bit)).pr fun x => ∀ i ∈ U, x i = a i) = 1 := by
    rw [unif_fun, Law.pr_pi_forall_mem _ U fun i u => u = a i]
    simp [pr_unif_eq]
  simp only [peak, flat, ciSup_const]

/-- Entropy is at least min-entropy. This is the inequality `Δ ≤ log Φ` of Section 7. -/
theorem deficiency_le_of_peak_le {n : ℕ} (h : peak X U ≤ 2 ^ n) : deficiency X U ≤ n := by
  rw [deficiency, sub_le_comm, Law.entropy_map_eq_ex]
  refine X.const_le_ex_support fun a ha => ?_
  have pos : 0 < X.pr fun x => ∀ i ∈ U, x i = a i := Law.pr_pos_iff.2 ⟨a, ha, fun _ _ => rfl⟩
  have bound := Real.logb_two_le_logb_two (by positivity) ((le_peak X U a).trans h)
  rw [Real.logb_mul (by positivity) pos.ne', Real.logb_two_two_pow, Real.logb_two_two_pow] at bound
  simp only [projection_eq_iff]
  linarith

/-- A one-bit answer at most doubles the peak on average. -/
theorem peak_answer (f : (I → Bit) → Bit) (U : Finset I) :
    (X.ex fun x => peak (X.cond (f · = f x)) U) ≤ 2 * peak X U :=
  ex_peak_cond_le X f fun _ a =>
    (mul_le_mul_of_nonneg_left (X.pr_mono fun _ => And.right) (by positivity)).trans (le_peak X U a)

/-- Fixing a position does not raise the peak on average, whether its bit is erased or revealed. -/
theorem peak_fix [DecidableEq I] (h0 : 0 ≤ η) (h1 : η ≤ 1) (hj : j ∈ U) :
    ((symbol η X j).ex fun u => peak (restrict X j u) (U.erase j)) ≤ peak X U := by
  have half (u : Bit) (a : I → Bit) :
      2 ^ (U.erase j).card * (X.pr fun x => x j = u ∧ ∀ i ∈ U.erase j, x i = a i) ≤ peak X U / 2 := by
    have same (x : I → Bit) : (∀ i ∈ U, x i = Function.update a j u i) ↔ x j = u ∧ ∀ i ∈ U.erase j, x i = a i := by
      conv_lhs => rw [← insert_erase hj, forall_mem_insert]
      simp +contextual
    have bound := le_peak X U (Function.update a j u)
    rw [X.pr_congr same, ← card_erase_add_one hj, pow_succ] at bound
    linarith
  have erased : peak X (U.erase j) ≤ peak X U := ciSup_le fun a => by
    rw [X.pr_eq_sum_fiber _ (· j), sum_bit]
    linarith [half 0 a, half 1 a]
  have revealed : (X.ex fun x => peak (restrict X j (some (x j))) (U.erase j)) ≤ 2 * (peak X U / 2) :=
    ex_peak_cond_le X (· j) half
  rw [ex_symbol X j h0 h1, restrict_none]
  linarith [mul_le_mul_of_nonneg_left erased h0, mul_le_mul_of_nonneg_left revealed (sub_nonneg.2 h1)]

end BackdooredHashes
