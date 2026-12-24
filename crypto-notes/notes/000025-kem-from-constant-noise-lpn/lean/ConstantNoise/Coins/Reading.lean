import ConstantNoise.Coins.Steps
import ConstantNoise.Definitions.Strings
import Shared.Probability.Concentration.Chernoff
import Shared.Probability.RandomLinear
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# Recovering a vector from coins

Suppose that a coin shows heads slightly more often when a linear equation of our choice holds for a hidden vector. The
equations for which we saw heads then form a noisy word of a random linear code, and the reductions can afford to decode
it by exhaustive search. Gallager's form of the union bound keeps the number of tosses small.
-/

noncomputable section
namespace ConstantNoise
open Real Finset
variable {d b m cap : ℕ} {p p' : ℝ} {z z' : Str d} {Z : Finset (Str d)}

/-- The pair (r, c) stands for the equation ⟨z, r⟩ = c. -/
abbrev Equation (d : ℕ) : Type := Str d × F2

/-- The number of equations that `z` satisfies. -/
def agreement (equations : Fin cap → Equation d) (z : Str d) : ℕ := #{i | z ⬝ᵥ (equations i).1 = (equations i).2}

/-- Toss the coin of a uniform equation, and keep the equation if it shows heads. -/
def headsOnly (toss : Equation d → Law Bool) : Law (Option (Equation d)) :=
  (unif _).bind fun e => (toss e).map fun heads => if heads then some e else none

/-- Draw `m` times and keep the first `cap` results. The list is padded with zeros, and the equation 0 always holds. -/
def collect {E : Type} [Zero E] (μ : Law (Option E)) (m cap : ℕ) : Law (Fin cap → E) :=
  (μ.iid (Fin m)).map fun e i => ((List.ofFn e).filterMap id).getD i 0

/-- Nothing, or an equation for `z` with a uniform left side and the given error. -/
def equationWith (z : Str d) (error : Option F2) : Law (Option (Equation d)) :=
  (unif (Str d)).map fun r => error.map fun e => (r, z ⬝ᵥ r + e)

/-- By how much an equation favours `z'` over `z`. -/
def favours (z z' : Str d) (e : Equation d) : ℝ := (if z' ⬝ᵥ e.1 = e.2 then 1 else 0) - if z ⬝ᵥ e.1 = e.2 then 1 else 0

/-! ## Gallager's bound -/

/-- The exponent that one draw contributes, for the parameter `a` and a given error. -/
def gallagerExponent (a : ℝ) (error : Option F2) : ℝ := error.elim 0 fun e => 2.5 * a ^ 2 + if e = 0 then -a else a

/-- A wrong vector satisfies each equation with probability 1/2, whatever its error is. -/
theorem ex_exp_favours_le (wrong : z' ≠ z) (a : ℝ) (error : Option F2) :
    ((equationWith z error).ex fun e => exp (10 * a * e.elim 0 (favours z z'))) ≤ exp (5 * gallagerExponent a error) := by
  rcases error with _ | e
  · simp [equationWith, gallagerExponent, Law.ex_map, Law.ex_const]
  have difference (r : Str d) : favours z z' (r, z ⬝ᵥ r + e) =
      (if (z' - z) ⬝ᵥ r = e then 1 else 0) - if e = 0 then 1 else 0 := by
    simp only [favours, sub_dotProduct, sub_eq_iff_eq_add', left_eq_add]
  simp only [equationWith, Law.ex_map, Option.map_some, Option.elim_some, difference, gallagerExponent]
  rw [ex_unif_comp (law_dotProduct (sub_ne_zero.2 wrong))
    fun c => exp (10 * a * ((if c = e then 1 else 0) - if e = 0 then 1 else 0)), ex_unif_F2]
  have bound (s : ℝ) : (exp (5 * a + s) + exp (-(5 * a) + s)) / 2 ≤ exp ((5 * a) ^ 2 / 2 + s) := by
    have := mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq (5 * a)) (exp_nonneg s)
    rw [exp_add, exp_add, exp_add]
    rw [cosh_eq] at this
    linarith
  obtain rfl | rfl : e = 0 ∨ e = 1 := by clear difference; revert e; decide
  · simp only [ite_true, one_ne_zero, ite_false]
    refine le_trans (le_of_eq ?_) ((bound (-(5 * a))).trans (le_of_eq ?_))
    · congr 3 <;> ring
    · congr 1; ring
  · simp only [ite_true, one_ne_zero, zero_ne_one, ite_false]
    rw [add_comm]
    refine le_trans (le_of_eq ?_) ((bound (5 * a)).trans (le_of_eq ?_))
    · congr 3 <;> ring
    · congr 1; ring

/-- Given the errors, take the union bound over the wrong vectors, and then its fifth root. -/
theorem pr_rival_le (few : #Z ≤ 2 ^ b) {a : ℝ} (a0 : 0 ≤ a) (error : Fin m → Option F2) :
    ((Law.pi fun i => equationWith z (error i)).pr fun e => ∃ z' ∈ Z.erase z, 0 ≤ ∑ i, (e i).elim 0 (favours z z')) ≤
      exp (0.13863 * b + ∑ i, gallagerExponent a (error i)) := by
  rcases le_total 0 (0.13863 * b + ∑ i, gallagerExponent a (error i)) with large | small
  · exact (Law.pr_le_one _ _).trans (one_le_exp large)
  have two : (2 : ℝ) ≤ exp 0.69315 := by numerical
  have count : (#(Z.erase z) : ℝ) ≤ exp (b * 0.69315) := by
    rw [exp_nat_mul]
    exact le_trans (by exact_mod_cast card_erase_le.trans few) (pow_le_pow_left₀ two_pos.le two b)
  refine (Law.pr_exists_mem_le_card_mul _ _ fun z' h => Law.pr_ge_le_of_ex_exp_le (by positivity)
    (Law.ex_pi_exp_sum_le (S := univ) (X := fun _ (e : Option _) => e.elim 0 (favours z z'))
      fun i _ => ex_exp_favours_le (ne_of_mem_erase h) a (error i)) 0).trans ?_
  refine (mul_le_mul_of_nonneg_right count (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_sum]
  linarith

theorem gallager_factor {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 12) :
    exp (2.5 * a ^ 2 + -a) - 1 + (1 - 12 * a) * (exp (2.5 * a ^ 2 + a) - 1) ≤ -6 * a ^ 2 := by
  have square := mul_le_mul_of_nonneg_left a1 a0
  have cube := mul_le_mul_of_nonneg_left a1 (pow_nonneg a0 2)
  have fourth := mul_le_mul_of_nonneg_left a1 (pow_nonneg a0 3)
  have right := exp_le_quadratic_of_nonpos (show 2.5 * a ^ 2 + -a ≤ 0 by linarith)
  have wrong : exp (2.5 * a ^ 2 + a) - 1 ≤ a + 3 * a ^ 2 + 4 * a ^ 3 := by
    have w0 : 0 ≤ 2.5 * a ^ 2 + a := by positivity
    have taylor := exp_bound' w0 (by linarith) (n := 3) (by norm_num)
    have third := pow_le_pow_left₀ w0 (show 2.5 * a ^ 2 + a ≤ 1.25 * a by linarith) 3
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at taylor
    push_cast at taylor
    linarith [pow_nonneg a0 3]
  linarith [mul_le_mul_of_nonneg_left wrong (show 0 ≤ 1 - 12 * a by linarith), pow_nonneg a0 3, pow_nonneg a0 4]

theorem ex_error (error : Law (Option F2)) (φ : Option F2 → ℝ) :
    error.ex φ = φ none + error.mass (some 0) * (φ (some 0) - φ none) + error.mass (some 1) * (φ (some 1) - φ none) := by
  have split (e) : φ e = φ none + (if e = some 0 then φ (some 0) - φ none else 0) +
      if e = some 1 then φ (some 1) - φ none else 0 := by
    obtain rfl | rfl | rfl : e = none ∨ e = some 0 ∨ e = some 1 := by revert e; decide
    all_goals simp
  rw [error.ex_congr split, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_ite, Law.ex_ite]
  simp only [Law.mass, mul_zero, add_zero]

variable {error : Law (Option F2)}

/-- A draw gives a right equation with probability p' / 2 and a wrong one with probability p / 2. -/
theorem gallager (right : error.mass (some 0) = p' / 2) (wrong : error.mass (some 1) = p / 2) (lt : p < p')
    (few : #Z ≤ 2 ^ b) :
    (((error.bind (equationWith z)).iid (Fin m)).pr fun e => ∃ z' ∈ Z.erase z, 0 ≤ ∑ i, (e i).elim 0 (favours z z')) ≤
      exp (0.13863 * b - m * info p p' / 12) := by
  have p0 : 0 ≤ p := by linarith [error.mass_nonneg (some 1)]
  have pos : 0 < p' := p0.trans_lt lt
  obtain ⟨a, a0, a1, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 / 12 ∧ p = p' * (1 - 12 * a) :=
    ⟨(1 - p / p') / 12, by linarith [(div_le_one pos).2 lt.le], by linarith [div_nonneg p0 pos.le], by field_simp; ring⟩
  have hI : info (p' * (1 - 12 * a)) p' = 36 * a ^ 2 * p' := by rw [info_of_le lt.le]; field_simp; ring
  have one : (error.ex fun e => exp (1 * gallagerExponent a e)) ≤ exp (-3 * a ^ 2 * p') := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [ex_error, right, wrong]
    simp only [gallagerExponent, Option.elim_none, Option.elim_some, one_mul, exp_zero, ite_true, one_ne_zero, ite_false]
    linarith [mul_le_mul_of_nonneg_left (gallager_factor a0 a1) pos.le]
  have all := Law.ex_pi_exp_sum_le (μ := fun _ : Fin m => error) (S := univ) fun _ _ => one
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  rw [Law.iid, Law.pi_bind, Law.pr_bind]
  refine (Law.ex_mono _ (pr_rival_le few a0)).trans ?_
  simp only [exp_add, Law.ex_const_mul]
  refine (mul_le_mul_of_nonneg_left all (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, hI]
  linarith

/-! ## Keeping only a limited number of equations -/

theorem sum_filterMap_id {E : Type} (φ : E → ℝ) (e : Fin m → Option E) :
    (((List.ofFn e).filterMap id).map φ).sum = ∑ i, (e i).elim 0 φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    cases e 0 <;> simp

theorem sum_padded {E : Type} [Zero E] {φ : E → ℝ} (zero : φ 0 = 0) (l : List E) (fits : l.length ≤ cap) :
    ∑ i : Fin cap, φ (l.getD i 0) = (l.map φ).sum := by
  induction l generalizing cap with
  | nil => simp [zero]
  | cons e l ih =>
    obtain _ | cap := cap
    · cases fits
    · rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih (Nat.le_of_succ_le_succ fits)]
      rfl

theorem pr_overflow_le {E : Type} {μ : Law (Option E)} (room : 1.01 * (m * μ.ex fun e => e.elim 0 1) + 2 ^ 20 ≤ cap) :
    ((μ.iid (Fin m)).pr fun e => (cap : ℝ) ≤ ∑ i, (e i).elim 0 1) ≤ 1e-9 := by
  have range (e : Option E) : (0 : ℝ) ≤ e.elim 0 1 ∧ e.elim 0 1 ≤ (1 : ℝ) := by cases e <;> simp
  have moment := Law.subPoisson_sum (fun _ : Fin m => μ) univ (fun _ e => e.elim 0 1) (fun _ _ e _ => range e) 0.01
  refine (Law.pr_ge_le_of_ex_exp_le (by norm_num) moment _).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have mean : 0 ≤ m * μ.ex fun e => e.elim 0 1 := mul_nonneg m.cast_nonneg (μ.const_le_ex fun e => (range e).1)
  refine (exp_le_exp.2 ?_).trans (show exp (-10000) ≤ 1e-9 by numerical)
  linarith [mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq (show (0.01 : ℝ) ≤ 1 by norm_num)) mean]

/-- **Recovering a vector** from noisy equations: it satisfies more of them than any other element of `Z`. -/
theorem reading (right : error.mass (some 0) = p' / 2) (wrong : error.mass (some 1) = p / 2) (lt : p < p')
    (few : #Z ≤ 2 ^ b) (room : 1.01 * (m * ((p + p') / 2)) + 2 ^ 20 ≤ cap) :
    1 - exp (0.13863 * b - m * info p p' / 12) - 1e-9 ≤
      (collect (error.bind (equationWith z)) m cap).pr fun e => ∀ z' ∈ Z, z' ≠ z → agreement e z' < agreement e z := by
  have mean : ((error.bind (equationWith z)).ex fun e => e.elim 0 1) = (p + p') / 2 := by
    rw [Law.ex_bind, ex_error, right, wrong]
    simp only [equationWith, Law.ex_map, Option.map_some, Option.map_none, Option.elim_some, Option.elim_none,
      Pi.one_apply, Law.ex_const]
    ring
  have overflow := pr_overflow_le (mean ▸ room)
  have rival := gallager (z := z) (m := m) right wrong lt few
  rw [collect, Law.pr_map, ← sub_sub_cancel 1 (Law.pr _ _), ← Law.pr_not]
  refine le_trans (by linarith) (sub_le_sub_left ((Law.pr_le_add _ fun e bad => ?_).trans (add_le_add rival overflow)) 1)
  refine or_iff_not_imp_right.2 fun fits => ?_
  replace fits : ((List.ofFn e).filterMap id).length ≤ cap := by
    rw [← sum_filterMap_id, not_le] at fits
    simpa [Pi.one_def] using fits.le
  push Not at bad
  obtain ⟨z', mem, ne, le⟩ := bad
  refine ⟨z', mem_erase.2 ⟨ne, mem⟩, ?_⟩
  rw [← sum_filterMap_id, ← sum_padded (by simp [favours]) _ fits]
  simp only [favours, sum_sub_distrib, sum_boole, sub_nonneg]
  exact_mod_cast le

/-- **Recovering a vector** from coins. The coin of an equation has the probability p' if `z` satisfies it, and p if not. -/
theorem reading_from_coins {toss : Equation d → Law Bool}
    (coins : ∀ e, (toss e).pr (· = true) = if z ⬝ᵥ e.1 = e.2 then p' else p) (lt : p < p') (few : #Z ≤ 2 ^ b)
    (room : 1.01 * (m * ((p + p') / 2)) + 2 ^ 20 ≤ cap) :
    1 - exp (0.13863 * b - m * info p p' / 12) - 1e-9 ≤
      (collect (headsOnly toss) m cap).pr fun e => ∀ z' ∈ Z, z' ≠ z → agreement e z' < agreement e z := by
  let error : Law (Option F2) := (unif F2).bind fun e => (toss (0, e)).map fun heads => if heads then some e else none
  have alike (r e) : toss (r, z ⬝ᵥ r + e) = toss (0, e) := Law.ext' fun φ => by
    rw [ex_toss, ex_toss (toss _), coins, coins]
    simp [eq_comm]
  have same : headsOnly toss = error.bind (equationWith z) := Law.ext' fun φ => by
    simp only [headsOnly, error, equationWith, Law.ex_bind, Law.ex_map, ex_unif_pair, Law.ex_comm _ (unif (Str d))]
    refine Law.ex_congr _ fun r => ?_
    rw [← ex_unif_comp (law_add_left (z ⬝ᵥ r))]
    refine Law.ex_congr _ fun e => ?_
    rw [alike]
    exact Law.ex_congr _ fun heads => by cases heads <;> rfl
  have mass (e) : error.mass (some e) = (toss (0, e)).pr (· = true) / 2 := by
    rw [Law.mass, Law.pr_eq]
    simp only [error, Law.ex_bind, Law.ex_map, ex_toss, ex_unif_F2]
    obtain rfl | rfl : e = 0 ∨ e = 1 := by revert e; decide
    all_goals simp
  rw [same]
  exact reading (by simp [mass, coins]) (by simp [mass, coins]) lt few room

end ConstantNoise
