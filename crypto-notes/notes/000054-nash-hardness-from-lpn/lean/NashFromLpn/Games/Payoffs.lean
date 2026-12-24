import NashFromLpn.Games.FixedPoints
import NashFromLpn.Games.Imitation

/-!
# From a network to a game

A strategy names a node and says "on" or "off". The row player is paid mainly for avoiding the node that the column player names,
so in an equilibrium all nodes are about equally likely. The probability of "on" at a node, suitably scaled, then serves as its
value. A small bonus makes "on" the better choice if the form of the node is above 1/2, and the worse one if it is below. The
idea is that of Daskalakis, Goldberg and Papadimitriou and of Chen, Deng and Teng, who spread the players over the nodes by
matching pennies. We use an imitation game, so that there is only one mixed strategy to analyze.

All errors are powers of one inverse-polynomial number `τ`. Values are rounded by `τ`, the probabilities of the nodes differ by
about `τ ^ 2`, the bonus has the scale `τ ^ 3`, replies are best up to `τ ^ 4`, and the equilibrium has the error `τ ^ 5`.
-/

noncomputable section
namespace NashFromLpn.Network
open Imitation

variable {V : Type} [Fintype V] (net : Network V)

/-! ## The payoffs -/

/-- The inverse of `τ`. -/
def scale : ℕ := 5 * Fintype.card V * (∑ v, (net v).norm + 1)

def τ : ℚ := 1 / net.scale

/-- The probability that `y` names the node `v`. -/
def mass (y : V × Bool → ℚ) (v : V) : ℚ := y (v, true) + y (v, false)

/-- The values of the nodes that `y` stands for, before rounding. -/
def values (y : V × Bool → ℚ) (v : V) : ℚ := Fintype.card V * y (v, true)

/-- The same values, with those near 0 or 1 rounded. -/
def state (y : V × Bool → ℚ) (v : V) : ℚ :=
  if values y v ≤ net.τ then 0 else if 1 - net.τ ≤ values y v then 1 else values y v

/-- What "on" earns more than "off" at the node `v`. -/
def bonus (y : V × Bool → ℚ) (v : V) : ℚ := net.τ ^ 3 * ((net v).eval (values y) - 1 / 2)

/-- What the row player earns with the strategy `r` against `y`. -/
def payoff (y : V × Bool → ℚ) (r : V × Bool) : ℚ := 3 / 4 - mass y r.1 / 2 + if r.2 then net.bonus y r.1 else 0

open Classical in
/-- The pure strategy `s`, as a list of probabilities. -/
def always (s : V × Bool) : V × Bool → ℚ := fun s' => if s' = s then 1 else 0

/-- The row player's payoffs against pure strategies. -/
def matrix (r s : V × Bool) : ℚ := net.payoff (always s) r

/-- The payoff is affine in `y`, so it is the expected value of the matrix. -/
theorem sum_matrix_mul {y : V × Bool → ℚ} (total : ∑ s, y s = 1) (r : V × Bool) : ∑ s, net.matrix r s * y s = net.payoff y r := by
  obtain ⟨v, b⟩ := r
  have mean (s' : V × Bool) : ∑ s, always s s' * y s = y s' := by classical simp [always]
  have form : ∑ s, (net v).eval (values (always s)) * y s = (net v).eval (values y) := by
    simp only [Form.sum_eval_mul _ _ total, values, mul_assoc, ← Finset.mul_sum, mean]
    rfl
  have named : ∑ s, mass (always s) v / 2 * y s = mass y v / 2 := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, mass, add_mul, Finset.sum_add_distrib, mean]
  cases b <;>
    simp [matrix, payoff, bonus, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, total, form, named]

variable [Nonempty V]

/-! ## The scales -/

theorem scale_pos : 0 < net.scale := Nat.mul_pos (Nat.mul_pos (by decide) Fintype.card_pos) (Nat.succ_pos _)

theorem τ_pos : 0 < net.τ := one_div_pos.2 (Nat.cast_pos.2 net.scale_pos)

/-- The number `τ` is small compared with the number of nodes times the size of the forms. -/
theorem mul_τ_le {c : ℕ} (h : c ≤ Fintype.card V * (∑ v, (net v).norm + 1)) : c * net.τ ≤ 1 / 5 := by
  rw [τ, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 net.scale_pos) (by norm_num)]
  exact_mod_cast show c * 5 ≤ 1 * net.scale by rw [scale, mul_assoc]; omega

theorem card_mul_τ_le : Fintype.card V * net.τ ≤ 1 / 5 := net.mul_τ_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem τ_le : net.τ ≤ 1 / 5 := by
  simpa only [Nat.cast_one, one_mul] using net.mul_τ_le (c := 1) (Nat.mul_pos Fintype.card_pos (Nat.succ_pos _))

omit [Nonempty V] in
theorem norm_le (v : V) : (net v).norm ≤ ∑ v, (net v).norm + 1 :=
  Nat.le_succ_of_le (Finset.single_le_sum (f := fun v => (net v).norm) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

theorem τ_pow_succ_le (k : ℕ) : net.τ ^ (k + 1) ≤ net.τ ^ k / 5 := by
  rw [pow_succ, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left net.τ_le (pow_pos net.τ_pos k).le

theorem abs_bonus_le {y : V × Bool → ℚ} (bounded : ∀ s, |y s| ≤ 1) (v : V) : |net.bonus y v| ≤ net.τ ^ 2 := by
  have form : |(net v).eval (values y)| ≤ (net v).norm * Fintype.card V :=
    (net v).abs_eval_le (Nat.one_le_cast.2 Fintype.card_pos) fun u => by
      rw [values, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (bounded _)
  have small := net.mul_τ_le (Nat.mul_le_mul_left (Fintype.card V) (net.norm_le v))
  have pos := net.τ_pos
  rw [Nat.cast_mul] at small
  rw [abs_le] at form
  calc |net.bonus y v| = net.τ ^ 3 * |(net v).eval (values y) - 1 / 2| := by rw [bonus, abs_mul, abs_of_pos (pow_pos pos 3)]
    _ ≤ net.τ ^ 3 * ((net v).norm * Fintype.card V + 1 / 2) :=
      mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (pow_pos pos 3).le
    _ = net.τ ^ 2 * (Fintype.card V * (net v).norm * net.τ + net.τ / 2) := by ring
    _ ≤ net.τ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [net.τ_le])

theorem matrix_between (r s : V × Bool) : net.matrix r s ∈ Set.Icc 0 1 := by
  have bonus := abs_le.1 (net.abs_bonus_le (y := always s) (fun _ => by unfold always; split_ifs <;> simp) r.1)
  have named : 0 ≤ mass (always s) r.1 ∧ mass (always s) r.1 ≤ 1 := by grind [mass, always]
  have small : net.τ ^ 2 ≤ 1 / 4 := by linarith [net.τ_pow_succ_le 1, net.τ_le]
  unfold matrix payoff
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- The imitation game of the network. Its strategies are numbered by `φ`. -/
def game {m : ℕ} (φ : V × Bool ≃ Fin m) : Game := Imitation.game net.matrix net.matrix_between φ

/-! ## Its equilibria -/

variable {net} {y : V × Bool → ℚ} (h : BestReplyToItself net.matrix (net.τ ^ 4) y)
include h

omit [Nonempty V] in
/-- A strategy that is clearly beaten is hardly played. -/
theorem rare_of_beaten (r r' : V × Bool) (beaten : net.payoff y r + net.τ ^ 4 < net.payoff y r') : y r ≤ net.τ ^ 4 :=
  le_of_not_gt fun often => beaten.not_ge (by simpa only [net.sum_matrix_mul h.mixed.2] using h.best r r' often)

/-- No node is much more likely than another, or else the row player would avoid it. -/
theorem mass_le (v u : V) : mass y v ≤ mass y u + 4 * net.τ ^ 2 := by
  by_contra! crowded
  have bonus := abs_le.1 <| net.abs_bonus_le (y := y) (v := v) fun s =>
    (abs_of_nonneg (h.mixed.1 s)).trans_le (mem_Icc_of_mem_stdSimplex h.mixed s).2
  have finer : net.τ ^ 4 ≤ net.τ ^ 2 := by linarith [net.τ_pow_succ_le 2, net.τ_pow_succ_le 3, sq_nonneg net.τ]
  have avoided (b : Bool) : y (v, b) ≤ net.τ ^ 4 := rare_of_beaten h _ (u, false) <| by
    cases b <;> simp only [payoff, Bool.false_eq_true, reduceIte] <;> linarith
  have : mass y v = y (v, true) + y (v, false) := rfl
  have : 0 ≤ mass y u := add_nonneg (h.mixed.1 _) (h.mixed.1 _)
  linarith [avoided true, avoided false]

/-- So all nodes are about equally likely, and the scaled probabilities of "on" and "off" add up to about 1. -/
theorem on_add_off (v : V) : |values y v + Fintype.card V * y (v, false) - 1| ≤ 4 / 5 * net.τ := by
  have total : ∑ u, mass y u = 1 := by simpa only [Fintype.sum_prod_type, Fintype.sum_bool, mass] using h.mixed.2
  have above := Finset.sum_le_sum (s := .univ) fun u _ => mass_le h v u
  have below := Finset.sum_le_sum (s := .univ) fun u _ => mass_le h u v
  simp only [Finset.sum_add_distrib, total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at above below
  have := mul_le_mul_of_nonneg_right net.card_mul_τ_le net.τ_pos.le
  rw [values, ← mul_add, ← mass]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Rounding moves each value by at most `τ`, and so each form by at most 1/5. -/
theorem rounding_error (v : V) : |(net v).eval (net.state y) - (net v).eval (values y)| ≤ 1 / 5 := by
  refine ((net v).abs_eval_sub_le net.τ_pos.le fun u => ?_).trans
    (net.mul_τ_le ((net.norm_le v).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))
  have sum := abs_le.1 (on_add_off h u)
  have on : 0 ≤ values y u := mul_nonneg (Nat.cast_nonneg _) (h.mixed.1 _)
  have off : 0 ≤ Fintype.card V * y (u, false) := mul_nonneg (Nat.cast_nonneg _) (h.mixed.1 _)
  unfold state
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A choice that the bonus clearly speaks against is so rare that it is rounded away. -/
theorem rounded_away (v : V) (b : Bool) {gap : ℚ} (wide : 3 / 10 ≤ gap)
    (worse : net.payoff y (v, b) + net.τ ^ 3 * gap = net.payoff y (v, !b)) : Fintype.card V * y (v, b) ≤ net.τ / 5 := by
  have pos := pow_pos net.τ_pos 3
  have rare := rare_of_beaten h (v, b) (v, !b) (by linarith [mul_le_mul_of_nonneg_left wide pos.le, net.τ_pow_succ_le 3])
  linarith [mul_le_mul_of_nonneg_left rare (Fintype.card V).cast_nonneg, mul_le_mul_of_nonneg_right net.card_mul_τ_le pos.le,
    net.τ_pow_succ_le 1, net.τ_pow_succ_le 2]

/-- The rounded values are a stable state, because the bonus decides between "on" and "off". -/
theorem state_stable : net.IsStable (net.state y) where
  between v := by
    have := net.τ_pos
    unfold state
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  on v high := by
    have gap : 3 / 10 ≤ (net v).eval (values y) - 1 / 2 := by linarith [abs_le.1 (rounding_error h v)]
    have off := rounded_away h v false gap (by simp [payoff, bonus])
    have sum := abs_le.1 (on_add_off h v)
    rw [state, ite_eq_right (by linarith [net.τ_le]), ite_eq_left (by linarith)]
  off v low := by
    have gap : 3 / 10 ≤ 1 / 2 - (net v).eval (values y) := by linarith [abs_le.1 (rounding_error h v)]
    have on : values y v ≤ net.τ / 5 := rounded_away h v true gap (by simp [payoff, bonus]; ring)
    exact ite_eq_left (by linarith [net.τ_pos])

omit h in
/-- **An approximate equilibrium gives a stable state.** -/
theorem stable_of_equilibrium {m : ℕ} {φ : V × Bool ≃ Fin m} {σ : (net.game φ).Profile}
    (equilibrium : (net.game φ).IsEquilibrium (1 / ((net.scale ^ 5 : ℕ) + 1)) σ) :
    net.IsStable (net.state fun s => σ.y (φ s)) := by
  refine state_stable (bestReplyToItself (m := m) (x := σ.x) (y := σ.y) equilibrium ?_)
  have strategies : m = Fintype.card V * 2 := by simpa using (Fintype.card_congr φ).symm
  have precision : 1 / ((net.scale ^ 5 : ℕ) + 1 : ℚ) ≤ net.τ ^ 5 := by
    rw [τ, one_div_pow, Nat.cast_pow]
    exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.2 net.scale_pos) 5) (by linarith)
  refine (mul_le_mul_of_nonneg_left precision (by positivity)).trans ?_
  rw [strategies, Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right net.card_mul_τ_le (pow_pos net.τ_pos 4).le, pow_pos net.τ_pos 4]

end NashFromLpn.Network
