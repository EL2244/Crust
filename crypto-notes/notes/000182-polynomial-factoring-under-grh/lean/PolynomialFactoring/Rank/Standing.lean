import PolynomialFactoring.Statements
import PolynomialFactoring.Background.LogLog
import PolynomialFactoring.Rank.OneClass
import PolynomialFactoring.Rank.Rank

/-!
# Choosing the constants

Suppose that a wide closed configuration has a class of two or more points. If the class is bounded, Lemma 8.3 applies.
Otherwise the configuration on that class satisfies the standing assumption, and is a deep coloring.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset Filter Coloring

theorem Coloring.exists_generic_point {Ω : Type} [Fintype Ω] (M : Coloring Ω) : ∃ a : Ω, M.rank a = 1 :=
  (M.exists_lt_rk () (k := 0) (S := univ) (by simpa [size] using M.slack_pow_lt_size 1)).imp fun a h =>
    le_antisymm (M.rk_point_le a ()) h.2

theorem rounds_le {Ω : Type} [Fintype Ω] (two : 2 ≤ Fintype.card Ω) : rounds Ω ≤ loglog (Fintype.card Ω) + 12 := by
  have ceil (m : ℕ) (h : 1 ≤ m) : Nat.clog 2 m ≤ Real.logb 2 m + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))).le
  have pos := Nat.clog_pos Nat.one_lt_two two
  have one := one_le_logb two
  have := Real.logb_le_logb_of_le (y := 2 * Real.logb 2 (Fintype.card Ω)) one_lt_two (Nat.cast_pos.2 pos)
    (by linarith [ceil (Fintype.card Ω) (by omega)])
  rw [Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two] at this
  rw [rounds, loglog]
  push_cast
  linarith [ceil _ pos]

/-- On many points, the slack is large and `log log n` is less than any power of `n`. -/
theorem eventually_room {η A : ℝ} (pos : 0 < η) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 1000 ≤ (n : ℝ) ^ (1 / 1000000 : ℝ) ∧ A * (loglog n + 1) ≤ (n : ℝ) ^ η := by
  have grows {e : ℝ} (h : 0 < e) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ e :=
    ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [grows (show (0 : ℝ) < 1 / 1000000 by norm_num) 1000, grows (half_pos pos) 1,
    grows (half_pos pos) (A * ((η / 2)⁻¹ + 1)), eventually_ge_atTop 2] with n slack one large two
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have log : loglog n ≤ (η / 2)⁻¹ * (n : ℝ) ^ (η / 2) := by
    refine (Real.logb_two_le_self (zero_le_one.trans (one_le_logb two))).trans ?_
    rw [le_inv_mul_iff₀ (half_pos pos), ← Real.logb_rpow_eq_mul_logb_of_pos n0]
    exact Real.logb_two_le_self (by linarith)
  refine ⟨slack, ?_⟩
  rw [← add_halves η, Real.rpow_add n0]
  nlinarith

/-- A class of points of a closed configuration satisfies the standing assumption to the depth `d`, if the points to be
fixed fit the width and their number is less than a small power of the size of the class. -/
theorem Configuration.IsUnsplit.staysRegular {Ω P : Type} [Fintype Ω] [Fintype P] {w d : ℕ} {X : Configuration Ω w}
    {e : P → Ω} (unsplit : X.IsUnsplit e) (closed : X.IsClosed (pointLoss / 2))
    (fits : 3 * ((d + 1) * shortLength + shortLength) ≤ w)
    (few : (((d + 1) * shortLength : ℕ) + 1 : ℝ) ≤ size P ^ (pointLoss / 2)) : (X.on e).StaysRegular d := by
  have pos := shortLength_pos
  have := unsplit.nontrivial
  have small : pointLoss < 1 := by
    have : (shortLength : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pos)
    unfold pointLoss
    linarith
  have one : 1 < size P := Nat.one_lt_cast.2 Fintype.one_lt_card
  have P0 : 0 < size P := one_pos.trans one
  have le : size P ≤ Fintype.card Ω := Nat.cast_le.2 (Fintype.card_le_of_injective e unsplit.injective)
  refine (unsplit.isCoherent (by omega)).staysRegular (unsplit.named_eq_empty (by omega))
    (Real.rpow_pos_of_pos (P0.trans_le le) _) ?_ (fun F _ => closed.fixing unsplit.toIsPart F (by omega)) ?_ le_rfl
  · rw [← Real.rpow_add (P0.trans_le le)]
    exact (le.trans (Real.rpow_one _).ge).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one.trans_le le) (by linarith))
  · calc _ ≤ size P ^ (pointLoss / 2) * size P ^ (1 : ℝ) := by rw [Real.rpow_one]; gcongr
      _ = pointSlack P * size P ^ (1 - pointLoss / 2) := by
        rw [pointSlack_eq, ← Real.rpow_add P0, ← Real.rpow_add P0]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow P0.le le (by linarith))
        (Real.rpow_nonneg (Real.rpow_nonneg P0.le _) _)

/-- It is enough to bound the depth of a coloring. -/
theorem neverStuck_of_depth_lt (c : ℕ) (shallow : ∀ (Ω : Type) [Fintype Ω] (M : Coloring Ω), M.depth < c * rounds Ω) :
    NeverStuck := by
  have pos : 0 < pointLoss / 2 := half_pos pointLoss_pos
  -- At most `A * rounds` points are ever fixed.
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ r, 1 ≤ r → (c * r + 1) * shortLength + 1 ≤ A * r :=
    ⟨(c + 1) * shortLength + 1, fun r h => by nlinarith [Nat.mul_le_mul_left shortLength h]⟩
  obtain ⟨n₁, room⟩ := eventually_atTop.1 (eventually_room (A := A * 12) pos (by positivity))
  have three := loglog_pos le_rfl
  refine ⟨_, pos, (3 * (A + n₁ + shortLength) : ℕ) * (1 + 12 / loglog 3), ?_⟩
  rintro _ w hn wide Ω _ X rfl closed
  by_contra stuck
  obtain ⟨P, _, e, unsplit⟩ := X.exists_isUnsplit stuck
  have two : 2 ≤ Fintype.card P := have := unsplit.nontrivial; Fintype.one_lt_card
  have fewer : Fintype.card P ≤ Fintype.card Ω := Fintype.card_le_of_injective e unsplit.injective
  have ten := ten_le_rounds (Ω := P)
  have few := hA (rounds P) (by omega)
  have fits : 3 * (A * rounds P + n₁ + shortLength) ≤ w := by
    refine le_trans (b := 3 * (A + n₁ + shortLength) * rounds P) (by nlinarith)
      (Nat.cast_le (α := ℝ).1 (le_trans ?_ wide))
    rw [Nat.cast_mul, mul_assoc, add_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left (loglog_le_loglog (by omega) hn) (div_pos (by norm_num : (0 : ℝ) < 12) three).le
    rw [div_mul_cancel₀ _ three.ne'] at this
    linarith [rounds_le two, loglog_le_loglog two fewer]
  obtain ⟨slack, room⟩ := room (Fintype.card P) (by have := unsplit.width_lt closed; omega)
  have count : (((c * rounds P + 1) * shortLength : ℕ) + 1 : ℝ) ≤ size P ^ (pointLoss / 2) := by
    refine le_trans (b := (A : ℝ) * rounds P) (by exact_mod_cast few) (le_trans ?_ room)
    rw [mul_assoc]
    have : 0 ≤ loglog (Fintype.card P) := Real.logb_nonneg one_lt_two (one_le_logb two)
    exact mul_le_mul_of_nonneg_left (by linarith [rounds_le two]) (Nat.cast_nonneg _)
  exact (shallow P ⟨X.on e, c * rounds P, unsplit.staysRegular closed (by omega) count, slack⟩).false

end PolynomialFactoring
