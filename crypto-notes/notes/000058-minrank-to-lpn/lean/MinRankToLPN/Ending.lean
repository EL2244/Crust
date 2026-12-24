import MinRankToLPN.Ending.Reduction
import Shared.Cryptography.OneWay.Losses

/-!
# From sparse noise to LPN (Section 12.5)

The garbled circuit gives uniform equations whose noise lies in a small subspace at most positions. We enlarge that subspace to a
hyperplane, whose linear form joins the secret, and then make the remaining errors independent. (The paper reaches its hyperplane by
deleting coordinates.) One proof serves every field.

* `Ending.Blocks`: each position is a block of equations.
* `Ending.Flooding`: random helper positions absorb the small subspace.
* `Conventions.Mixing`: keep one random combination of the equations in each block.
* `Conventions.Estimation`: after that, the reduction may guess among polynomially many choices.
* `Ending.Errors`: guess the hyperplane and the number of errors, and shuffle.
* `Ending.Coordinates`: write the result as LPN.

`Ending.near_fieldLPN` puts these steps together. This file only chooses its sizes.
-/

noncomputable section
namespace MinRankToLPN
open PlainMinRank

/-- From the advantage `ε ^ 2`, the bound of `Ending.near_fieldLPN` gives a polynomial multiple of `ε`. -/
theorem Ending.loss_le {q : ℕ} {ε n D x : ℝ} (large : 9 ≤ q) (pos : 0 < ε) (small : 1 / 2 ^ q ≤ ε) (tiny : 1 / 2 ^ q ≤ ε ^ 2)
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hx : x ≤ ε) :
    2 * 2 * (n * (D + 1) * (3 * (ε ^ 2 + D / 2 ^ q))) ≤ (7 * (n * D * ε)) ^ 2 ∧
      D / 2 ^ q + x + 7 * (n * D * ε) ≤ n * D * q * ε := by
  rw [← mul_one_div D]
  constructor
  · calc _ ≤ 2 * 2 * (n * n * (D + D) * (3 * (D * ε ^ 2 + D * ε ^ 2))) := by
          gcongr 2 * 2 * (?_ * (D + ?_) * (3 * (?_ + D * ?_))) <;> exact le_mul_of_one_le_left (by positivity) ‹_›
      _ ≤ _ := by nlinarith [sq_nonneg (n * D * ε)]
  · calc _ = 1 * D * (1 / 2 ^ q) + 1 * 1 * x + 7 * (n * D * ε) := by ring
      _ ≤ 1 * D * ε + 1 * 1 * ε + 7 * (n * D * ε) := by gcongr
      _ ≤ n * D * ε + n * D * ε + 7 * (n * D * ε) := by gcongr
      _ = n * D * (9 : ℕ) * ε := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 large) (by positivity)) pos.le

/-- **Sparse noise can be made independent.** If uniform equations with sparse enough noise are pseudorandom, then so is LPN at the
rate `π`. The step loses a square root in the advantage. -/
theorem fieldLPN_of_randomEquations {l l' : Filter Scale} [Regime l] [Regime l'] (root : SquareRoot l l') {π : ℝ} (pos : 0 < π)
    (lt : π < 1) :
    ∃ η > 0, ∀ F κ δ μ ω : ℕ, ω + 10 ≤ μ → μ ≤ δ →
      (∀ᶠ s in l, ∀ K : BinaryField, K.degree ≤ s.q ^ F →
        HasRandomEquations K (s.q ^ δ) (s.q ^ μ) s.tests s.ε (s.q ^ κ) (s.q ^ ω) η) →
      ∀ᶠ s in l', ∀ K : BinaryField, K.degree ≤ s.q ^ F → ∀ k ≥ s.q ^ (κ + μ + 1), ∀ D ≤ s.q ^ δ,
        s.tests.Near s.ε (fieldLPN K k D π) (unif _) := by
  refine ⟨π / 16, by linarith, fun F κ δ μ ω wide long h => Regime.absorb (κ + μ + 1 + δ + 1) ?_⟩
  obtain ⟨c, hc⟩ := exists_nat_ge (8 / π ^ 2)
  filter_upwards [root.twice h, root.twice (Regime.small (l := l)), Regime.small (l := l'), Regime.pos l',
    Regime.large (l := l') (c + 12)]
  rintro ⟨𝒟, q, ε⟩ h tiny small εpos large K degree k unknowns D equations
  dsimp only at *
  have one : 1 ≤ q := by omega
  have : NeZero (q ^ δ) := ⟨(Nat.pow_pos one).ne'⟩
  have le {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right one h
  have block (a : ℕ) : (q + 2) * q ^ a ≤ q ^ (a + 2) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  -- A spare factor `q` pays for the constant `8 / π ^ 2`.
  have spare {a b : ℕ} (h : a < b) : ((q ^ a : ℕ) : ℝ) ≤ π ^ 2 / 8 * (q ^ b : ℕ) := by
    have rate : 8 ≤ q * π ^ 2 := (div_le_iff₀ (by positivity)).1 (hc.trans (Nat.cast_le.2 (by omega)))
    have step : ((q ^ a : ℕ) : ℝ) * q ≤ (q ^ b : ℕ) := by exact_mod_cast le h
    nlinarith [mul_le_mul_of_nonneg_left rate (q ^ a).cast_nonneg, mul_le_mul_of_nonneg_left step (sq_nonneg π)]
  have spare' {a b : ℕ} (h : a < b) : ((q ^ a : ℕ) : ℝ) ≤ π / 8 * (q ^ b : ℕ) :=
    (spare h).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  have length : (q ^ κ + 1) * q ^ (ω + 6) ≤ q ^ (κ + μ + 1) := by
    rw [add_right_comm κ, pow_add q (κ + 1)]
    exact Nat.mul_le_mul (Nat.pow_lt_pow_right (by omega) κ.lt_succ_self) (le (by omega))
  have tail : Real.exp (-(2 * (q ^ δ : ℕ) * (π / 2) ^ 2)) ≤ ε := by
    have := spare (a := 1) (b := δ) (by omega)
    rw [pow_one] at this
    exact (Cryptography.exp_neg_le_one_div_two_pow (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])).trans small
  obtain ⟨square, total⟩ := Ending.loss_le (by omega) εpos small tiny (Nat.one_le_cast.2 (Nat.one_le_pow (κ + μ + 1) q one))
    (Nat.one_le_cast.2 (Nat.one_le_pow δ q one)) tail
  refine (Ending.near_fieldLPN (q := q) (t := q ^ (ω + 3)) (h K degree) pos lt.le ((block _).trans (le (by omega)))
    (Nat.pow_pos one) ?_ ?_ (spare' (by omega)) length unknowns equations (by positivity)
    (by rw [Nat.cast_mul, Nat.cast_succ]; exact square)).mono (total.trans_eq (by push_cast; ring))
  · exact ((mul_comm _ _).trans_le (block _)).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  · exact (Nat.cast_le.2 (block ω)).trans ((spare' (by omega)).trans_eq (mul_comm _ _))

end MinRankToLPN
