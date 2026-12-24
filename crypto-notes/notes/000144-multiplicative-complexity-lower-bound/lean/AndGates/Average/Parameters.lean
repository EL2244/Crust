import AndGates.Average.Linear
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.HammingBall

/-!
# The choice of parameters

The conditions of Theorem 5.3 can be met with `1.065 n` gates for all large `n`, and with `1.046 n` gates for `n = 2 ^ 20`.

The paper lets its constant `β` be small enough. Here all sizes are fixed multiples of `τ`, in nearly the paper's
proportions: `s` is about `n / 14`, and `χ` is ten thousand times smaller. The degrees of the fields are made odd, since
these are the fields that we construct in polynomial time.
-/

namespace AndGates

open Complexity Filter

namespace Parameters

/-- There are more than `2 ^ (4.83 s)` ways to choose `s` things out of `11 s`, because `11 H(1/11) > 4.834`. -/
theorem many_sets : ∀ᶠ s : ℕ in atTop, ∀ M E : ℕ, 11 * s ≤ M → 100 * E ≤ 483 * s → (s + 1) * 2 ^ E ≤ M.choose s := by
  have entropy : 4.834 ≤ 11 * binaryEntropy (1 / 11) := by numerical
  have large : ∀ᶠ s : ℕ in atTop, ((s : ℝ) + 1) * 2 ^ (4.83 * s : ℝ) ≤ 2 ^ (4.834 * s : ℝ) / (11 * s + 1) := by growth
  filter_upwards [large, eventually_gt_atTop 0] with s large pos M E hM hE
  refine le_trans (Nat.cast_le (α := ℝ).1 ?_) (Nat.choose_le_choose s hM)
  refine le_trans ?_ (two_rpow_binaryEntropy_div_le_choose (by omega))
  have ratio : (s : ℝ) / (11 * s) = 1 / 11 := by field_simp
  have hE : (100 * E : ℝ) ≤ 483 * s := by exact_mod_cast hE
  push_cast
  refine le_trans ?_ (large.trans ?_)
  · rw [← Real.rpow_natCast]
    gcongr <;> linarith
  · rw [ratio, mul_right_comm]
    gcongr
    norm_num

/-- The correlation will be about `2 ^ (-τ)`. -/
def τ (n : ℕ) : ℕ := n / 1400300000

/-- The number of bits in the position of a symbol. -/
def χ (n : ℕ) : ℕ := 10000 * τ n + 1

/-- The length of each half of the key. -/
def m (n : ℕ) : ℕ := χ n + 2 * τ n

/-- The length of the rest of the input. -/
def q (n : ℕ) : ℕ := n - 2 * m n

/-- The number of field elements in a symbol. -/
def e : ℕ := 20021

theorem tendsto_τ : Tendsto τ atTop atTop := Nat.tendsto_div_const_atTop (by decide)

/-- The string `x` is a polynomial of constant degree. -/
theorem pieces_le (n : ℕ) (pos : 0 < τ n) : q n ⌈/⌉ χ n ≤ 300000 := by
  rw [ceilDiv_le_iff_le_mul (by rw [χ]; omega)]
  simp only [q, m, χ, τ] at pos ⊢
  omega

theorem admissible : ∀ᶠ n : ℕ in atTop,
    Admissible (q n) (m n) (χ n) e (100000000 * τ n) (2 * τ n) (τ n) ⌊(1.065 * n : ℝ)⌋₊ := by
  have large : ∀ᶠ t : ℕ in atTop, 100000 ≤ t ∧ 10000000000 * t ≤ 2 ^ t := by growth
  have tendsto_s : Tendsto (fun n => 100000000 * τ n) atTop atTop := tendsto_atTop_mono (fun n => by omega) tendsto_τ
  filter_upwards [tendsto_τ.eventually large, tendsto_s.eventually many_sets] with n ⟨large, exponential⟩ many_sets
  have below : n ≤ ⌊(1.065 * n : ℝ)⌋₊ := Nat.le_floor (by linarith [n.cast_nonneg (α := ℝ)])
  have above : 1000 * ⌊(1.065 * n : ℝ)⌋₊ ≤ 1065 * n := Nat.cast_le (α := ℝ).1 <| by
    push_cast
    linarith [Nat.floor_le (a := (1.065 * n : ℝ)) (by positivity)]
  have pieces := pieces_le n (by omega)
  obtain ⟨_, _, _, _, _⟩ : τ n = n / 1400300000 ∧ χ n = 10000 * τ n + 1 ∧ m n = χ n + 2 * τ n ∧ q n = n - 2 * m n ∧
    eta (χ n) (τ n) = 2 * (χ n + τ n) + 1 := ⟨by rw [τ], by rw [χ], by rw [m], by rw [q], by rw [eta]⟩
  have quotient : (χ n + 100000000 * τ n + eta (χ n) (τ n) + 2) ⌈/⌉ (χ n - 2 * τ n) ≤ 10010 :=
    (ceilDiv_le_iff_le_mul (by omega)).2 (by omega)
  have := Nat.mul_le_mul_left (2 * τ n) quotient
  rw [e]
  exact {
    gates := by omega
    slack := by omega
    room := by omega
    seed := calc q n * 2 ^ (χ n + τ n + 1) = 2 * q n * 2 ^ (χ n + τ n) := by ring
      _ ≤ 2 ^ τ n * 2 ^ (χ n + τ n) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ m n := by rw [m]; ring
    list := by rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (by omega)
    rank := by omega
    count := many_sets _ _ (by omega) (by rw [xi]; omega) }

/-- The bound `6 · 2 ^ (-τ)` on the correlation is exponentially small. -/
theorem error_le : ∀ᶠ n : ℕ in atTop, 6 / 2 ^ τ n ≤ (2 : ℝ) ^ (-(1 / 10 ^ 10) * n : ℝ) := by
  filter_upwards [tendsto_τ.eventually (eventually_ge_atTop 10)] with n large
  have : (n : ℝ) + 3 * 10 ^ 10 ≤ 10 ^ 10 * τ n := by
    exact_mod_cast (by rw [τ] at large ⊢; omega : n + 3 * 10 ^ 10 ≤ 10 ^ 10 * τ n)
  calc (6 / 2 ^ τ n : ℝ) ≤ 2 ^ 3 / 2 ^ τ n := by gcongr; norm_num
    _ = 2 ^ ((3 : ℕ) - τ n : ℝ) := by rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ 2 ^ (-(1 / 10 ^ 10) * n : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

end Parameters

open Parameters in
/-- **The parameters for Theorem 5.1.** They are computed in polynomial time. For large `n` they are admissible for
`1.065 n` gates, and the three fields have odd degrees. -/
theorem exists_parameters : ∃ (q m χ e : ℕ → ℕ) (δ : ℝ), PolyTime q ∧ PolyTime m ∧ PolyTime χ ∧ PolyTime e ∧ 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, n = q n + 2 * m n ∧ Odd (m n) ∧ Odd (χ n) ∧ Odd (e n) ∧ (q n ⌈/⌉ χ n) ^ 2 < χ n ∧
      ∃ s γ τ, Admissible (q n) (m n) (χ n) (e n) s γ τ ⌊(1.065 * n : ℝ)⌋₊ ∧ 6 / 2 ^ τ ≤ (2 : ℝ) ^ (-δ * n) := by
  refine ⟨q, m, χ, fun _ => e, 1 / 10 ^ 10, by polytime, by polytime, by polytime, by polytime, by positivity, ?_⟩
  filter_upwards [admissible, error_le, tendsto_τ.eventually (eventually_ge_atTop 10000000)] with n admissible error large
  refine ⟨?_, ?_, ?_, by decide, (Nat.pow_le_pow_left (pieces_le n (by omega)) 2).trans_lt ?_, _, _, _, admissible, error⟩
  all_goals
    simp only [Nat.odd_iff, q, m, χ, τ] at large ⊢
    omega

/-- **The parameters of Remark 5.4** are admissible. -/
theorem example_admissible : Admissible (2 ^ 20 - 2 * 1340) 1340 1276 114 61974 60 43 ⌈(1.046 * 2 ^ 20 : ℝ)⌉₊ := by
  rw [show ⌈(1.046 * 2 ^ 20 : ℝ)⌉₊ = 1096811 by rw [Nat.ceil_eq_iff] <;> norm_num]
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide, ?_⟩
  have sets (M E : ℕ) (hM : M = 838458) (hE : E = 317848) : (61974 + 1) * 2 ^ E ≤ M.choose 61974 := by
    refine Nat.cast_le.1 (le_trans ?_ (two_rpow_binaryEntropy_div_le_choose (by omega)))
    push_cast
    rw [hM, hE]
    numerical
  exact sets _ _ (by decide) (by decide)

end AndGates
