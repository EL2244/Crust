import Shared.LinearAlgebra.Positivity

/-!
# The parameters

Section 4.2. The case `ε > 1 / 30` of the main theorem is trivial, and is left out here.
-/

noncomputable section
namespace BackdooredHashes

/-- The number `n = q + ⌈log₂ (1 / ε)⌉` and the error `ε`, on which the simulator depends. -/
structure Parameters where
  n : ℕ
  ε : ℝ
  n_pos : 0 < n
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 30

namespace Parameters
variable (P : Parameters)

/-- The erasure probability. -/
def η : ℝ := P.ε / P.n

/-- The threshold above which a bit counts as predictable. -/
def θ : ℝ := 4 * P.η ^ 3

/-- The number of positions that the simulator may fix. -/
def T : ℕ := ⌊(P.n : ℝ) ^ 6 / P.ε ^ 4⌋₊

theorem one_le_n : (1 : ℝ) ≤ P.n := by exact_mod_cast P.n_pos

positivity_lemma n_pos ε_pos

theorem n_mul_η : P.n * P.η = P.ε := mul_div_cancel₀ _ (by positivity)

theorem η_pos : 0 < P.η := by rw [η]; positivity

theorem θ_pos : 0 < P.θ := by rw [θ, η]; positivity

positivity_lemma η_pos θ_pos

theorem η_nonneg : 0 ≤ P.η := P.η_pos.le

theorem η_le_ε : P.η ≤ P.ε := div_le_self P.ε_pos.le P.one_le_n

theorem η_le : P.η ≤ 1 / 30 := P.η_le_ε.trans P.ε_le

theorem η_le_one : P.η ≤ 1 := by linarith [P.η_le]

theorem mul_η_le {s : ℕ} (h : s ≤ P.n) : s * P.η ≤ P.ε :=
  P.n_mul_η ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) P.η_nonneg

/-- Up to `n` positions are unlikely to contain an erasure. -/
theorem one_sub_ε_le {s : ℕ} (h : s ≤ P.n) : 1 - P.ε ≤ (1 - P.η) ^ s := by
  linarith [P.mul_η_le h, one_add_mul_sub_le_pow (a := 1 - P.η) (by linarith [P.η_le]) s]

/-! ## Two constants of the analysis -/

/-- Replacing a bit with bias `t` by a uniform one will cost `t² / c`, and the analysis as a whole pays `c / 4` for
that. -/
def c : ℝ := 20 * P.ε

theorem c_pos : 0 < P.c := by rw [c]; positivity

theorem c_le_one : P.c ≤ 1 := by rw [c]; linarith [P.ε_le]

/-- The factor by which our martingales may grow at each position that the distinguisher has read. -/
def g : ℝ := 1 + 4 * P.η

theorem one_le_g : 1 ≤ P.g := by rw [g]; linarith [P.η_pos]

theorem one_le_g_pow (s : ℕ) : 1 ≤ P.g ^ s := one_le_pow₀ P.one_le_g

theorem g_pos : 0 < P.g := one_pos.trans_le P.one_le_g

positivity_lemma c_pos g_pos

/-- The factor `g` makes up for an erasure that does not happen, with `2 η` to spare. -/
theorem mul_le_g_mul {x y : ℝ} (h0 : 0 ≤ x) (h : (1 - P.η) * x ≤ y) : (1 + 2 * P.η) * x ≤ P.g * y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h P.g_pos.le)
  rw [g]
  linarith [mul_nonneg (mul_nonneg h0 P.η_nonneg) (show 0 ≤ 1 - 4 * P.η by linarith [P.η_le])]

theorem le_g_mul {x y : ℝ} (h0 : 0 ≤ x) (h : (1 - P.η) * x ≤ y) : x ≤ P.g * y := by
  linarith [P.mul_le_g_mul h0 h, mul_nonneg P.η_nonneg h0]

theorem g_pow_le {s : ℕ} (h : s ≤ P.n) : P.g ^ s ≤ 7 / 6 := calc
  P.g ^ s ≤ Real.exp (4 * P.η) ^ s := by gcongr; exact (add_comm _ _).trans_le (Real.add_one_le_exp _)
  _ ≤ Real.exp (1 / 7) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith [P.mul_η_le h, P.ε_le]
  _ ≤ 7 / 6 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)

end Parameters
end BackdooredHashes
