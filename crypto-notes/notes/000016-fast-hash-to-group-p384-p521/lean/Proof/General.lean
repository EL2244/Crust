import Proof.Instances
import Proof.Hasse

/-! # The bounds on every curve, with Hasse's bound put in -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

private theorem sq_div_le : ((trace C : ℝ) / C.p) ^ 2 ≤ 4 / C.p := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have : (trace C : ℝ) ^ 2 ≤ 4 * C.p := by exact_mod_cast trace_sq_le C
  rw [div_pow, div_le_div_iff₀ (by positivity) hp]; nlinarith

namespace Consts
variable (k : Consts C)

/-- P0 is the image of (0, 0). -/
theorem isP0_iff_eq_mapMixed {P : C.Point} (h : P ≠ 0) : k.IsP0 P ↔ P = k.mapMixed (0, 0) := by
  have g0 : k.good 0 := (k.good_iff 0).2 (by simpa using k.isSquare_g_x0)
  rw [mapMixed, mix, add_zero, add_zero, eq_comm, k.key_good_even h g0 not_odd_zero, ← k.direct_iff, IsP0]
  simp [not_odd_zero, eq_comm]

/-- P0 has (3p - 1) / 2 + 2τ preimages. -/
theorem fibre_isP0 {P : C.Point} (h : P ≠ 0) (hB : k.IsP0 P) :
    2 * (fibre k.mapMixed P : ℤ) = 3 * C.p - 1 + 4 * trace C := by
  have e : k.eta / (k.x1 - k.x0) = 1 := by rw [x1, add_sub_cancel_left, div_self k.eta_ne_zero]
  have := k.bad_eq; have := C.p_mod_four
  simp only [fibre_mapMixed, k.fibre_mapCore h, direct, other, hB.1, hB.2, sub_self, zero_div, e, IsSquare.one, if_true]
  omega

/-- The distance from uniform is at most |τ| / (2p) + 8 / p. -/
theorem tv_mapMixed_le : tv k.mapMixed ≤ |(trace C : ℝ)| / (2 * C.p) + 8 / C.p := by
  have := k.tv_mapCore_le
  have := sq_div_le (C := C)
  rw [tv_mapMixed, show (8 : ℝ) / C.p = 4 / C.p + 4 / C.p by ring]; linarith

/-- Every point but O and P0 has probability (1 ± (|τ| + 13) / p) / n. -/
theorem abs_relative_le {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    |(fibre k.mapMixed P : ℝ) * C.n / C.p ^ 2 - 1| ≤ (|(trace C : ℝ)| + 13) / C.p := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have e1 : (fibre k.mapCore P : ℝ) * C.n / C.p ^ 2 - 1
      = C.n * (((fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n) / C.p ^ 2) := by field_simp
  rw [fibre_mapMixed, e1, abs_mul, abs_of_pos hn, abs_div, abs_of_pos (a := (C.p : ℝ) ^ 2) (by positivity)]
  have := k.abs_fibre_sub_le h hB
  refine le_trans (by gcongr) (k.n_mul_le.trans ?_)
  have := sq_div_le (C := C)
  rw [show (|(trace C : ℝ)| + 13) / C.p = |(trace C : ℝ)| / C.p + 2 * (4 / C.p) + 5 / C.p by ring]; linarith

end Consts

end HashToGroup.Proof
