import Proof.Stepanov.Poly

/-! # Counting arguments at which polynomials take square values -/
namespace HashToGroup.Proof.Stepanov
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem sum_chi_le (hp : p ≠ 2) {f : (ZMod p)[X]} {d : ℕ} (hf : ¬IsConstSq f) (hd : f.natDegree ≤ d) :
    ((∑ x, quadraticChar (ZMod p) (f.eval x) : ℤ) : ℝ) ≤ 6 * (d + 1) * √(p : ℝ) := by
  refine (le_abs_self _).trans ((abs_sum_chi_le hp hf).trans ?_)
  have : (f.natDegree : ℝ) ≤ d := by exact_mod_cast hd
  gcongr

theorem one_add_chi_nonneg (a : ZMod p) : 0 ≤ 1 + quadraticChar (ZMod p) a := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;> simp [h]

/-- Two polynomials take nonzero square values together at no more than about a quarter of the arguments. -/
theorem card_sq_sq_le (hp : p ≠ 2) {f g : (ZMod p)[X]} {d e : ℕ} (hf : ¬IsConstSq f) (hg : ¬IsConstSq g)
    (hfg : ¬IsConstSq (f * g)) (hd : f.natDegree ≤ d) (he : g.natDegree ≤ e) :
    4 * (#{x | quadraticChar (ZMod p) (f.eval x) = 1 ∧ quadraticChar (ZMod p) (g.eval x) = 1} : ℝ)
      ≤ p + 6 * (2 * d + 2 * e + 3) * √(p : ℝ) := by
  have h : (4 * #{x | quadraticChar (ZMod p) (f.eval x) = 1 ∧ quadraticChar (ZMod p) (g.eval x) = 1} : ℤ)
      ≤ p + ∑ x, quadraticChar (ZMod p) (f.eval x) + ∑ x, quadraticChar (ZMod p) (g.eval x)
        + ∑ x, quadraticChar (ZMod p) ((f * g).eval x) := by
    have hc : (p : ℤ) = ∑ _x : ZMod p, 1 := by simp [ZMod.card]
    rw [hc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [eval_mul, map_mul]
    split_ifs with hx
    · rw [hx.1, hx.2]; norm_num
    · nlinarith [mul_nonneg (one_add_chi_nonneg (f.eval x)) (one_add_chi_nonneg (g.eval x))]
  have h' := (Int.cast_le (R := ℝ)).2 h
  have h1 := sum_chi_le hp hf hd
  have h2 := sum_chi_le hp hg he
  have h3 := sum_chi_le hp hfg (natDegree_mul_le.trans (add_le_add hd he))
  push_cast at h' h1 h2 h3
  linarith

end HashToGroup.Proof.Stepanov
