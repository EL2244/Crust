import Proof.Stepanov.Order

/-! # The sum of χ(f(x)) over a prime field -/
namespace HashToGroup.Proof.Stepanov
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- The ring of polynomials. -/
noncomputable def lineFrame (p : ℕ) [Fact p.Prime] : Frame p (ZMod p)[X] where
  ν := natDegree
  ν_zero := natDegree_zero
  ν_mul := natDegree_mul
  ν_add := natDegree_add_le
  ν_smul := natDegree_smul_le
  coord := lcoeff _
  coord_ne := leadingCoeff_ne_zero.2
  coord_eq := coeff_eq_zero_of_natDegree_lt
  g := 0
  φ j := X ^ j
  φ_ne _ := pow_ne_zero _ X_ne_zero
  ν_φ := natDegree_X_pow
  δ := derivative'
  s := 0
  ν_δ x := (natDegree_derivative_le x).trans (Nat.sub_le _ _)

theorem line_zeros : (lineFrame p).Zeros (fun z : ZMod p => aeval z) p := fun S m x hx hv => by
  have := sum_le_natDegree hx (fun a => if a ∈ S then m a else 0) fun a => by
    split_ifs with ha
    · exact (hv a ha).2.pow_dvd (hv a ha).1
    · simp
  simpa [lineFrame] using this

theorem line_notSq {f : (ZMod p)[X]} (hf : ¬IsConstSq f) : (lineFrame p).NotSq f :=
  fun _ _ ha hb h1 h2 h => hf (isConstSq_of_deriv ha hb h1 h2 h)

/-- Stepanov's bound: if f is not a constant times a square, ∑ χ(f(x)) is at most 6 (deg f + 1) √p. -/
theorem abs_sum_chi_le (hp : p ≠ 2) {f : (ZMod p)[X]} (hf : ¬IsConstSq f) :
    |((∑ x, quadraticChar (ZMod p) (f.eval x) : ℤ) : ℝ)| ≤ 6 * ((f.natDegree : ℝ) + 1) * √(p : ℝ) := by
  by_cases hl : 16 * (f.natDegree + 1) ^ 2 ≤ p
  · have := (lineFrame p).abs_sum_le (ne_zero_of_not_isConstSq hf) (line_notSq hf) univ _
      (line_zeros.mono (Nat.div_le_self _ _)) hl ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
    simpa [lineFrame] using this
  · refine (abs_sum_le_card _ _).trans ?_
    have := le_mul_sqrt hl
    push_cast at this
    rw [card_univ, ZMod.card]
    have : 0 ≤ ((f.natDegree : ℝ) + 1) * √p := by positivity
    linarith

end HashToGroup.Proof.Stepanov
