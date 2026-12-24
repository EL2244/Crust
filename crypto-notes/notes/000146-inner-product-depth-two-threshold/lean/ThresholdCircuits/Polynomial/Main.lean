import ThresholdCircuits.Polynomial.Separation
import Shared.LinearAlgebra.Rank

/-!
# The polynomial exists

The polynomial is the separating functional, evaluated at `N` copies of the operator. It has low degree in every thin
direction, because the high coefficients have short networks.
-/

noncomputable section

namespace ThresholdCircuits

namespace Auxiliary

open Finset Matrix

variable {α : Type} [Fintype α] {n k N : ℕ}

/-- The polynomial that belongs to a functional. -/
def polynomial (F : Tensor N (α × α) ℤ) : MvPolynomial (α × α) ℤ := ∑ o, .C (F o) * ∏ i, .X (o i)

theorem isHomogeneous_polynomial (F : Tensor N (α × α) ℤ) : (polynomial F).IsHomogeneous N :=
  .sum _ _ _ fun o _ => .C_mul (by
    simpa using MvPolynomial.IsHomogeneous.prod univ _ _ fun i _ => MvPolynomial.isHomogeneous_X (R := ℤ) (o i)) _

theorem valueAt_polynomial (F : Tensor N (α × α) ℤ) (A : Matrix α α ℂ) :
    valueAt (polynomial F) A = pairing F (power N fun p => A p.1 p.2) := by
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) _ _ = _
  simp only [polynomial, map_sum, map_mul, map_prod]
  simp [pairing, power]

/-- A bound on real tensors extends to complex operators: turn the value to the real axis, and take real parts. -/
theorem norm_valueAt_le {F : Tensor N (α × α) ℤ} {s : ℝ} (hs : 0 ≤ s)
    (short : ∀ T : Tensor N _ ℝ, IsSymmetric T → |pairing F T| ≤ s * (toMatrix T).opNorm) {A : Matrix α α ℂ}
    (hA : A.opNorm ≤ 1) : ‖valueAt (polynomial F) A‖ ≤ s := by
  rw [valueAt_polynomial]
  let P : Tensor N (α × α) ℂ := power N fun p => A p.1 p.2
  obtain zero | ne := eq_or_ne (pairing F P) 0
  · exact (norm_eq_zero.2 zero).trans_le hs
  let ζ : ℂ := ‖pairing F P‖ / pairing F P
  let T : Tensor N (α × α) ℝ := fun o => (ζ * P o).re
  have value : pairing F T = ‖pairing F P‖ :=
    calc pairing F T = (ζ * pairing F P).re := by
          rw [pairing, pairing, mul_sum, Complex.re_sum]
          exact sum_congr rfl fun o _ => by rw [mul_left_comm ζ]; simp [T]
      _ = _ := by rw [div_mul_cancel₀ _ ne, Complex.ofReal_re]
  have turned : (ζ • toMatrix P).opNorm ≤ 1 := by
    rw [opNorm_smul, show ‖ζ‖ = 1 by simp [ζ, ne], one_mul]
    exact (opNorm_tensor_le fun _ => A).trans (prod_le_one₀ (fun _ _ => opNorm_nonneg A) fun _ _ => hA)
  have real : (toMatrix T).map ((↑) : ℝ → ℂ) = (2 : ℂ)⁻¹ • (ζ • toMatrix P + (ζ • toMatrix P)ᴴᵀ) :=
    Matrix.ext fun r c => (Complex.re_eq_add_conj _).trans (div_eq_inv_mul ..)
  have small : (toMatrix T).opNorm ≤ 1 := by
    have sum := opNorm_add_le (ζ • toMatrix P) (ζ • toMatrix P)ᴴᵀ
    rw [opNorm_transpose, opNorm_conjTranspose] at sum
    refine (opNorm_map_ofReal (𝕜 := ℂ) _).symm.trans_le ((congrArg opNorm real).trans_le ?_)
    rw [opNorm_smul, show ‖(2 : ℂ)⁻¹‖ = 2⁻¹ by simp]
    linarith
  calc ‖pairing F P‖ ≤ |pairing F T| := value ▸ le_abs_self _
    _ ≤ s * (toMatrix T).opNorm := short T fun π o => congrArg (fun z => (ζ * z).re) (isSymmetric_power _ π o)
    _ ≤ s := mul_le_of_le_one_right hs small

variable {F : Tensor N (Position n k) ℤ}

/-- **The more wire a direction saves, the lower the degree.** -/
theorem VanishesOnShort.along_thin (zero : VanishesOnShort F) (hn : 4000 ≤ n) {L L' : Type} [Fintype L] [Fintype L']
    {left : Position n k → L} {right : Position n k → L'} {r m : ℕ} {saving : ℝ} (hr : r ≤ N)
    (saves : ∀ (f : Fin r × L → ℤ) g, Saves saving (thin left right f g))
    (enough : ∀ j > m, j ≤ N → 11 * N ≤ j * saving) {B : Matrix (TwoWires n k) (TwoWires n k) ℂ} (f : Fin r × L → ℂ) (g)
    (hB : ∀ p, B p.1 p.2 = thin left right f g p) : DegreeAlongAtMost (valueAt (polynomial F)) B m := by
  have low := degreeAlongAtMost_of_mixed (F := F) (B := thin left right f g) (m := m) fun j high hj A =>
    pairing_mixed_thin_eq_zero hr
      (fun A f g => zero _ (isSymmetric_mixed _ _) (isShort_mixed hn A (saves f g) hj (enough j high hj))) A f g
  intro A
  simpa only [valueAt_polynomial, ← funext hB] using! low fun p => A p.1 p.2

/-- At a fraction `2 ^ (-T)` of the full rank, each copy saves about `2 T`. -/
theorem VanishesOnShort.along_low_rank (zero : VanishesOnShort F) (hn : 4000 ≤ n) (hk : k ≤ n)
    (hN : 2 ^ (2 * n + k) ≤ N) (E : Matrix (TwoWires n k) (TwoWires n k) ℂ) (T : ℕ) (hT : 0 < T)
    (rank : E.rank * 2 ^ T ≤ Fintype.card (TwoWires n k)) :
    DegreeAlongAtMost (valueAt (polynomial F)) E (64 * N / T) := by
  rw [show Fintype.card (TwoWires n k) = 2 ^ (2 * n + k) by simp; ring] at rank
  rcases le_or_gt T (2 * n + k) with le | gt
  · obtain ⟨bits, sum⟩ := Nat.exists_eq_add_of_le' le
    rw [sum, pow_add] at rank
    obtain ⟨P, P', rfl⟩ := rank_le_iff_exists_mul.1 (Nat.le_of_mul_le_mul_right rank (by positivity))
    refine zero.along_thin hn ((Nat.pow_le_pow_right two_pos (by omega)).trans hN) (saves_of_rank hn hk le_rfl sum.symm)
      (fun j high hj => ?_) (fun p => P p.2 p.1) (fun p => P' p.1 p.2) fun _ => rfl
    have many : 64 * N < j * T := (Nat.div_lt_iff_lt_mul hT).1 high
    have : (11 * N + 91 * j : ℝ) ≤ 2 * (j * T) := mod_cast by omega
    linarith
  · obtain rfl : E = 0 := rank_eq_zero_iff.1 <| not_not.1 fun ne =>
      (Nat.pow_lt_pow_right one_lt_two gt).not_ge ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne)).trans rank)
    exact fun A => ⟨.C (valueAt (polynomial F) A), by simp, by simp⟩

/-- At Schmidt rank `2 ^ √n`, each copy saves 44. -/
theorem VanishesOnShort.along_low_schmidt_rank (zero : VanishesOnShort F) (hn : 4000 ≤ n) (hN : 2 ^ ⌈√(n : ℝ)⌉₊ ≤ N)
    (S : Matrix (TwoWires n k) (TwoWires n k) ℂ) (r : ℕ) (hr : r ≤ (2 : ℝ) ^ √(n : ℝ)) (rank : SchmidtRankAtMost S r) :
    DegreeAlongAtMost (valueAt (polynomial F)) S (N / 4) := by
  obtain ⟨upper, lower, sum⟩ := rank
  have bits : r ≤ 2 ^ ⌈√(n : ℝ)⌉₊ := by
    have := hr.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _))
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  exact zero.along_thin hn (bits.trans hN) (saves_of_schmidtRank hn bits) (fun j high _ => mod_cast by omega)
    (fun p => upper p.1 p.2.1 p.2.2) (fun p => lower p.1 p.2.1 p.2.2) fun _ => sum ..

end Auxiliary

open Auxiliary Filter in
/-- **The auxiliary polynomial, from the theorem on crossings.** -/
theorem CrossingTheorem.polynomialExists (crossing : CrossingTheorem) : PolynomialExists := by
  intro n hn k hk
  filter_upwards [exists_separating_functional crossing hn k, eventually_ge_atTop (2 ^ (2 * n + k)),
    eventually_ge_atTop (2 ^ ⌈√(n : ℝ)⌉₊)] with N ⟨F, short, zero, separates⟩ large large'
  exact ⟨polynomial F, {
    homogeneous := isHomogeneous_polynomial F
    at_swap := by
      have value : valueAt (polynomial F) (swapMatrix n k) = (pairing F (power N (swap n k)) : ℤ) := by
        simp [valueAt_polynomial, pairing, power, swap, swapMatrix, apply_ite (Int.cast : ℤ → ℂ)]
      exact value ▸ Int.cast_ne_zero.2 separates
    bounded := fun _ => norm_valueAt_le (by positivity) short
    along_low_rank := VanishesOnShort.along_low_rank zero hn (Nat.lt_two_pow_self.le.trans hk) large
    along_low_schmidt_rank := VanishesOnShort.along_low_schmidt_rank zero hn large' }⟩

end ThresholdCircuits
