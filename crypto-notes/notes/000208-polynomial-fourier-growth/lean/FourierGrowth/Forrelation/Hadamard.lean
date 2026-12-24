import FourierGrowth.Definitions
import Shared.Probability.Fourier.Cube
/-!
# The Fourier transform and the forrelation

The Fourier transform is symmetric and orthogonal, with entries ±1/√N. So the forrelation is a linear function of the
first string, whose vector of coefficients has length 1/√N.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Function

/-- The N = 2^m positions in one string. -/
abbrev Index (m : ℕ) := Fin m → Bool

variable {m k : ℕ}

theorem card_index : (Fintype.card (Index m) : ℝ) = 2 ^ m := by simp

/-- The matrix of the Fourier transform. -/
def entry (a b : Index m) : ℝ := (∏ i, bitSign (a i && b i)) / √(2 ^ m)

theorem hadamard_eq (v : Index m → ℝ) (a : Index m) : hadamard v a = ∑ b, entry a b * v b := by
  simp only [hadamard, entry, sum_div, div_mul_eq_mul_div]

theorem entry_comm (a b : Index m) : entry a b = entry b a := by simp only [entry, Bool.and_comm]

theorem abs_entry (a b : Index m) : |entry a b| = 1 / √(2 ^ m) := by
  rw [entry, abs_div, abs_prod, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp

theorem one_div_sqrt_le_one : 1 / √(2 ^ m : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)) (Real.sqrt_nonneg _)

theorem sum_entry_mul_entry (a c : Index m) : ∑ b, entry a b * entry b c = if a = c then 1 else 0 := by
  have one (x z : Bool) : ∑ y, bitSign (x && y) * bitSign (y && z) = if x = z then 2 else 0 := by
    cases x <;> cases z <;> norm_num
  simp only [entry, div_mul_div_comm, ← sum_div, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i y => bitSign (a i && y) * bitSign (y && c i), Real.mul_self_sqrt (by positivity)]
  simp only [one]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := ne_iff.1 h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_div]

theorem hadamard_hadamard (v : Index m → ℝ) : hadamard (hadamard v) = v := funext fun a => by
  simp only [hadamard_eq, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, sum_entry_mul_entry]

theorem sum_mul_hadamard (u v : Index m → ℝ) : ∑ a, u a * hadamard v a = ∑ a, hadamard u a * v a := by
  simp only [hadamard_eq, mul_sum, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [entry_comm]; ring)

/-- The Fourier transform preserves inner products. -/
theorem sum_hadamard_mul_hadamard (u v : Index m → ℝ) : ∑ a, hadamard u a * hadamard v a = ∑ a, u a * v a := by
  rw [sum_mul_hadamard, hadamard_hadamard]

/-- A string of bits as a string of signs. -/
def signs (z : Index m → Bool) (a : Index m) : ℝ := bitSign (z a)

/-- The forrelation of a real vector followed by `k` strings of signs. -/
def forrelationFrom (v : Index m → ℝ) (z : Fin k → Index m → Bool) : ℝ :=
  forrelationOf (v :: List.ofFn fun j => signs (z j))

theorem forrelationFrom_zero (v : Index m → ℝ) (z : Fin 0 → Index m → Bool) :
    forrelationFrom v z = (∑ a, v a) / 2 ^ m := by
  rw [forrelationFrom, List.ofFn_zero, ← card_index]
  exact ex_unif _ _

theorem forrelationFrom_succ (v : Index m → ℝ) (z : Fin (k + 1) → Index m → Bool) :
    forrelationFrom v z = forrelationFrom (hadamard v * signs (z 0)) (Fin.tail z) := by
  rw [forrelationFrom, List.ofFn_succ]
  rfl

theorem forrelation_uncurry (z : Fin (k + 1) → Index m → Bool) :
    forrelation (uncurry z) = forrelationFrom (signs (z 0)) (Fin.tail z) := by
  rw [forrelation, List.ofFn_succ]
  rfl

/-- The forrelation is the inner product of the first string with a vector of length 1/√N. -/
theorem exists_coefficients (z : Fin k → Index m → Bool) :
    ∃ u : Index m → ℝ, ∑ a, u a ^ 2 = 1 / 2 ^ m ∧ ∀ v, forrelationFrom v z = ∑ a, u a * v a := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1 / 2 ^ m, ?_, fun v => by rw [forrelationFrom_zero, ← mul_sum]; ring⟩
    rw [sum_const, card_univ, nsmul_eq_mul, card_index]
    field_simp
  | succ k ih =>
    obtain ⟨u, length, linear⟩ := ih (Fin.tail z)
    refine ⟨hadamard (u * signs (z 0)), ?_, fun v => ?_⟩
    · simp only [← length, sq, sum_hadamard_mul_hadamard]
      exact sum_congr rfl fun a _ => by rw [Pi.mul_apply, mul_mul_mul_comm, signs, bitSign_mul_self, mul_one]
    · rw [forrelationFrom_succ, linear, ← sum_mul_hadamard]
      exact sum_congr rfl fun a _ => by simp only [Pi.mul_apply]; ring

theorem abs_forrelation_le_one (z : Fin (k + 1) → Index m → Bool) : |forrelation (uncurry z)| ≤ 1 := by
  obtain ⟨u, length, linear⟩ := exists_coefficients (Fin.tail z)
  rw [← sq_le_one_iff_abs_le_one, forrelation_uncurry, linear]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (by simp [length, signs])

end FourierGrowth.Forrelation
