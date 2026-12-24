import BivariateDegrees
open Finset
namespace CorrAgreeCount
/-- closed form of the counting condition (times 6), c = m*A -/
def Cert (n D A m B H : ℕ) : Prop :=
  D * B ≤ m * A ∧ B ≤ H ∧ m ≤ H ∧
  3 * n * m * (m + 1) * (H + 1) + n * m + 3 * D * B * (B + 1) * (H + 1) + 3 * (m * A) * B * (B + 1)
    < 6 * (B + 1) * (m * A) * (H + 1) + D * B * (B + 1) * (2 * B + 1) + n * m ^ 3
instance (n D A m B H : ℕ) : Decidable (Cert n D A m B H) := by unfold Cert; infer_instance

/-- the bound on the number of exceptional challenges -/
def bound (n D A B H : ℕ) : ℕ :=
  (H * ((A - D) * (2 * B) + (n - D) * (1 + 4 * D * B)) + B * ((A - D) * (n - D) + (n - D))) / (A - D)

theorem sum_closed (c D h : ℤ) (k : ℕ) : 6 * ∑ j ∈ range k, (c - D * j) * (h - j)
    = 6 * k * c * h - 3 * (c + D * h) * k * (k - 1) + D * (k - 1) * k * (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem Cert.count {n D A m B H : ℕ} (h : Cert n D A m B H) :
    n * ∑ b ∈ range m, (m - b) * (H + 1 - b) < ∑ j ∈ range (B + 1), (m * A - D * j) * (H + 1 - j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ((∑ b ∈ range m, (m - b) * (H + 1 - b) : ℕ) : ℤ)
      = ∑ j ∈ range m, ((m : ℤ) - 1 * j) * ((H + 1 : ℤ) - j) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((∑ j ∈ range (B + 1), (m * A - D * j) * (H + 1 - j) : ℕ) : ℤ)
      = ∑ j ∈ range (B + 1), ((m * A : ℤ) - D * j) * ((H + 1 : ℤ) - j) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    have : D * j ≤ D * B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have s1 := sum_closed m 1 (H + 1) m
  have s2 := sum_closed (m * A) D (H + 1) (B + 1)
  rw [← e1] at s1; rw [← e2] at s2
  generalize ∑ b ∈ range m, (m - b) * (H + 1 - b) = x at *
  generalize ∑ j ∈ range (B + 1), (m * A - D * j) * (H + 1 - j) = y at *
  zify at h4 ⊢
  push_cast at s2
  have : 6 * ((n : ℤ) * x) < 6 * y := by linear_combination h4 + n * s1 - s2
  omega
#print axioms Cert.count
end CorrAgreeCount
