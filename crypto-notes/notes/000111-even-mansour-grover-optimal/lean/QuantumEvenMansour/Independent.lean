import Shared.LinearAlgebra.Estimates
import QuantumEvenMansour.TwoSegments
import QuantumEvenMansour.Independent.Influence

/-! # Independent round keys

All 2s + 1 rounds of each segment vote. The ideal states do not depend on the key and have degree at most `q`, so a tie has
probability at most (4q / N)ˢ. No approximation is needed. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Finset Independent Shared.Quantum
open Fintype (card)
open scoped BigOperators
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] [Nonempty Key]

/-- The influence of one amplitude of low degree. -/
theorem Independent.influenceAtMost {k : Key → Bool → ℕ → X} {s t q : ℕ}
    (independent : ∀ b, (law fun K (c : Fin (2 * s)) => k K b (c + 1)) = unif _)
    {f : (Bool × Fin (2 * s + 1) → Perm X) → ℝ} (degree : DegreeIn answer t f) (le : t ≤ q)
    (x : Point (Bool × Fin (2 * s + 1)) X) :
    InfluenceAtMost k univ s (fun _ => f) x ((4 * q / card X) ^ s * 𝔼 P : Bool × Fin (2 * s + 1) → Perm X, f P ^ 2) := by
  refine ⟨by positivity, fun _ U few => ?_⟩
  simp only [expect_comm (ι := Key)]
  rw [← expect_sum_comm]
  refine (expect_le_expect fun other _ =>
    sum_influence_le (k := (k · x.1.1)) (independent _) (degreeIn_join degree x.1.1 other) (x.1.2, x.2) s).trans ?_
  have both : 𝔼 own : Fin (2 * s + 1) → Perm X, 𝔼 other : Fin (2 * s + 1) → Perm X, f (join x.1.1 own other) ^ 2 =
      𝔼 P : Bool × Fin (2 * s + 1) → Perm X, f P ^ 2 := by
    rw [← expect_comp (joinEquiv x.1.1), expect_prod_type]
    simp only [joinEquiv, Equiv.coe_fn_mk]
  have few : (#U : ℝ) ≤ 4 := by exact_mod_cast few
  rw [← mul_expect, expect_comm, both, mul_assoc, div_mul_eq_mul_div _ _ (t : ℝ)]
  gcongr

/-- The states of the ideal world themselves. -/
def Independent.lowDegree (k : Key → Bool → ℕ → X) (s q : ℕ)
    (independent : ∀ b, (law fun K (c : Fin (2 * s)) => k K b (c + 1)) = unif _) :
    Approximation k (univ : Finset (Fin (2 * s + 1))) s q 0 ((4 * q / card X) ^ s) where
  Mem t ι _ f := ∃ ψ : (Bool × Fin (2 * s + 1) → Perm X) → ι → ℝ, f = (fun _ => ψ) ∧ (∀ i, DegreeIn answer t (ψ · i)) ∧
    ∀ P, sqLen (ψ P) ≤ 1
  start t _ _ v hv := ⟨_, rfl, fun i => .const (v i), fun _ => hv⟩
  map := by
    rintro t ι κ _ _ f M hM ⟨ψ, rfl, degree, short⟩
    exact ⟨_, rfl, fun j => .sum fun i _ => (degree i).map _ (mul_add (M j i)), fun P => (hM _).trans (short P)⟩
  query := by
    rintro t ι _ f x φ - hφ ⟨ψ, rfl, degree, short⟩
    exact ⟨fun _ => query x φ ψ, ⟨_, rfl, fun i => ((DegreeIn.entry (x i) (φ i)).mul (degree i)).mono (by omega),
      fun P => (sqLen_mul_le (fun i => hφ i _) _).trans (short P)⟩, by simp⟩
  influence := by
    rintro t ι _ f x lt ⟨ψ, rfl, degree, short⟩
    refine ⟨_, ?_, fun i => influenceAtMost independent (degree i) lt.le (x i)⟩
    rw [← mul_sum, ← expect_sqLen]
    exact mul_le_of_le_one_right (by positivity) (expect_le univ_nonempty fun P _ => short P)

/-- **Theorem 1.2** for two segments. -/
theorem twoSegmentsSecure_of_independent (k : Key → Bool → ℕ → X) (s q : ℕ)
    (independent : ∀ b, (law fun K (c : Fin (2 * s)) => k K b (c + 1)) = unif _) :
    TwoSegmentsSecure k (2 * s + 1) q (5 * q * √(4 * q / card X) ^ s) := by
  have secure := (lowDegree k s q independent).secure (by simp) le_rfl
  rwa [Real.sqrt_pow (by positivity), mul_zero, zero_add, ← mul_assoc, mul_comm (q : ℝ) 5] at secure

end QuantumEvenMansour
