import Superquadratic.Statements
import Superquadratic.Tautologies.Size
import Superquadratic.Tautologies.Tseitin
import Superquadratic.Tautologies.Unsatisfiable
/-!
# The tautologies (Section 7)

The formula τ is a 3-DNF tautology of logarithmic depth and of size N μ^O(1).
-/
namespace Superquadratic
open ProofSystems.Frege

/-- **Lemma 7.2.** -/
theorem constraints_unsatisfiable : ConstraintsUnsatisfiable := by
  intro _ v
  by_contra none
  have holds : ∀ C ∈ constraints, C.eval v = true := by simpa using none
  exact not_legal_of_conditions (fun x a => eval_siteConstraint.1 (holds _ (mem_constraints.2 (.inl ⟨x, a, rfl⟩))))
    fun j => eval_tablesConstraint.1 (holds _ (mem_constraints.2 (.inr ⟨j, rfl⟩)))

section
variable [Parameters]

theorem constraints_ne_nil : constraints ≠ [] := List.ne_nil_of_mem (mem_constraints.2 (.inr ⟨0, rfl⟩))

theorem tautology_τ : τ.Tautology := tautology_tseitin constraints_unsatisfiable

theorem is3DNF_τ : Is3DNF τ := is3DNF_tseitin constraints_ne_nil

theorem nesting_τ_le : nesting τ ≤ Nat.log 2 τ.size + 4 := nesting_tseitin_le constraints_ne_nil

theorem N_le_size_τ : N ≤ τ.size :=
  calc N ≤ (area + 1) * N := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ = constraints.length := length_constraints.symm
    _ ≤ τ.size := length_le_size_tseitin constraints_ne_nil

theorem size_τ_le : τ.size ≤ N * (45 * (area + 1) * (42 * μ + 9) ^ 33) :=
  calc τ.size ≤ 45 * proofSize constraints := size_tseitin_le constraints_ne_nil
    _ ≤ 45 * (constraints.length * (42 * μ + 9) ^ 33) := Nat.mul_le_mul_left _ (proofSize_le fun _ => size_constraint_le)
    _ = _ := by rw [length_constraints]; generalize (42 * μ + 9) ^ 33 = n; ring

end

private theorem polylog : for_large_b 45 * (area + 1) * (42 * μ + 9) ^ 33 ≤ r := by
  filter_upwards [polylog_le_r (fun _ => 45 * (area + 1) * 51 ^ 33) 33, large_μ_pos] with _ h pos
  rw [mul_assoc _ (51 ^ 33), ← mul_pow] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h

theorem size_τ_le_N_mul_r : for_large_b τ.size ≤ N * r :=
  polylog.mono fun _ h => size_τ_le.trans (Nat.mul_le_mul_left _ h)

theorem denies_τ : for_large_b Denies τ constraints r :=
  polylog.mono fun _ h => denies_tseitin constraints_ne_nil r_pos fun _ hC =>
    (size_constraint_le hC).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h)

end Superquadratic
