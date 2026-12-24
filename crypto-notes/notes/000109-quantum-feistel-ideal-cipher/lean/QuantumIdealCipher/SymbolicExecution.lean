import QuantumIdealCipher.SymbolicExecution.AlmostFixed
import QuantumIdealCipher.SymbolicExecution.RandomSubspaces
import QuantumIdealCipher.SymbolicExecution.Balance
import QuantumIdealCipher.Statements

/-! # Formal variables can be trusted

This is Section 8 of the paper. Equality tests and uniformity tests do not commute, but they do if the two kinds look at
complementary parts of each word. The proof has three steps, for a random way of dividing the words.

1. With the modified tests, the circuit only permutes the coset states (`Halves`).
2. That permutation almost fixes the state (`Restores.almost_fixed`), because each of its branches is close to a
   superposition of symbolic inputs (`Errs.exists_exactFamily`).
3. The true circuit is close to the modified one (`Errs.close_to_halfRun`).

Unlike the paper's proof, this one never runs the inverse circuit symbolically, and the symmetries need not form a group
and may depend on the control value.

| File | What it shows |
|-|-|
| `Patterns`, `Errors` | An execution depends only on the tests that its input passes. |
| `ExactVectors` | A vector that passes tests with certainty behaves like formal variables. |
| `Halves` | Step 1. |
| `Sparse`, `RandomSubspaces` | A modified test rarely errs. |
| `Branches`, `AlmostFixed` | Step 2. |
| `TrueTests` | Step 3. |
| `Balance` | The arithmetic. |
| `Guards` | A consequence, for circuits that are understood only on some inputs. | -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {C W Ω ι : Type} [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω] [Fintype ι]
  {n : ℕ} {T : TestCircuit C W} {C₀ : Set C} {G : Symmetries C W} {ψ : Ket (C × (W → Word n))}

/-- If `e'` is close to `e ∘ P` on `E`, and `f` is nearly supported on `E` and nearly fixed by `P`, then `f` cannot tell
`e'` from `e`. -/
theorem re_braket_sub_le (E : ι → Prop) (P : Equiv.Perm ι) (e e' f : Ket ι) (same : ‖e'‖₂ = ‖e‖₂) :
    (braket e' f - braket e f).re ≤
      ‖keep E (e' - e ∘ P)‖₂ * ‖f‖₂ + ‖e‖₂ * (2 * ‖keep (fun z => ¬E z) f‖₂ + ‖f ∘ P - f‖₂) := by
  have moved : ‖e ∘ P‖₂ = ‖e‖₂ := by rw [norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_comp_equiv]
  have split : braket e' f - braket e f =
      braket (keep E (e' - e ∘ P)) f + braket (e' - e ∘ P) (keep (fun z => ¬E z) f) + braket (e ∘ P) (f - f ∘ P) := by
    rw [show braket e f = braket (e ∘ P) (f ∘ P) from (Equiv.sum_comp P fun z => star (e z) * f z).symm]
    simp only [braket_def, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases inside : E z <;> simp [keep_apply, inside] <;> ring
  have first := re_braket_le (keep E (e' - e ∘ P)) f
  have second := (re_braket_le (e' - e ∘ P) (keep (fun z => ¬E z) f)).trans
    (mul_le_mul_of_nonneg_right (norm₂_sub_le _ _) (norm₂_nonneg _))
  have third := re_braket_le (e ∘ P) (f - f ∘ P)
  rw [moved, same] at second
  rw [moved, norm₂_sub_comm] at third
  rw [split, Complex.add_re, Complex.add_re]
  linarith

namespace TestCircuit

/-- How far the true circuit is from the modified one, on the regular coset states, when both are run backwards on
`v`. -/
abbrev gap (T : TestCircuit C W) (C₀ : Set C) (R : Submodule F2 (Word n)) (v : Ket (C × (W → Word n))) : ℝ :=
  normSq (keep (T.Regular C₀ R) (expand R ((T.op n)ᴴ *ᵥ v) - expand R v ∘ T.halfRun R))

/-- For one subspace. Let `v = T ψ - ψ`, so that `‖v‖² = ⟨T† v, ψ⟩ - ⟨v, ψ⟩`, and replace `T` by the modified circuit.
The point of going backwards is that `v` does not depend on the subspace. -/
theorem Restores.sq_le (h : T.Restores C₀ G) (invariant : G.Invariant C₀ ψ) {φ} (family : ExactFamily C₀ φ) {v}
    (hv : T.op n *ᵥ ψ - ψ = v) (R : Submodule F2 (Word n)) :
    ‖v‖₂ ^ 2 ≤ √(T.gap C₀ R v) * ‖ψ‖₂ + ‖v‖₂ * (49 / 10 * √(T.totalDeviation R ψ φ)) := by
  have isometry := (isUnitary_one (ι := C)).kronecker (isIsometry_cosets (W := W) R)
  have length (χ : Ket (C × (W → Word n))) : ‖expand R χ‖₂ = ‖χ‖₂ := by rw [expand_eq, isometry.norm₂_mulVec]
  have inner : (braket (expand R ((T.op n)ᴴ *ᵥ v)) (expand R ψ) - braket (expand R v) (expand R ψ)).re = ‖v‖₂ ^ 2 := by
    simp only [expand_eq, isometry.braket_mulVec]
    rw [← braket_mulVec_right, ← braket_sub_right, hv, norm₂_sq, normSq_eq_re]
  have irregular : ‖keep (fun z => ¬T.Regular C₀ R z) (expand R ψ)‖₂ ≤ √(T.totalDeviation R ψ φ) :=
    (norm₂_eq_sqrt _).trans_le (Real.sqrt_le_sqrt (normSq_irregular_le family R))
  have moved : ‖expand R ψ ∘ T.halfRun R - expand R ψ‖₂ ≤ 29 / 10 * √(T.totalDeviation R ψ φ) := by
    have fixed := h.almost_fixed invariant family R
    have nonneg := T.totalDeviation_nonneg R ψ φ
    rw [norm₂_eq_sqrt, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt nonneg]
    exact ⟨by positivity, by linarith⟩
  have bound := re_braket_sub_le (T.Regular C₀ R) (T.halfPerm R) (expand R v) (expand R ((T.op n)ᴴ *ᵥ v)) (expand R ψ)
    (by rw [length, length, T.isUnitary_op.conjTranspose.norm₂_mulVec])
  rw [inner, length, length, norm₂_eq_sqrt (keep (T.Regular C₀ R) _)] at bound
  refine bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm₂_nonneg v)))
  exact (add_le_add (mul_le_mul_of_nonneg_left irregular zero_le_two) moved).trans_eq (by ring)

/-- The theorem, for any sparse random subspace. -/
theorem Restores.le_error (h : T.Restores C₀ G) (invariant : G.Invariant C₀ ψ) (hn : 0 < n) {δ : TestKind → ℝ} {ε : ℝ}
    (errs : T.Errs C₀ δ ε) {R : Ω → Submodule F2 (Word n)}
    (sparse : ∀ kind, Sparse (fun ω => half (R ω) kind) (δ kind)) : ‖T.op n *ᵥ ψ - ψ‖₂ ≤ 9 * ε * ‖ψ‖₂ := by
  obtain ⟨φ, family, deviations⟩ := errs.exists_exactFamily hn sparse invariant.support
  have gaps := errs.close_to_halfRun sparse (T.op n *ᵥ ψ - ψ)
  rw [← norm₂_sq ψ] at deviations
  rw [← norm₂_sq (T.op n *ᵥ ψ - ψ)] at gaps
  exact le_of_mean_squares (norm₂_nonneg _) (norm₂_nonneg _) errs.nonneg (fun _ => normSq_nonneg _)
    (fun _ => T.totalDeviation_nonneg ..) (fun ω => h.sq_le invariant family rfl (R ω)) gaps deviations

end TestCircuit

/-- The bound of the theorem, for given costs. -/
def errorBound (n : ℕ) (cost : TestKind → ℝ) : ℝ := 23 * √(cost .equality * cost .uniformity) / 2 ^ (n / 4 : ℝ)

/-- The theorem on symbolic execution, with symmetries that may depend on the control value. -/
theorem TestCircuit.Restores.close (h : T.Restores C₀ G) {cost : TestKind → ℝ} (one_le : ∀ kind, 1 ≤ cost kind)
    (costs : ∀ kind, T.CostAtMost C₀ kind (cost kind)) (invariant : G.Invariant C₀ ψ) :
    ‖T.op n *ᵥ ψ - ψ‖₂ ≤ errorBound n cost * ‖ψ‖₂ := by
  rcases le_or_gt 2 (errorBound n cost) with large | small
  · calc _ ≤ 2 * ‖ψ‖₂ := (norm₂_sub_le _ _).trans_eq (by rw [T.isUnitary_op.norm₂_mulVec, two_mul])
      _ ≤ _ := mul_le_mul_of_nonneg_right large (norm₂_nonneg ψ)
  obtain ⟨hn, m, hm, balanced⟩ := exists_balanced (one_le _) (one_le _) small
  let δ : TestKind → ℝ
    | .equality => 2 / 2 ^ m
    | .uniformity => 2 ^ m / 2 ^ n
  have sparse : ∀ kind, Sparse (fun A : Fin m → Word n => half (rowSpan A) kind) (δ kind)
    | .equality => sparse_perp_rowSpan hm
    | .uniformity => sparse_rowSpan
  obtain ⟨ε, le, errs⟩ := exists_errs costs δ
  have total : 9 * ε ≤ errorBound n cost :=
    (mul_le_mul_of_nonneg_left (le.trans_eq (sum_pair (by decide))) (by norm_num)).trans balanced
  exact (h.le_error invariant hn errs sparse).trans (mul_le_mul_of_nonneg_right total (norm₂_nonneg ψ))

/-- **Theorem 8.6.** -/
theorem symbolic_execution : SymbolicExecution := by
  intro C W _ _ _ _ T C₀ G cE cU trivial oneE costE oneU costU n ψ support symmetric
  let G' : Symmetries C W := fun c c' τ => ∃ σ ∈ G, σ.1 c = c' ∧ σ.2 = τ
  have restores : T.Restores C₀ G' := by
    intro K fg ⟨c, x⟩ hc
    obtain ⟨σ, hσ, φ, fixes, run⟩ := trivial K fg c hc x
    rw [run]
    refine ⟨σ.2, ⟨σ, hσ, rfl, rfl⟩, fun a known => Eq.trans ?_ (fixes _ known)⟩
    simpa [Symmetry.apply, Function.comp_def] using (map_combine x φ.toLinearMap a).symm
  have invariant : G'.Invariant C₀ ψ := by
    refine ⟨?_, support⟩
    rintro c _ _ ⟨σ, hσ, rfl, rfl⟩ x
    exact symmetric σ hσ (c, x)
  exact restores.close (cost := fun | .equality => cE | .uniformity => cU)
    (fun | .equality => oneE | .uniformity => oneU) (fun | .equality => costE | .uniformity => costU) invariant

end QuantumIdealCipher
