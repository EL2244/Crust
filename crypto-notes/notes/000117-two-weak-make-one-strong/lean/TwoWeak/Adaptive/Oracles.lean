import TwoWeak.Definitions.Statistical
import Shared.Quantum.Algorithms.Realization

/-! # Simulating one kind of query by another -/

noncomputable section
namespace TwoWeak
open Equiv Matrix Shared.Quantum
open scoped Kronecker
variable {G X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {O : G → Op X} {q : ℕ}

/-- A query to a direct sum simulates a query to its first summand. -/
theorem implements_left {U : G → Op Y} {U' : G → Op Z} (h : QueryImplements O (fun g => either (U g) (U' g)) q) :
    QueryImplements O U q :=
  h.of_ancillas (isIsometry_basisMap Sum.inl_injective) (isIsometry_basisMap Sum.inl_injective) fun g => by
    ext (i | i) j <;> simp [either, Matrix.mul_apply, basisMap_apply]

theorem implements_right {U : G → Op Y} {U' : G → Op Z} (h : QueryImplements O (fun g => either (U g) (U' g)) q) :
    QueryImplements O U' q :=
  h.of_ancillas (isIsometry_basisMap Sum.inr_injective) (isIsometry_basisMap Sum.inr_injective) fun g => by
    ext (i | i) j <;> simp [either, Matrix.mul_apply, basisMap_apply]

/-- Two in-place queries simulate a standard query in either direction: evaluate, copy the answer, and undo the evaluation. -/
theorem implements_standard_of_inPlace (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    QueryImplements (fun π : Perm Y => withInverse (inPlaceOracle π)) (fun π => standardOracle (bothWays π)) 2 := by
  let O (π : Perm Y) := withInverse (inPlaceOracle π)
  have forward : QueryImplements O (fun π => basisMap π) 1 := implements_left (.oracle O)
  have backward : QueryImplements O (fun π => basisMap π.symm) 1 :=
    (implements_right (.oracle O)).congr fun π => conjTranspose_basisMap π
  have chosen {f : Perm Y → Bool × Y → Y} (each : ∀ s, QueryImplements O (fun π => basisMap fun y => f π (s, y)) 1) :
      QueryImplements O (fun π => basisMap fun p : (Bool × Y) × Y => ((p.1.1, f π p.1), p.2)) 1 :=
    ((QueryImplements.controlled each).kronecker_one Y).congr fun π => by
      ext ⟨⟨s, x⟩, y⟩ ⟨⟨s', x'⟩, y'⟩
      by_cases hs : s = s' <;> by_cases hy : y = y' <;> simp [controlled_apply, basisMap_apply, hs, hy]
  have evaluate := chosen (f := bothWays) (Bool.rec forward backward)
  have undo := chosen (f := fun π => bothWays π.symm) (Bool.rec backward forward)
  refine (undo.mul (evaluate.const_mul (isUnitary_standardOracle (Prod.snd : Bool × Y → Y)))).congr fun π => ?_
  simp only [standardOracle, basisMap_mul_basisMap]
  exact congrArg basisMap (funext fun ⟨⟨s, x⟩, y⟩ => by cases s <;> simp [bothWays])

end TwoWeak
