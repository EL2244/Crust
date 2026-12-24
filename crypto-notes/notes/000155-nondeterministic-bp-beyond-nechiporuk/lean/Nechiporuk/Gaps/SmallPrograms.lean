import Nechiporuk.Constructions.Calculus
import Nechiporuk.Definitions.Functions

/-!
# Programs of linear size (Section 8.3)
-/

noncomputable section

namespace Nechiporuk

open Finset Submodule

/-- The graph of all possible arcs is a program. Its accepting paths are the paths through the four layers. -/
theorem exists_program_layeredPaths (k : ℕ) :
    ∃ G : Network (Fin 3 × Fin k × Fin k), G.Acyclic ∧ G.size ≤ 3 * k ^ 2 ∧ ∀ x, G.pathCount x = layeredPaths x := by
  have layer (l : Fin 3) {A} {next : Fin k → Counts (Fin 3 × Fin k × Fin k) Unit} (mem : ∀ j, next j ∈ A) :
      Builds A (Set.range fun i x => ∑ j, if x (l, i, j) then next j x else 0) (k ^ 2) :=
    (Builds.range fun i => Builds.tests (l, i, ·) (fun _ => true) mem).mono (by simp [sq])
  obtain ⟨G, acyclic, size, count⟩ := Builds.exists_program <|
    (layer 2 fun _ => Set.mem_singleton 1).trans <| (layer 1 Set.mem_range_self).trans <|
      (layer 0 Set.mem_range_self).trans (Builds.sum Set.mem_range_self)
  refine ⟨G, acyclic, by omega, fun x => (count x).trans ?_⟩
  have row_sum (M : Matrix (Fin k) (Fin k) ℕ) (i) : ∑ j, M i j = M.mulVec 1 i := by simp [Matrix.mulVec, dotProduct]
  simp only [layeredPaths, row_sum, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, bitMatrix, Matrix.of_apply, boole_mul, Finset.sum_apply, ite_apply, Pi.zero_apply,
    Pi.one_apply]

namespace Systems

variable {k : ℕ}

/-- There is a basis vector g_i for each equation, and a basis vector g_ij for each entry of the augmented matrix. -/
abbrev Coordinate (k : ℕ) := Fin (2 * k) ⊕ Fin (2 * k) × Option (Fin k)

/-- The vector for "the entry `a` is `b`" identifies g_a with `b` times the basis vector of its equation. -/
def entryVector (a : Fin (2 * k) × Option (Fin k)) (b : Bool) : Coordinate k → ZMod 2 :=
  Pi.single (.inr a) 1 - (if b then 1 else 0 : ZMod 2) • Pi.single (.inl a.1) 1

/-- After these identifications, this vector is the column `j` of the augmented matrix. -/
def columnVector (j : Option (Fin k)) : Coordinate k → ZMod 2 := ∑ i, Pi.single (.inr (i, j)) 1

/-- The span program that asks whether the right-hand side lies in the span of the other columns. -/
abbrev spanProgram (k : ℕ) : SpanProgram (ZMod 2) (Fin (2 * k) × Option (Fin k)) where
  Coordinate := Coordinate k
  Row := (Fin (2 * k) × Option (Fin k)) × Bool ⊕ Fin k
  target := columnVector none
  vector := Sum.elim (fun l => entryVector l.1 l.2) fun j => columnVector (some j)
  label := Sum.elim some fun _ => none

theorem size_spanProgram (k : ℕ) : (spanProgram k).size = 2 * numVariables (feasibleSystem k) := by
  rw [SpanProgram.size, ncard_setOf, card_filter, Fintype.sum_sum_type]
  simp [numVariables, mul_comm]

theorem spanProgram_accepts (x : Fin (2 * k) × Option (Fin k) → Bool) : (spanProgram k).Accepts x ↔ feasibleSystem k x := by
  let A := bitMatrix (ZMod 2) x
  let U := span (ZMod 2) ((spanProgram k).vector '' {r | Consistent x ((spanProgram k).label r)})
  show columnVector none ∈ U ↔ ∃ z : Fin k → ZMod 2, ∀ i, ∑ j, A i (some j) * z j = A i none
  constructor
  · -- The quotient map kills the labelled vectors that are available, and sends the others to the columns.
    let quotient : (Coordinate k → ZMod 2) →ₗ[ZMod 2] Fin (2 * k) → ZMod 2 :=
      Fintype.linearCombination _ (Sum.elim (Pi.single · 1) fun a => A a.1 a.2 • Pi.single a.1 1)
    have column (j) : quotient (columnVector j) = (A · j) := by
      funext i
      simp [quotient, columnVector, Pi.single_apply]
    have image : U ≤ (span (ZMod 2) (Set.range fun j => (A · (some j)))).comap quotient := by
      refine span_le.2 ?_
      rintro _ ⟨⟨a, b⟩ | j, available, rfl⟩
      · obtain rfl : x a = b := available
        have killed : quotient (entryVector a (x a)) = 0 := by
          simp only [quotient, entryVector, map_sub, map_smul, Fintype.linearCombination_apply_single, one_smul]
          exact sub_self _
        simp [killed]
      · exact subset_span ⟨j, (column _).symm⟩
    intro accepts
    obtain ⟨z, solves⟩ := (mem_span_range_iff_exists_fun _).1 (image accepts)
    exact ⟨z, fun i => by simpa [column, mul_comm] using congrFun solves i⟩
  · rintro ⟨z, solves⟩
    let column (j) : Coordinate k → ZMod 2 := ∑ i, A i j • Pi.single (.inl i) 1
    have identified (j) : columnVector j ∈ U ↔ column j ∈ U := by
      have difference : columnVector j - column j ∈ U := by
        rw [columnVector, ← sum_sub_distrib]
        exact sum_mem fun i _ => subset_span ⟨.inl ((i, j), x (i, j)), rfl, rfl⟩
      rw [← U.sub_mem_iff_left difference, sub_sub_cancel]
    have combination : column none = ∑ j, z j • column (some j) := by
      simp only [column, ← solves, sum_smul, smul_sum, smul_smul, mul_comm (z _)]
      exact sum_comm
    rw [identified, combination]
    exact sum_mem fun j _ => smul_mem _ _ ((identified _).1 (subset_span ⟨.inr j, trivial, rfl⟩))

end Systems

end Nechiporuk
