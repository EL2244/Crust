import KRW.Inversion.Systems
import Shared.Complexity.Definitions.BranchingProgram

/-!
# One inversion runs a branching program (Lemma 8.3(c))

The value at a node is the value at the node that comes next, and this is a triangular system. Only oblivious programs are
needed.
-/

noncomputable section

namespace KRW

open Complexity Matrix

variable {ι S : Type} [Finite ι] [Fintype S] {u : ℕ} {M : Measure}

/-- A condition on one variable is a literal or a constant. -/
theorem Measure.Decides.of_var (i : ι) (P : Bool → Prop) : M.Decides 0 fun x : ι → Bool => P (x i) := by
  by_cases same : P true ↔ P false
  · exact (Decides.const le_rfl (P true)).congr fun x => by cases x i <;> simp [same]
  by_cases h : P true
  · exact (Decides.var i).congr fun x => by cases x i <;> simp_all
  · exact (Decides.var i).not.congr fun x => by cases x i <;> simp_all

/-- **Lemma 8.3(c).** The function of a branching program with at most `2ᵘ` nodes costs at most `Δ(u)`. -/
theorem of_program_le_Δ (B : ObliviousProgram ι S) (start : S) (accept : S → Bool)
    (small : (B.length + 1) * Fintype.card S ≤ 2 ^ u) : M.of (fun x => accept (B.run x start)) ≤ Δ M u := by
  classical
  let pos : Fin (B.length + 1) × S ↪ Fin (2 ^ u) :=
    (((Equiv.refl _).prodCongr (Fintype.equivFin S)).trans finProdFinEquiv).toEmbedding.trans (Fin.castLEEmb small)
  let edge (x : ι → Bool) : Matrix (Fin (B.length + 1) × S) (Fin (B.length + 1) × S) F2 := of fun v v' =>
    if h : v.1.1 < B.length then if (⟨v.1.1 + 1, by omega⟩, B[v.1.1].2 (x B[v.1.1].1) v.2) = v' then 1 else 0 else 0
  let sink (v : Fin (B.length + 1) × S) : F2 := if v.1.1 < B.length then 0 else toF2 (accept v.2)
  let value (x : ι → Bool) (v : Fin (B.length + 1) × S) : F2 := toF2 (accept (ObliviousProgram.run (B.drop v.1.1) x v.2))
  have literal : M.Computes 0 edge := .matrix le_rfl fun v v' => by
    by_cases h : v.1.1 < B.length
    · exact Measure.Decides.computes
        ((Measure.Decides.of_var B[v.1.1].1 fun b => (⟨v.1.1 + 1, by omega⟩, B[v.1.1].2 b v.2) = v').congr (by simp [edge, h]))
    · exact (Measure.Computes.const le_rfl 0).congr (by simp [edge, h])
  have later (x : ι → Bool) (v v' : Fin (B.length + 1) × S) (le : pos v' ≤ pos v) : edge x v v' = 0 := by
    refine dite_eq_right_iff.2 fun h => ite_eq_right ?_
    rintro rfl
    have le : _ + Fintype.card S * (v.1.1 + 1) ≤ (Fintype.equivFin S v.2).1 + Fintype.card S * v.1.1 := le
    rw [Nat.mul_succ] at le
    omega
  have system (x : ι → Bool) (v : Fin (B.length + 1) × S) : value x v = sink v + edge x v ⬝ᵥ value x := by
    by_cases h : v.1.1 < B.length
    · simp only [sink, edge, of_apply, dotProduct, h, ite_true, dite_eq_left, zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, value]
      rw [List.drop_eq_getElem_cons h]
      rfl
    · simp [sink, edge, value, dotProduct, h, List.drop_of_length_le (not_lt.1 h), ObliviousProgram.run]
  have solved := computes_of_triangular pos literal (.const le_rfl sink) later system
  exact Measure.of_le_iff.2 ((solved.apply (0, start)).eq_one.congr fun _ => toF2_eq_one)

end KRW
