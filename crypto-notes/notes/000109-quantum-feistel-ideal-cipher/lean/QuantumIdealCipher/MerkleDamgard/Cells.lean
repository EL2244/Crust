import QuantumIdealCipher.MerkleDamgard.Compression
import QuantumIdealCipher.MerkleDamgard.SparseTables
import QuantumSponge.Search
import QuantumSponge.Hashing.SpongeScheme
import Shared.Quantum.Permutation.Databases

/-! # Queries that touch one cell

The sponge project describes a call of its simulator as a reading: unpack the memory, add a value to the response, and
pack the memory again. This file says when a reading is a query to one cell. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Matrix Shared.Quantum
open QuantumSponge (Reading)
open scoped Kronecker
variable {Z A B M K : Type} [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

section
variable [AddCommGroup A] [AddCommGroup B]

theorem cellQuery_idle (y) (x : A × Option A) : cellQuery A y (false, x) = if y = (false, x) then 1 else 0 := by
  rcases y with ⟨_ | _, _⟩ <;> simp [cellQuery, ifSet, controlled_apply, Matrix.one_apply]

theorem cellQuery_active (y x : A × Option A) : cellQuery A (false, y) (true, x) = 0 := rfl

/-- A reading that decompresses one cell and adds its value acts as a query to that cell. -/
theorem query_apply_of_cell {r : Z → Reading M A} {z : Z} {memory : Option B → M} (before after : B → A)
    (unpacks : (r z).unpack * basisMap memory = basisMap memory * compression B)
    (adds : ∀ b cell, before b + (r z).value (memory cell) = after (b + cell.getD 0)) (y b cell) :
    Reading.query r y ((z, before b), memory cell) = ∑ x : B × Option B,
      if y = ((z, after x.1), memory x.2) then cellQuery B (true, x) (true, b, cell) else 0 := by
  let place (response : B → A) := basisMap fun x : B × Option B => ((z, response x.1), memory x.2)
  have unpack (response) : controlled (fun q : Z × A => (r q.1).unpack) * place response =
      place response * (1 : Op B) ⊗ₖ compression B := by
    rw [mul_basisMap] at unpacks ⊢
    ext ⟨q, m⟩ ⟨b, cell⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b fun _ other => by simp [other]]
    by_cases same : q = (z, response b)
    · simpa [place, controlled_apply, same, Matrix.mul_apply, basisMap_apply] using congrFun₂ unpacks m cell
    · simp [place, controlled_apply, same, basisMap_apply]
  have add : basisMap (fun x : (Z × A) × M => ((x.1.1, x.1.2 + (r x.1.1).value x.2), x.2)) * place before =
      place after * basisMap fun p : B × Option B => (p.1 + p.2.getD 0, p.2) := by
    simp only [place, basisMap_mul_basisMap, Function.comp_def, adds]
  have whole : Reading.query r * place before = place after * ((1 : Op B) ⊗ₖ compression B *
      basisMap (fun p : B × Option B => (p.1 + p.2.getD 0, p.2)) * (1 : Op B) ⊗ₖ compression B) := by
    rw [Reading.query, Matrix.mul_assoc, unpack, ← Matrix.mul_assoc, Matrix.mul_assoc (controlled _), add,
      ← Matrix.mul_assoc, unpack]
    simp only [Matrix.mul_assoc]
  rw [mul_basisMap] at whole
  refine (congrFun₂ whole y (b, cell)).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp [place, basisMap_apply, cellQuery, ifSet, controlled_apply]

/-- Of two cells, only the first is active. -/
theorem sum_first_active (E : (Bool × A × Option A) × Bool × B × Option B → Prop) [DecidablePred E] (x idle) :
    (∑ u, if E u then (cellQuery A ⊗ₖ cellQuery B) u ((true, x), false, idle) else 0) =
      ∑ x', if E ((true, x'), false, idle) then cellQuery A (true, x') (true, x) else 0 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single (false, idle) fun _ other => by simp [cellQuery_idle, other],
    Fintype.sum_prod_type]
  simp [cellQuery_idle, cellQuery_active]

/-- Of two cells, only the second is active. -/
theorem sum_second_active (E : (Bool × A × Option A) × Bool × B × Option B → Prop) [DecidablePred E] (idle x) :
    (∑ u, if E u then (cellQuery A ⊗ₖ cellQuery B) u ((false, idle), true, x) else 0) =
      ∑ x', if E ((false, idle), true, x') then cellQuery B (true, x') (true, x) else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (false, idle) fun _ other => by simp [cellQuery_idle, other],
    Fintype.sum_prod_type]
  simp [cellQuery_idle, cellQuery_active]

end

/-! ## The compressed oracle for a random function -/

variable [Nonempty A] {E : Finset (K × A)}

theorem isDatabase_of_isTable (table : IsTable E) : (IdealOracle.function K A).IsDatabase E := by
  have value (x : K) : ∃ a, ∀ a', (x, a') ∈ E → a = a' := by
    by_cases defined : ∃ a, (x, a) ∈ E
    · exact defined.imp fun a mem a' mem' => table _ mem _ mem' rfl
    · exact ⟨Classical.arbitrary A, fun a mem => (defined ⟨a, mem⟩).elim⟩
  choose f agrees using value
  exact ⟨f, fun e mem => agrees e.1 e.2 mem⟩

/-- For a random function, compressing a database at a point is compressing one cell. -/
theorem compress_mul_cell (table : IsTable E) (k : K) :
    (IdealOracle.function K A).compress k * basisMap (setAt E (some k)) =
      basisMap (setAt E (some k)) * compression A := by
  classical
  let O := IdealOracle.function K A
  have database (cell) : O.IsDatabase (setAt E (some k) cell) := isDatabase_of_isTable (isTable_setAt table)
  have undefined : ¬ O.Defined k (setAt E (some k) none) := fun ⟨a, (mem : (k, a) ∈ _)⟩ => by simp [mem_setAt] at mem
  have inserted (a) : insert (O.entry k a) (setAt E (some k) none) = setAt E (some k) (some a) := rfl
  have all : O.answers k (setAt E (some k) none) = .univ :=
    Finset.eq_univ_of_forall fun a => IdealOracle.mem_answers.2 (database (some a))
  have forgets : ∀ cell, O.forget k (setAt E (some k) cell) = setAt E (some k) none
    | none => IdealOracle.forget_of_not_defined undefined
    | some _ => IdealOracle.IsDatabase.forget_insert (database (some _)) undefined
  refine mul_basisMap_eq (setAt_injective E k) (fun cell' cell => ?_) fun I cell nonzero => ?_
  · refine .trans ?_ (congrFun (mulVec_ket (compressAlong (O.forget k)) _) _)
    rw [compressAlong_mulVec (O.forget_forget k), forgets,
      ite_eq_left (IdealOracle.extensions_forget_nonempty.2 ⟨database none, undefined⟩),
      IdealOracle.sum_extensions_forget undefined, IdealOracle.extensionAmp_forget undefined, all]
    cases cell <;> cases cell' <;> simp [inserted, ket_def, (setAt_injective E k).eq_iff, compression, ketbra_apply,
      uniformCell, uniformKet, Matrix.one_apply]
  · have fibre : O.forget k I = setAt E (some k) none :=
      (not_not.1 (mt (compressAlong_apply_of_ne (O.forget_forget k)) nonzero)).trans (forgets cell)
    by_cases base : I = setAt E (some k) none
    · exact ⟨none, base.symm⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (IdealOracle.extensions_forget undefined ▸ mem_extensions.2 ⟨fibre, base⟩)
    exact ⟨some a, rfl⟩

end QuantumIdealCipher.MerkleDamgard
