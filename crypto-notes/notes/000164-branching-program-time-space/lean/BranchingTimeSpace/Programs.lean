import BranchingTimeSpace.Segments
import BranchingTimeSpace.Statements

/-!
# What programs can do

Upper bounds, which also test the model: one pass and one bit of space suffice for parity, one pass and `n` bits for
every function, and time `5N⁵` and two bits for the product (Section 4).
-/

namespace BranchingTimeSpace

open Finset

variable {ι : Type}

/-- The nodes may be the states of any memory of `S` bits. -/
theorem exists_program {V : Type} [Fintype V] (layers : List (Layer ι V)) (start : V) (output : V → Bit) {S : ℕ}
    (space : Fintype.card V ≤ 2 ^ S) :
    ∃ P : Program ι, P.RunsIn layers.length S ∧ ∀ x, P.eval x = output (run layers x start) := by
  have e := Fintype.equivFin V
  let numbered (layer : Layer ι V) : Layer ι (Fin (Fintype.card V)) :=
    ⟨fun v => layer.query (e.symm v), fun v b => e (layer.next (e.symm v) b)⟩
  have same (x v) : run (layers.map numbered) x (e v) = e (run layers x v) := by
    induction layers generalizing v with
    | nil => rfl
    | cons layer rest ih => rw [List.map_cons, run, run, ← ih]; simp [numbered]
  exact ⟨⟨_, e start, layers.map numbered, fun v => output (e.symm v)⟩,
    ⟨by simp, by rw [Real.rpow_natCast]; exact_mod_cast space⟩, fun x => by simp [Program.eval, same]⟩

/-- Time `n` and space 1 suffice for parity. -/
theorem parity_program [Fintype ι] : ∃ P : Program ι, P.RunsIn (Fintype.card ι) 1 ∧ ∀ x, P.eval x = ∑ i, x i := by
  let add (i : ι) : Layer ι Bit := ⟨fun _ => i, fun v b => v + b⟩
  have adds (l : List ι) (x v) : run (l.map add) x v = v + (l.map x).sum := by
    induction l generalizing v with
    | nil => simp [run]
    | cons i l ih => exact (ih _).trans (add_assoc ..)
  simpa [adds] using exists_program ((univ : Finset ι).toList.map add) 0 id (S := 1) (by simp)

/-- Time `n` and space `n` suffice for every function, so a lower bound must keep the space well below `n`. -/
theorem table_program [Fintype ι] (f : (ι → Bit) → Bit) :
    ∃ P : Program ι, P.RunsIn (Fintype.card ι) (Fintype.card ι) ∧ ∀ x, P.eval x = f x := by
  classical
  let store (i : ι) : Layer ι (ι → Bit) := ⟨fun _ => i, fun v b => Function.update v i b⟩
  have stores (l : List ι) (x v) : run (l.map store) x v = fun i => if i ∈ l then x i else v i := by
    induction l generalizing v with
    | nil => simp [run]
    | cons i l ih => exact (ih _).trans (funext fun j => by by_cases h : j = i <;> simp [store, h])
  simpa [stores] using exists_program ((univ : Finset ι).toList.map store) 0 f (S := Fintype.card ι) (by simp)

variable {N : ℕ}

/-- The first bit of the product is a polynomial with a monomial for each choice of one position in every block. -/
theorem prodBit_eq_sum [NeZero N] (β : FieldBasis N) (x : Input N) :
    prodBit β x = ∑ a : Fin 5 → Fin N, (∏ j, x (j, a j)) * β.coord 0 (∏ j, β (a j)) := by
  change β.coord 0 (∏ j, ∑ i, x (j, i) • β i) = _
  simp only [Fintype.prod_sum, map_sum, prod_smul, map_smul, smul_eq_mul]

/-- Five layers that add a monomial with the coefficient `c` to the first bit of the memory, using the second as scratch. -/
def addMonomial (a : Fin 5 → Fin N) (c : Bit) : List (Layer (Position N) (Bit × Bit)) :=
  let multiply (j : Fin 5) : Layer (Position N) (Bit × Bit) := ⟨fun _ => (j, a j), fun v b => (v.1, v.2 * b)⟩
  [⟨fun _ => (0, a 0), fun v b => (v.1, b)⟩, multiply 1, multiply 2, multiply 3, ⟨fun _ => (4, a 4), fun v b => (v.1 + v.2 * b * c, 0)⟩]

theorem constantSpaceProgram : ConstantSpaceProgram := by
  intro N _ β
  have adds (c : (Fin 5 → Fin N) → Bit) (l : List (Fin 5 → Fin N)) (x : Input N) (v : Bit) :
      run (l.flatMap fun a => addMonomial a (c a)) x (v, 0) = (v + (l.map fun a => (∏ j, x (j, a j)) * c a).sum, 0) := by
    induction l generalizing v with
    | nil => simp [run]
    | cons a l ih => rw [List.flatMap_cons, run_append, List.map_cons, List.sum_cons, ← add_assoc, ← ih, Fin.prod_univ_five]; rfl
  obtain ⟨P, runs, eval⟩ := exists_program
    ((univ : Finset (Fin 5 → Fin N)).toList.flatMap fun a => addMonomial a (β.coord 0 (∏ j, β (a j)))) (0, 0) Prod.fst
    (S := 2) (by simp)
  refine ⟨P, by simpa [addMonomial, mul_comm] using runs, funext fun x => ?_⟩
  rw [eval, adds, prodBit_eq_sum β]
  simp

end BranchingTimeSpace
