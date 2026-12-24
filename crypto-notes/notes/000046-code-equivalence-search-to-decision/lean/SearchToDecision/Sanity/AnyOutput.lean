import SearchToDecision.Solvers.Repetition

/-!
# A solver gains nothing from malformed outputs

Our solvers write a monomial map on every input, while a circuit in the paper may write any string when it fails. This makes no
difference: a circuit of polynomial size reads a string as a monomial map, and puts some map in the place of a malformed string.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F ι : Type} [Field F] [Fintype F] [Bits F] [Fintype ι] [DecidableEq ι] {n k : ℕ}

/-- To read a field element, compare the string with the strings of all elements. -/
theorem Machine.reads_element (M : Machine F) [M.Fits F] :
    ∃ read : (Idx F → F2) → F, M.Poly read 10 ∧ ∀ a, read (bits a) = a := by
  classical
  have := M.faithful
  have test (a : F) : M.Poly (fun w => decide (w = bits a)) 2 :=
    ⟨(HasCirc.decideEq (s := 0) (t := 0) IsProj.id.hasCirc (IsProj.const _).hasCirc).mono
      (by simpa [card_idx, sq] using Nat.mul_le_mul (Nat.le_of_succ_le M.three_le_size) M.len_le_size)⟩
  exact ⟨_, (Poly.sum fun a => (test a).isTrue.ite (.const a) (.const 0)).mono, fun a => by simp [Faithful.inj.eq_iff]⟩

theorem Machine.reads_monomialMap (M : Machine F) [M.Fits F] [M.Fits ι] :
    ∃ read : (Idx (MonomialMap F ι) → F2) → MonomialMap F ι, M.Poly read 23 ∧ ∀ g, (read (bits g)).matrix = g.matrix := by
  obtain ⟨read, small, correct⟩ := M.reads_element
  let entries (w : Idx (MonomialMap F ι) → F2) : Matrix ι ι F := of fun i j => read fun b => w ⟨i, j, b⟩
  have reads : M.Poly entries 12 := .of_entries fun i j => small.after_wiring (.pi fun b => .apply _)
  exact ⟨_, Machine.poly_invFun_matrix.comp reads, fun g =>
    have same : entries (bits g) = g.matrix := Matrix.ext fun i j => correct (g.matrix i j)
    (Function.invFun_eq ⟨g, same.symm⟩).trans same⟩

/-- A circuit that outputs strings, and with probability `p` the string of an equivalence, gives a solver in our sense. -/
theorem solvable_of_any_output [Faithful F] {A : Input F n k → Idx (MonomialMap F (Fin n)) → F2} {S : ℕ} {p : ℝ}
    (size : HasCirc A S)
    (chance : p ≤ (equivalentCodes F n k).pr fun pair => ∃ g, A (present k pair) = bits g ∧ g.image pair.1 = pair.2) :
    Solvable F n k (S + (n + 2 * card F + len F) ^ 23) p := by
  let M : Machine F := { Query := Unit, oracle := fun _ => true, width := n + card F, faithful := inferInstance }
  have : M.Fits F := ⟨Nat.le_add_left ..⟩
  have : M.Fits (Fin n) := ⟨by simp [M]⟩
  obtain ⟨read, small, correct⟩ := M.reads_monomialMap (ι := Fin n)
  refine ⟨fun x => read (A x), (small.hasCirc.comp size).mono (Nat.le_floor (le_of_eq ?_)), chance.trans (Law.pr_mono _ ?_)⟩
  · push_cast [Machine.size, M]
    rw [add_comm, two_mul, ← add_assoc]
  · rintro pair ⟨g, output, solves⟩
    simpa only [output, MonomialMap.image, correct] using solves

end SearchToDecision
