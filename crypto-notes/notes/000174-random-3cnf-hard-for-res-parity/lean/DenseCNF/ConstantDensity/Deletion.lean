import Mathlib
import Shared.ProofSystems.Algebraic.DerivedRules
import Shared.ProofSystems.Expansion.Basic
/-!
# Deleting variables from a CNF

An assignment to some variables turns each clause into a true clause, or into the clause with these variables deleted.
-/
namespace DenseCNF.Sparse
open ProofSystems PolynomialCalculus
variable {V : Type} [DecidableEq V] {Φ Ψ : CNF V} {T : Finset V}

/-- The clause `C` without its literals on the variables of `T`. -/
def shorten (T : Finset V) (C : Clause V) : Clause V := C.filter (·.1 ∉ T)

/-- The paper's `Φ_T`: the literals on the variables of `T` are deleted from all clauses. -/
def delete (T : Finset V) (Φ : CNF V) : CNF V := Φ.map (shorten T)

theorem vars_delete : (delete T Φ).vars = Φ.vars \ T := by
  ext v
  simp only [Finset.mem_sdiff, CNF.mem_vars, delete, List.mem_map, exists_exists_and_eq_and, Clause.mem_vars, shorten,
    List.mem_filter]
  grind

theorem widthAtMost_delete {k : ℕ} (h : Φ.WidthAtMost k) : (delete T Φ).WidthAtMost k :=
  List.forall_mem_map.2 fun C hC => (List.length_filter_le _ _).trans (h C hC)

/-- Giving the variables of `T` the values `a` turns a derivation from `Φ` into one from what is left of `Φ`. -/
theorem derives_restrict {K : Type} [Field K] {D : ℕ} {f : (V → Bool) → K} (h : Derives K Φ D f)
    (width : Φ.WidthAtMost D) (a : V → Bool) (left : ∀ C ∈ Φ, (∃ l ∈ C, l.1 ∈ T ∧ a l.1 = l.2) ∨ shorten T C ∈ Ψ) :
    Derives K Ψ D fun x => f (T.piecewise a x) := by
  refine h.comp (π := fun x => T.piecewise a x) (fun v => ?_) fun C hC => ?_
  · by_cases hv : v ∈ T
    · exact .inl ⟨a v, fun _ => ite_eq_left hv⟩
    · exact .inr ⟨v, fun _ => ite_eq_right hv⟩
  have holds (x) : C.Holds (T.piecewise a x) ↔ (∃ l ∈ C, l.1 ∈ T ∧ a l.1 = l.2) ∨ (shorten T C).Holds x := by
    simp only [Clause.Holds, shorten, List.mem_filter, Finset.piecewise]
    grind
  by_cases satisfied : ∃ l ∈ C, l.1 ∈ T ∧ a l.1 = l.2
  · exact Derives.zero.congr fun x => (ite_eq_left ((holds x).2 (.inl satisfied))).symm
  · refine (Derives.of_mem ((left C hC).resolve_left satisfied) ((List.length_filter_le _ _).trans (width C hC))).congr
      fun x => ?_
    classical exact if_congr ((holds x).trans (or_iff_right satisfied)).symm rfl rfl

end DenseCNF.Sparse
