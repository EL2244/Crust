import BuiltCircuits.Parameters
import BuiltCircuits.Data.Sealed15
import BuiltCircuits.Data.Sealed24
import BuiltCircuits.Data.Standard15
import BuiltCircuits.Data.Standard24
/-! The kernel runs the checker for P on the prototype's circuits: those of the sealed-cell and standard-parts designs, with note trees of depth 48 and 57. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
noncomputable def sealed15 := open Sealed15 in input Sealed15.one blocks params marks Sealed15.rows Sealed15.fresh Sealed15.place
noncomputable def sealed24 := open Sealed24 in input Sealed24.one blocks params marks Sealed24.rows Sealed24.fresh Sealed24.place
noncomputable def standard15 := open Standard15 in input Standard15.one blocks params marks Standard15.rows Standard15.fresh Standard15.place
noncomputable def standard24 := open Standard24 in input Standard24.one blocks params marks Standard24.rows Standard24.fresh Standard24.place

abstract_steps checkP over req nw Cell.nc km Cell.kd
instance : Nonempty Cell.Gd := ⟨⟨0, 0, 0, []⟩⟩
/-- The checker accepts, whatever the rows Γ of the signature check. -/
def Accepted (p : List Nat) (i : Input) : Prop := ∀ Γ, (checkP (par p) Γ (entry p) i (tableB i.g)).toBool = true
theorem sealed15_ok : Accepted Sealed15.params sealed15 := forall_of_worst (by rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel)
theorem sealed24_ok : Accepted Sealed24.params sealed24 := forall_of_worst (by rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel)
theorem standard15_ok : Accepted Standard15.params standard15 := forall_of_worst (by rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel)
theorem standard24_ok : Accepted Standard24.params standard24 := forall_of_worst (by rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel)

/-- value_sound for the four circuits, with no check left: the values that the checker reads from an assignment that meets the constraints meet the relation of P. -/
theorem value_built {p i} (m : (p, i) ∈ [(Sealed15.params, sealed15), (Sealed24.params, sealed24), (Standard15.params, standard15), (Standard24.params, standard24)]) (Γ : Cell.Gd) :
    let P := par p; ∃ f x s, checkP P Γ (entry p) i (tableB i.g) = .ok ((f, x), s) ∧ ∀ w, i.Valid w →
      FrameOk P (entry p) (pub i w) (f.e w) ∧ PRel (E P Γ) (x w).1 (x w).2 ∧ PMore (x w).1 (x w).2 ∧ (f.e w).out = SealedCell.ev (E P Γ) (x w).1.Q ∧
      ∀ Q, All Q (PQ (E P Γ) (x w).1 (x w).2) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjP (E P Γ) Q (f.e w).root := by
  have a : Accepted p i := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [sealed15_ok, sealed24_ok, standard15_ok, standard24_ok]
  replace a := a Γ; intro P
  cases e : checkP P Γ (entry p) i (tableB i.g) with
  | error => rw [e] at a; cases a
  | ok r => exact ⟨r.1.1, r.1.2, r.2, rfl, fun w v => have h Q := value_sound (Q := Q) e v
      have k := h fun _ => True; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun Q => (h Q).2.2.2.2⟩⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.value_built
