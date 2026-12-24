import Bisection.Rule.Definition

/-! # The labels in a branch

Deleting an edge leaves two branches, each of which is an infinite binary tree. -/

namespace Bisection

instance : Fintype Label := ⟨{.pinnedBlue, .blue, .red, .pinnedRed}, fun l => by cases l <;> simp⟩

instance : MeasurableSpace Label := ⊤

instance : DiscreteMeasurableSpace Label := ⟨fun _ => trivial⟩

/-- The labels in a branch. A vertex is named by the turns that lead to it, and `t []` is the label at the top. -/
abbrev Branch := List Bool → Label

/-- One of the two branches behind the top vertex. -/
def Branch.child (t : Branch) (b : Bool) : Branch := fun p => t (b :: p)

@[fun_prop] theorem Branch.measurable_child (b : Bool) : Measurable fun t : Branch => t.child b :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The branches whose top vertex has the label `l`, with the events `A` and `B` behind it. -/
def Branch.node (l : Label) (A B : Set Branch) : Set Branch := {t | t [] = l ∧ t.child false ∈ A ∧ t.child true ∈ B}

theorem Branch.measurableSet_node (l : Label) {A B : Set Branch} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (node l A B) :=
  have top : Measurable fun t : Branch => t [] := measurable_pi_apply _
  (top (.singleton l)).inter ((measurable_child false hA).inter (measurable_child true hB))

/-- The branch with the label `l` at the top and the two given branches behind it. -/
def Branch.join (l : Label) (t' t'' : Branch) : Branch
  | [] => l
  | false :: p => t' p
  | true :: p => t'' p

@[fun_prop] theorem Branch.measurable_join {Ω : Type} [MeasurableSpace Ω] {l : Ω → Label} {t' t'' : Ω → Branch}
    (hl : Measurable l) (h' : Measurable t') (h'' : Measurable t'') : Measurable fun a => join (l a) (t' a) (t'' a) :=
  Measurable.of_eval fun
    | [] => hl
    | false :: p => h'.eval
    | true :: p => h''.eval

/-- The labels `ℓ` in the branch of the arc `(u, i)`, which is the side of `u`. -/
def branch (ℓ : Vertex → Label) : Vertex → Fin 3 → Branch
  | u, _, [] => ℓ u
  | u, i, false :: p => branch ℓ (u.step (i + 1)) (i + 1) p
  | u, i, true :: p => branch ℓ (u.step (i + 2)) (i + 2) p

variable (ℓ : Vertex → Label) (u : Vertex) (i : Fin 3)

@[simp] theorem branch_nil : branch ℓ u i [] = ℓ u := rfl

@[simp] theorem branch_child_false : (branch ℓ u i).child false = branch ℓ (u.step (i + 1)) (i + 1) := rfl

@[simp] theorem branch_child_true : (branch ℓ u i).child true = branch ℓ (u.step (i + 2)) (i + 2) := rfl

@[fun_prop] theorem measurable_branch : Measurable fun ℓ => branch ℓ u i := by
  refine Measurable.of_eval fun p => ?_
  induction p generalizing u i with
  | nil => exact measurable_pi_apply u
  | cons b p ih => cases b <;> exact ih _ _

end Bisection
