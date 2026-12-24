import CircuitBounds.Basics.Projections
/-!
# Decision trees, and how they represent DNFs

A tree may query constants, and may query a variable twice. A projection can then be applied at each node, and it sends the
branches of a tree to those of its image.
-/
namespace CircuitBounds
variable {V V' : Type}

inductive Tree (V : Type)
  | leaf (b : Bool)
  | query (a : Atom V) (next : Bool → Tree V)

namespace Tree

def height : Tree V → ℕ
  | leaf _ => 0
  | query _ next => max (next false).height (next true).height + 1

/-- `T.Branch β b`: the term `β` lists the answers along a path to a leaf with the label `b`. -/
inductive Branch : Tree V → Term V → Bool → Prop
  | leaf (b) : Branch (leaf b) [] b
  | query {a next β b} (answer : Bool) : Branch (next answer) β b → Branch (query a next) (a.is answer :: β) b

variable {T : Tree V} {β β' : Term V} {b b' : Bool}

theorem height_next_lt (a : Atom V) (next : Bool → Tree V) (c : Bool) : (next c).height < (query a next).height := by
  cases c <;> simp only [height] <;> omega

theorem Branch.length_le (h : T.Branch β b) : β.length ≤ T.height := by
  induction h with
  | leaf => exact le_rfl
  | query c _ ih => exact lt_of_le_of_lt ih (height_next_lt _ _ c)

/-- An assignment follows only one branch. -/
theorem Branch.label_eq (h : T.Branch β b) (h' : T.Branch β' b') {y : V → Bool} (hy : β.Holds y) (hy' : β'.Holds y) :
    b = b' := by
  induction h generalizing β' with
  | leaf => cases h'; rfl
  | query c _ ih =>
    cases h' with
    | query c' rest =>
      simp only [Term.holds_cons, Atom.eval_is, beq_iff_eq] at hy hy'
      obtain rfl : c = c' := hy.1.symm.trans hy'.1
      exact ih rest hy.2 hy'.2

/-- Run `T`, and go on with `next b` if its result is `b`. -/
def bind (T : Tree V) (next : Bool → Tree V) : Tree V := match T with
  | leaf b => next b
  | query a children => query a fun c => (children c).bind next

theorem height_bind_le (T : Tree V) {next : Bool → Tree V} {D : ℕ} (h : ∀ b, (next b).height ≤ D) :
    (T.bind next).height ≤ T.height + D := by
  induction T with
  | leaf b => simpa [bind, height] using h b
  | query a children ih =>
    have := ih false
    have := ih true
    simp only [bind, height]
    omega

theorem branch_bind {next : Bool → Tree V} :
    (T.bind next).Branch β b ↔ ∃ γ c δ, T.Branch γ c ∧ (next c).Branch δ b ∧ β = γ ++ δ := by
  constructor
  · induction T generalizing β with
    | leaf c => exact fun h => ⟨[], c, β, .leaf c, h, rfl⟩
    | query a children ih =>
      intro h
      cases h with
      | query answer h =>
        obtain ⟨γ, c, δ, first, second, rfl⟩ := ih answer h
        exact ⟨_, c, δ, .query answer first, second, rfl⟩
  · rintro ⟨γ, c, δ, first, second, rfl⟩
    induction first with
    | leaf => exact second
    | query answer _ ih => exact .query answer (ih second)

def project (ρ : Projection V' V) : Tree V' → Tree V
  | leaf b => leaf b
  | query a next => query (a.project ρ) fun c => (next c).project ρ

@[simp] theorem height_project (ρ : Projection V' V) (T : Tree V') : (T.project ρ).height = T.height := by
  induction T <;> simp [project, height, *]

theorem branch_project {ρ : Projection V' V} {T : Tree V'} :
    (T.project ρ).Branch β b ↔ ∃ γ, T.Branch γ b ∧ γ.project ρ = β := by
  constructor
  · induction T generalizing β with
    | leaf c => intro h; cases h; exact ⟨[], .leaf _, rfl⟩
    | query a next ih =>
      intro h
      cases h with
      | query answer h =>
        obtain ⟨γ, branch, rfl⟩ := ih answer h
        exact ⟨_, .query answer branch, by simp [Term.project]⟩
  · rintro ⟨γ, branch, rfl⟩
    induction branch with
    | leaf => exact .leaf _
    | query answer _ ih =>
      rw [Term.project, List.map_cons, Atom.project_is]
      exact .query answer ih

end Tree

/-- **Definition 10.1.** The tree computes the DNF, except that in ruling out a term it may rely on one constraint. -/
structure Tree.WeaklyRepresents (T : Tree V) (Ψ : Constraints V) (F : DNF V) : Prop where
  one : ∀ β, T.Branch β true → ∃ θ ∈ F, ∀ y, β.Holds y → θ.Holds y
  zero : ∀ β, T.Branch β false → ∀ θ ∈ F, Ψ.OneImplies fun y => β.Holds y → ¬θ.Holds y

/-- A few questions settle the DNF: some tree of height at most `D` weakly represents it. -/
def DNF.IsSimple (F : DNF V) (Ψ : Constraints V) (D : ℕ) : Prop := ∃ T : Tree V, T.height ≤ D ∧ T.WeaklyRepresents Ψ F

end CircuitBounds
