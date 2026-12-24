import CircuitBounds.Switching.LongPaths
import CircuitBounds.Switching.Questions
/-!
# The canonical decision tree (Section 12.1)

Nothing is random here. The records are given, so each variable of the DNF is a known function of the content of one cell.
If the canonical procedure has no long path, the tree that simulates it weakly represents the DNF.
-/
noncomputable section
namespace CircuitBounds.Switching
open Finset
variable {V V' C : Type} {Ψ : Constraints V} {F : DNF V'} {ρ : Projection V' V}

/-- Let each variable `z` be the function `fn z` of the content of the cell `place z`. A candidate is valid if the contents
that it proposes make a term true. -/
def Candidate.Valid (F : DNF V') (place : V' → C) (fn : V' → Content → Bool) (c : Candidate C) : Prop :=
  ∃ θ ∈ F, (∀ z b, .lit z b ∈ θ → place z ∈ c.cells) ∧ Term.Holds θ fun z => fn z (c.content (place z))

/-- The literals of a term can be checked one at a time, once its constants are known to be true. -/
theorem term_holds {θ : Term V'} {x x' : V' → Bool} (constants : θ.Holds x') (literals : ∀ z b, .lit z b ∈ θ → x z = b) :
    θ.Holds x
  | .const _, mem => constants _ mem
  | .lit z b, mem => by simp [literals z b mem]

theorem literal_of_holds {θ : Term V'} {x : V' → Bool} (h : θ.Holds x) {z : V'} {b : Bool} (mem : .lit z b ∈ θ) :
    x z = b := by
  simpa using h _ mem

/-- Under `ρ`, each variable of `F` is a function of the content of one cell, given the constraint of that cell. A fixed
cell counts here as a free cell whose content happens to be constant. -/
structure Cellwise (C : Type) (Ψ : Constraints V) (F : DNF V') (ρ : Projection V' V) where
  cell : C → FreeCell Ψ
  place : V' → C
  fn : V' → Content → Bool
  reads : ∀ θ ∈ F, ∀ z b, .lit z b ∈ θ →
    ∀ y, (cell (place z)).constraint y → ρ.values y z = fn z ((cell (place z)).content y)

namespace Cellwise
variable (M : Cellwise C Ψ F ρ) {U : Finset C} {x : C → Content} {k h D : ℕ} {all : List (Candidate C)}

/-- What the tree has found out: outside `U`, the cells have the contents `x` and their constraints hold. -/
def Knows (U : Finset C) (x : C → Content) (y : V → Bool) : Prop :=
  ∀ v ∉ U, (M.cell v).constraint y ∧ (M.cell v).content y = x v

/-- The output 1: all cells of a valid candidate are known, and agree with it. -/
theorem accept {c : Candidate C} (valid : c.Valid F M.place M.fn) (agrees : c.Agrees U x) (known : ∀ v ∈ c.cells, v ∉ U) :
    SimpleGiven Ψ (F.project ρ) (M.Knows U x) D := by
  obtain ⟨θ, hθ, inside, holds⟩ := valid
  refine .accept ⟨θ, hθ, rfl⟩ fun y knows => (Term.holds_project ..).2 (term_holds holds fun z b mem => ?_)
  have hv := inside z b mem
  obtain ⟨constraint, content⟩ := knows _ (known _ hv)
  rw [M.reads θ hθ z b mem y constraint, content, agrees _ hv (known _ hv)]
  exact literal_of_holds holds mem

variable [DecidableEq C]

/-- The output 0: no valid candidate agrees with what is known. If no single constraint ruled out a term, each of its cells
would have a content that suits the term, and together these would form such a candidate. -/
theorem reject (narrow : ∀ θ ∈ F, θ.length ≤ k) (candidates : AllCandidates k all)
    (none : ∀ c ∈ all, c.Valid F M.place M.fn → ¬c.Agrees U x) : SimpleGiven Ψ (F.project ρ) (M.Knows U x) D := by
  refine .reject ?_
  rintro _ ⟨θ, hθ, rfl⟩
  by_contra alive
  have witness {Γ} (implied : Ψ.OneImplies Γ) : ∃ y, Γ y ∧ M.Knows U x y ∧ Term.Holds θ (ρ.values y) := by
    by_contra no
    exact alive (implied.mono fun y hΓ knows holds => no ⟨y, hΓ, knows, (Term.holds_project ..).1 holds⟩)
  choose y constraint knows holds using fun v => witness (M.cell v).implied
  obtain ⟨_, -, -, constants⟩ := witness (Γ := fun _ => True) (.inl fun _ => trivial)
  let cells := (θ.filterMap fun | .const _ => .none | .lit z _ => some (M.place z)).toFinset
  have inside (z b) (mem : .lit z b ∈ θ) : M.place z ∈ cells := List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, mem, rfl⟩)
  obtain ⟨c, hc, same, content⟩ := candidates.complete cells (fun v => (M.cell v).content (y v))
    ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (narrow θ hθ)))
  refine none c hc ⟨θ, hθ, same ▸ inside, term_holds constants fun z b mem => ?_⟩ fun v hv known => ?_
  · rw [content _ (inside z b mem), ← M.reads θ hθ z b mem _ (constraint _)]
    exact literal_of_holds (holds _) mem
  · rw [content v (same ▸ hv), (knows v v known).2]

/-- The tree, from the point at which the candidates `cs` are left. Each of the others has been dealt with: if it is valid
and agrees with what is known, then all its cells are known. -/
theorem simpleGiven (narrow : ∀ θ ∈ F, θ.length ≤ k) (candidates : AllCandidates k all) (cs : List (Candidate C))
    (dealtWith : ∀ c ∈ all, c ∉ cs → c.Valid F M.place M.fn → c.Agrees U x → ∀ v ∈ c.cells, v ∉ U)
    (short : longPaths (Candidate.Valid F M.place M.fn) cs h U x = 0) :
    SimpleGiven Ψ (F.project ρ) (M.Knows U x) (3 * h) := by
  induction cs generalizing h U x with
  | nil =>
    by_cases found : ∃ c ∈ all, c.Valid F M.place M.fn ∧ c.Agrees U x
    · obtain ⟨c, hc, valid, agrees⟩ := found
      exact M.accept valid agrees (dealtWith c hc (by simp) valid agrees)
    · exact M.reject narrow candidates fun c hc valid agrees => found ⟨c, hc, valid, agrees⟩
  | cons c cs ih =>
    obtain _ | h := h
    · simp at short
    rw [longPaths] at short
    split_ifs at short with survives known
    · exact M.accept survives.1 survives.2 fun v hv hU => notMem_empty v (known ▸ mem_inter.2 ⟨hv, hU⟩)
    · -- Query the unknown cells of `c`. Whatever the answers are, no long path follows.
      have short (a) := sum_eq_zero_iff.1 short a (mem_univ a)
      have few : h + 1 - #(c.cells ∩ U) ≠ 0 := fun e => by simpa [e] using short default
      refine (SimpleGiven.askCells (D := 3 * (h + 1 - #(c.cells ∩ U))) M.cell (c.cells ∩ U) fun a => ?_).le (by omega)
      refine (ih (fun c' hc' later valid agrees v hv => ?_) (short fun v => a v)).mono fun y ⟨before, now⟩ v hv => ?_
      · obtain rfl | other := eq_or_ne c' c
        · simp [hv]
        · have before : c'.Agrees U x := fun u hu known => by
            simpa [Function.updateFinset, known] using agrees u hu (by simp [known])
          simp [dealtWith c' hc' (by simp [other, later]) valid before v hv]
      · unfold Function.updateFinset
        split_ifs with queried
        exacts [now v queried, before v fun hU => hv (mem_sdiff.2 ⟨hU, queried⟩)]
    · refine ih (fun c' hc' later valid agrees => dealtWith c' hc' ?_ valid agrees) short
      exact fun mem => (List.mem_cons.1 mem).elim (fun e => survives (e ▸ ⟨valid, agrees⟩)) later

end Cellwise

/-! ## The tree for a table of records -/

variable {B Pos Tag : Type}

/-- Which candidates are valid depends on the tags of their cells, and on nothing else that is random. -/
def validFor (F : DNF V') (reading : V' → Reading B Pos Tag) (tag : B × Pos → Tag) : Candidate (B × Pos) → Prop :=
  Candidate.Valid F (fun z => (reading z).cell) fun z => (reading z).fn (tag (reading z).cell)

theorem validFor_local {reading : V' → Reading B Pos Tag} {tag tag' : B × Pos → Tag} {c : Candidate (B × Pos)}
    (same : ∀ v ∈ c.cells, tag v = tag' v) : validFor F reading tag c → validFor F reading tag' c := by
  rintro ⟨θ, hθ, inside, holds⟩
  refine ⟨θ, hθ, inside, term_holds holds fun z b mem => ?_⟩
  simpa only [same _ (inside z b mem)] using literal_of_holds holds mem

/-- **Lemma 12.1.** If the procedure never queries `h` cells, a tree of height `3h` weakly represents the DNF. -/
theorem simple_of_no_long_path [Fintype B] [Fintype Pos] [DecidableEq B] [DecidableEq Pos] {k h : ℕ}
    {all : List (Candidate (B × Pos))} {reading : V' → Reading B Pos Tag} {z : Table B Pos Tag} {free : B → FreeCell Ψ}
    (narrow : ∀ θ ∈ F, θ.length ≤ k) (candidates : AllCandidates k all)
    (reads : ∀ θ ∈ F, ∀ v b, .lit v b ∈ θ → (reading v).Gives z free (ρ.values · v))
    (short : z.longPaths (validFor F reading) all h = 0) : (F.project ρ).IsSimple Ψ (3 * h) := by
  classical
  let M : Cellwise (B × Pos) Ψ F ρ :=
    { cell v := if z.IsFree v then free v.1 else .fixed (z.content v)
      place v := (reading v).cell
      fn v := (reading v).fn (z.tag (reading v).cell)
      reads θ hθ v b mem y := by
        split_ifs with isFree
        exacts [(reads θ hθ v b mem).ifFree isFree y, fun _ => (reads θ hθ v b mem).ifFixed isFree y] }
  refine (M.simpleGiven narrow candidates all (fun _ mem not => (not mem).elim) short).isSimple fun y v known => ?_
  have fixed : ¬z.IsFree v := fun isFree => known (mem_filter.2 ⟨mem_univ _, isFree⟩)
  simp [M, fixed, FreeCell.fixed]

end CircuitBounds.Switching
