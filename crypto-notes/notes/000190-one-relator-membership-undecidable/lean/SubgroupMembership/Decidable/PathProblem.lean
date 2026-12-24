import SubgroupMembership.Background.Drawings

/-!
# The path problem

The algorithms solve a problem that is a little more general than subgroup membership: given a finite drawing, is there
a path between two given points that spells a given element?
-/

namespace SubgroupMembership

open Complexity
open FreeGroup (evalWord)

variable {G : Type} [Group G] {n : ℕ}

/-- An arrow as an algorithm sees it: its ends are numbers and its label is a word. -/
abbrev Arrow (n : ℕ) : Type := ℕ × Word n × ℕ

/-- The drawing that a list of arrows describes. -/
def drawingOf {α : Type} (x : α → G) (arrows : List (ℕ × List (α × Bool) × ℕ)) : Drawing G ℕ :=
  {e | ∃ w, (e.1, w, e.2.2) ∈ arrows ∧ evalWord x w = e.2.1}

/-- The pairs `(arrows, (p, w, q))` such that some path from `p` to `q` spells the value of `w`. -/
def pathProblem (x : Fin n → G) : Set (List (Arrow n) × Arrow n) :=
  {i | Path (drawingOf x i.1) i.2.1 (evalWord x i.2.2.1) i.2.2.2}

variable (G) in
/-- The path problem is decidable, for words in any finitely many elements. -/
def HasDecidablePaths : Prop := ∀ (n : ℕ) (x : Fin n → G), IsDecidable (pathProblem x)

/-- The drawing with one point, and with a loop for each word, spells the subgroup that the words generate. -/
theorem loops_bouquet (x : Fin n → G) (words : List (Word n)) :
    loops (drawingOf x (words.map fun h => (0, h, 0))) 0 = Subgroup.closure (evalWord x '' {h | h ∈ words}) := by
  have sound {p g q} (path : Path (drawingOf x (words.map fun h => (0, h, 0))) p g q) :
      g ∈ Subgroup.closure (evalWord x '' {h | h ∈ words}) := by
    induction path with
    | arrow h =>
      obtain ⟨w, mem, eq⟩ := h
      obtain ⟨_, given, ⟨⟩⟩ := List.mem_map.1 mem
      exact Subgroup.subset_closure ⟨w, given, eq⟩
    | refl => exact one_mem _
    | symm _ ih => exact inv_mem ih
    | trans _ _ ih ih' => exact mul_mem ih ih'
  refine le_antisymm (fun g => sound) ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨w, mem, rfl⟩
  exact Path.arrow ⟨w, List.mem_map.2 ⟨w, mem, rfl⟩, rfl⟩

/-- Subgroup membership is the path problem of a drawing with one point. -/
theorem HasDecidablePaths.subgroupMembership [fg : Group.FG G] (h : HasDecidablePaths G) :
    HasDecidableSubgroupMembership G := by
  obtain ⟨n, ⟨x⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 fg
  refine ⟨n, x, computablePred_iff_isDecidable.2 ((h n x.val).of_reduces ?_)⟩
  exact ⟨fun p => (p.2.map fun h => (0, h, 0), 0, p.1, 0), by computable,
    fun p => (SetLike.ext_iff.1 (loops_bouquet x.val p.2) _).symm⟩

end SubgroupMembership
