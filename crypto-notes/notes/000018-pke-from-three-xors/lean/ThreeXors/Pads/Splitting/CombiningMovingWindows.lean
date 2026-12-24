import ThreeXors.Pads.Splitting.MovingWindows

/-! # Gluing rules and tables

A statement about fixed windows extends to moving ones: fix the coordinates in the set R that the windows depend on, and
glue the results for all their values. This file glues rules (`IsRule.glue`) and blind tables (`IsRule.free_glue`), as
at the end of the proof of Proposition 18.20. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset Pke.Keys

variable {X : Type} [DecidableEq X] {R G : Finset X}

/-- The point `x[R ← w]`, which has the string `w` on `R` and agrees with `x` elsewhere. -/
def overwrite (R : Finset X) (w : R → F2) (x : X → F2) : X → F2 := fun c => if h : c ∈ R then w ⟨c, h⟩ else x c

theorem overwrite_of_notMem (w : R → F2) (x : X → F2) {c : X} (h : c ∉ R) : overwrite R w x c = x c := dite_eq_right h

@[simp] theorem restrict_overwrite (w : R → F2) (x : X → F2) : R.restrict (overwrite R w x) = w :=
  funext fun c => dite_eq_left c.2

theorem overwrite_restrict_of_mem (x y : X → F2) {c : X} (h : c ∈ R) : overwrite R (R.restrict x) y c = x c :=
  dite_eq_left h

@[simp] theorem overwrite_restrict (x : X → F2) : overwrite R (R.restrict x) x = x :=
  funext fun _ => dite_eq_iff'.2 ⟨fun _ => rfl, fun _ => rfl⟩

omit [DecidableEq X] in
/-- A change inside `G` is not seen on a set that is disjoint from `G`. -/
theorem restrict_eq_of_disjoint (h : Disjoint R G) {x x' : X → F2} (e : ∀ c ∉ G, x c = x' c) :
    R.restrict x = R.restrict x' := funext fun c => e c (disjoint_left.1 h c.2)

variable {L : Type} {P : Finset X}

/-- Rules, one for each string on `R`, glue to a rule that also reads `R`. -/
theorem IsRule.glue {D : (R → F2) → L → (X → F2) → Finset X} (h : ∀ w, IsRule G P (D w)) :
    IsRule (R ∪ G) P fun l x => D (R.restrict x) l x where
  reads l x x' e := by
    have : R.restrict x = R.restrict x' := funext fun c => e c (mem_union_left _ c.2)
    simp only [this]
    exact (h _).reads l x x' fun c hc => e c (mem_union_right _ hc)
  subset l x := (h _).subset l x
  disjoint x := (h _).disjoint x

/-- If a function is blind to a glued window, then after the string `w` is written on `R` it is blind to the window for
`w`. -/
theorem Free.overwrite {α : Type} {D : (R → F2) → (X → F2) → Finset X} (hD : ∀ w, Reads G (D w)) (hRG : Disjoint R G)
    {T : (X → F2) → α} (h : Free (fun x => D (R.restrict x) x) T) (w : R → F2) :
    Free (D w) fun x => T (overwrite R w x) := fun x x' e => h _ _ fun c hc => by
  by_cases hR : c ∈ R
  · simp only [Node.overwrite, dite_eq_left hR]
  · rw [overwrite_of_notMem _ _ hR, overwrite_of_notMem _ _ hR]
    refine e c fun hc' => hc ?_
    beta_reduce
    rwa [restrict_overwrite, hD w _ x fun c hc => overwrite_of_notMem _ _ (disjoint_right.1 hRG hc)]

/-- Tables, one for each string on `R` and each blind to the window at that string, glue to a table that is blind to the
moving window. -/
theorem IsRule.free_glue {H : L → (X → F2) → Finset X} (hH : IsRule R G H) (hRG : Disjoint R G) {l : L}
    {g : (R → F2) → Table X} (hg : ∀ w, g w ∈ Bl (H l (overwrite R w 0))) :
    Free (H l) fun x => g (R.restrict x) x := fun x x' e => by
  simp only [← restrict_eq_of_disjoint hRG fun c hc => e c fun hc' => hc (hH.subset l x hc')]
  refine hg _ x x' ?_
  rwa [hH.reads l _ x fun c => overwrite_restrict_of_mem x 0]

end Pke.BiasedNoise.Node
