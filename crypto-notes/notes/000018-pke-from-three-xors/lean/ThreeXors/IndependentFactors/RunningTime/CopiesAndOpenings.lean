import ThreeXors.IndependentFactors.CopyAndOpen.CombiningOpeningsAndSharings
import ThreeXors.IndependentFactors.CopyAndOpen.IntersectionsInCopyWindows
import ThreeXors.IndependentFactors.CopyAndOpen.SpacesOfAggregates
import ThreeXors.IndependentFactors.RunningTime.DataOfSharing
import ThreeXors.IndependentFactors.RunningTime.ListedFamiliesOfSpaces

/-! # The spaces of the aggregates of copies and openings

The aggregates of the copy of a plan (Definition 21.9) can be listed, and generators of their spaces computed, in
polynomial time (`UPairs.copy`). An opening along strings (Definition 21.12) is made from such a copy, so the same holds
for it (`uSpaces_opening`). Both results are for tables of polynomial length. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

instance {X O A B : Type} [Fintype O] [DecidableEq O] [Fintype A] [Fintype B] [Coded O] [Coded A] [Coded B]
    (orgA : A → O) (orgB : B → O) (α : A → Finset X) (β : B → Finset X) :
    (Pairs.mk O A B orgA orgB α β).IsCoded := {}

/-- In a disjoint union of openings, each aggregate keeps its space. -/
theorem Open.space_glue {X S Cell Name Comp : Type} [Fintype S] [Fintype Comp] (cls : Cell → S)
    (ο : ∀ s, Open X {κ // cls κ = s} Name) (e : ∀ s, Comp ≃ (ο s).Comp) (l : Σ s, (ο s).L) :
    (Open.glue cls ο e).space l = (ο l.1).space l.2 := by
  refine le_antisymm (iSup₂_le fun κ i => iSup_le ?_) ?_
  · rintro rfl
    exact le_iSup₂_of_le ⟨κ, rfl⟩ i (le_iSup_of_le rfl le_rfl)
  · obtain ⟨s, l⟩ := l
    refine iSup_le fun ⟨κ, hκ⟩ => ?_
    dsimp only at hκ
    subst hκ
    exact iSup₂_le fun i h => le_iSup₂_of_le κ i (le_iSup_of_le (congrArg _ h) le_rfl)

namespace Time

variable {α : Type} {e : α → Unif.Tree} {m : α → ℕ}

/-! ## Bit strings -/

/-- The bit strings of at most logarithmic length can be listed. -/
theorem listed_word (hm : PTime e m) (bd : PBound e fun a => 3 ^ m a) [∀ a, Finite (Word (m a))] :
    Unif.Listed e fun a => Word (m a) :=
  (((UFew.univ (.const Bool)).lists hm (by simpa using bd)).congr (Q := fun _ w => w.length ≤ _) (by simp)).listed

/-- So can the steps from such a string to the next. -/
theorem listed_step (hm : PTime e m) (bd : PBound e fun a => 3 ^ m a) : Unif.Listed e fun a => Step (m a) :=
  .prod (((UFew.univ (.const Bool)).lists hm (by simpa using bd)).of_imp (P := fun a w => w.length < m a) (by ptime)
    fun _ _ h => ⟨h.le, by simp⟩).listed (.const _)
@[ptime] theorem ptime_odd {x : ∀ a, Word (m a)} (hx : PTime e x) : PTime e fun a => (x a).odd :=
  PTime.congr (f := fun a => decide (Odd (x a).1.length)) (by ptime) fun a => by
    unfold Word.odd
    induction (x a).1 <;> simp_all [Nat.odd_add_one, -Nat.not_odd_iff_even]

/-! ## Copies and openings -/

variable {X Cl Ta Nm : α → Type} [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)]
  {T : ∀ a, PadTree (X a)}

/-- The window of one component of a new factor of a copy. -/
@[ptime] theorem ptime_pairWin [∀ a, (T a).IsCoded] {D : ∀ a, Finset (X a)} {S : ∀ a, Fin 2 → Finset (X a)}
    {c : ∀ a, (T a).Node × (T a).Node} {i : α → Fin 2} (hT : UPadTree e T) (hD : PTime e D)
    (hS : PTime e fun a => S a (i a)) (hc : PTime e c) : PTime e fun a => pairWin (T a) (D a) (S a) (c a) (i a) := by
  unfold pairWin
  ptime

omit [∀ a, DecidableEq (X a)] in
/-- The primary set of a target on side `i`. -/
@[ptime] theorem ptime_side {τ : ∀ a, Target (X a) (Ta a) (Nm a)} {t : ∀ a, Ta a} {i : α → Fin 2}
    (minus : PTime e fun a => (τ a).minus (t a)) (plus : PTime e fun a => (τ a).plus (t a)) (hi : PTime e i) :
    PTime e fun a => (τ a).side (t a) (i a) := by
  unfold Target.side
  ptime

/-- The windows of all components of both new factors at once. -/
@[ptime] theorem ptime_pairWin_table [∀ a, (T a).IsCoded] {D : ∀ a, Finset (X a)} {S : ∀ a, Fin 2 → Finset (X a)}
    (hT : UPadTree e T) (hD : PTime e D) (hS : PTime e S) : PTime e fun a => pairWin (T a) (D a) (S a) := by
  unfold pairWin
  ptime

omit [∀ a, DecidableEq (X a)] in
/-- Both primary sets at once. -/
@[ptime] theorem ptime_side_table {τ : ∀ a, Target (X a) (Ta a) (Nm a)} {t : ∀ a, Ta a}
    (minus : PTime e fun a => (τ a).minus (t a)) (plus : PTime e fun a => (τ a).plus (t a)) :
    PTime e fun a => (τ a).side (t a) := minus.vecCons (plus.vecCons .vecEmpty)

omit [∀ a, DecidableEq (X a)] in
/-- A family of products in which all factors have the same components is computable if its windows are. -/
theorem uPairs_ofComps {O Comp : α → Type} [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, DecidableEq (O a)]
    [∀ a, Coded (Comp a)] [∀ a, Fintype (Comp a)] {w : ∀ a, O a → Comp a → Fin 2 → Finset (X a)}
    (hO : Unif.Listed e O) (hComp : Unif.Listed e Comp) (hw : PTime (ext e O) fun p => w p.1 p.2) :
    UPairs e fun a => .ofComps (O a) (Comp a) (w a) :=
  have fst : PTime e fun a (i : O a × Comp a) => i.1 := by ptime
  have win (i) : PTime e fun a (j : O a × Comp a) => w a j.1 j.2 i := by ptime
  ⟨hO, fst, fst, win 0, win 1⟩

variable [∀ a, Fintype (X a)] (hX : Unif.Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a))
include hX points

/-- The spaces of the aggregates of a copy are computable. They depend only on the windows of the old factors and on the
classes, so the targets and names in the plan need not be computable. -/
theorem UPairs.copy {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] (h : UPairs e P)
    (π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a)) (hCl : Unif.Listed e Cl) (cls : PTime e fun a => (π a).cls) :
    USpaces e fun a => (π a).copy.space :=
  (USpaces.sum (.classes (cls := fun a i => (π a).cls ((P a).orgA i)) hX points hCl h.lefts (by ptime) h.left.unlam)
    (.classes (cls := fun a j => (π a).cls ((P a).orgB j)) hX points hCl h.rights (by ptime)
      h.right.unlam)).congr fun a l => by
      cases l
      exacts [(π a).space_inl _, (π a).space_inr _]

/-- The spaces of the aggregates of an opening along strings are computable from the kinds of the boxes and the windows
at each string. -/
theorem uSpaces_opening [∀ a, (T a).IsCoded] {Cell Name : α → Type} [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)]
    [∀ a, DecidableEq (Cell a)] (ρ : ∀ a, Renaming (T a) (Cell a) (m a) (Cl a) (Ta a) (Nm a))
    (nm : ∀ a, Name a → Word (m a)) (hT : UPadTree e T) (steps : Unif.Listed e fun a => Step (m a))
    (hCl : Unif.Listed e Cl) (kind : PTime e fun a => (ρ a).kind)
    (win : PTime (ext e fun a => Cell a × Word (m a)) fun p => (ρ p.1).win p.2.1 p.2.2) :
    USpaces e fun a => ((ρ a).opening (nm a)).space := by
  have := kind.listed
  have parent : PTime (ext e fun a => Cell a × Step (m a)) fun p => p.2.2.parent :=
    show PTime _ fun p : Σ a, Cell a × Step (m a) => p.2.2.1.1 by ptime
  have : UPairs e fun a => rounds (ρ a).win := uPairs_ofComps (by ptime) (by ptime) (by ptime)
  have cls : PTime e fun a (o : Cell a × Step (m a)) => ((ρ a).kind o.1, o.2.2) := by ptime
  exact (this.copy hX points (fun a => (ρ a).plan) (by ptime) cls).congr fun _ => Copy.space_rename _ _ _ _

end Time

end Pke.IndependentFactors
