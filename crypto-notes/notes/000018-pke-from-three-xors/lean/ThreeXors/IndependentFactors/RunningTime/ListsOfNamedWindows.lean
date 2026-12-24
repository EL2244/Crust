import ThreeXors.Compression.RunningTime.GridsAndAtoms
import ThreeXors.IndependentFactors.QuadraticGenerator.ListsOfNamedWindows
import ThreeXors.IndependentFactors.RunningTime.NamesOfFixedLength

/-! # Finding a window from its name

The components of the quadratic generator are indexed by names. To find the window of a name in polynomial time, we list
all pairs of a name and its window (`UListing`) and search the list (`UListing.window`). The windows given by terms of
constant width form such a list. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {X H ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (H a)] [∀ a, Coded (ι a)]
  {l l' : α → ℕ}

/-- The pairs of a name and its window can be listed in polynomial time. -/
abbrev UListing (e : α → Unif.Tree) (Γ : ∀ a, Listing (X a) (H a) (l a)) : Prop :=
  UFew e fun a (p : List (H a) × Finset (X a)) => ∃ γ, p = ((Γ a).name.f γ, (Γ a).win γ)

/-- The windows that meet a decidable condition can be listed with their names. -/
theorem ulisting_filter [∀ a, Finite (ι a)] {win : ∀ a, ι a → Finset (X a)} {c : ∀ a, Naming (ι a) (H a) (l' a)}
    {p : ∀ a, ι a → Prop} {h : ∀ a, H a} {le : ∀ a, l' a ≤ l a} (hι : Unif.Listed e ι)
    (hwin : PTime (ext e ι) fun q => win q.1 q.2) (hc : UNaming e c) (hp : PDec (ext e ι) fun q => p q.1 q.2)
    (hh : PTime e h) (hl : PTime e l) : UListing e fun a => .filter (win a) (c a) (p a) (h a) (le a) :=
  .any (β := fun a => {i // p a i}) (hι.subtype hp) (.eq (((hc.subtype (p := p)).pad (le := le) hh hl).word.pair
    (hwin.substAlong (f := win) _ ptree_ext PTime.var.subtypeVal)))

variable [∀ a, Fintype (X a)]

/-- The window of a given name is found by a search. -/
theorem UListing.window {Γ : ∀ a, Listing (X a) (H a) (l a)} (h : UListing e Γ) (hX : Unif.Listed e X)
    {c : ∀ a, Fin (l a) → H a} (hc : PTime e c) : PTime e fun a => (Γ a).window (c a) := by
  classical
  have := PTime.of_listed_fin hc.listed
  let P (a) (p : List (H a) × Finset (X a)) := (∃ γ, p = ((Γ a).name.f γ, (Γ a).win γ)) ∧ p.1 = .ofFn (c a)
  have same (a p q) (hp : P a p) (hq : P a q) : p.2 = q.2 := by
    obtain ⟨⟨⟨γ, rfl⟩, eq⟩, ⟨γ', rfl⟩, eq'⟩ := And.intro hp hq
    rw [(Γ a).name.inj (eq.trans eq'.symm)]
  refine (UFew.dite_choose (P := P) (g := fun _ p => p.2) (h.filter (by ptime)) same (by ptime) (.univ hX)).congr
    fun a => ?_
  unfold Listing.window
  split_ifs with h₁ h₂ h₂
  · exact same a (_, _) _ ⟨⟨_, rfl⟩, h₁.choose_spec⟩ h₂.choose_spec
  · exact absurd ⟨(_, _), ⟨_, rfl⟩, h₁.choose_spec⟩ h₂
  · obtain ⟨_, ⟨γ, rfl⟩, eq⟩ := h₂
    exact absurd ⟨γ, eq⟩ h₁
  · rfl

variable {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)]
  [∀ a, DecidableEq (X a)]

/-- The sets of the terms of constant width from a decidable pool can be listed with their names. -/
theorem ulisting_terms {σ : ∀ a, System (Nd a) (C a) (X a)} {own : ∀ a, Lit (Nd a) (C a) → Prop} {k : ℕ}
    {tag : ∀ a, Bool ↪ H a} {c : ∀ a, Naming (Lit (Nd a) (C a)) (H a) (l' a)} {le : ∀ a, k * (l' a + 1) ≤ l a}
    (hσ : USystem e σ) (hown : PDec (ext e fun a => Lit (Nd a) (C a)) fun q => own q.1 q.2)
    (htag : PTime e fun a => ⇑(tag a)) (hc : UNaming e c) (hl : PTime e l) :
    UListing e fun a => .terms (σ a) (own a) k (tag a) (c a) (le a) :=
  have few := ((UFew.univ hσ.lit).lists_const k).congr (Q := fun _ w => w.length ≤ k) (by simp)
  have := few.finite
  ulisting_filter few.listed (by ptime [USystem.meet]) (hc.list htag (.const k)) (by ptime) (by ptime) hl

end Pke.IndependentFactors.Time
