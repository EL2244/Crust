import ThreeXors.Compression.NoiseSpaces.IntersectionsOfGrids

/-! # Intersections of tags

The tags of a track use no color of that track or of a track above it (`TagOf.not_uses_of_near`, Lemma 24.10(e)). So a
short term in these colors, together with sixteen tags that fit one label, is sheet-feasible (`realizable_tags`,
Corollary 24.19(d)). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Palette

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes} {L : Palette p Nd C} {c : Bool} {f h : Fam p.R} {x : Grid p Nd C}
  {i m q : ℕ}

variable (L c h) in
/-- The literals near the track `h` (Definition 24.6): those with a color of `h` or of a track above it. -/
def Near (l : Lit Nd C) : Prop := ∃ f q, (f = h ∨ f.Above h) ∧ L.litColor l = some (c, f, q)

/-- A filter of a track uses no color near that track. -/
theorem Cut.not_uses (hx : L.Cut c h i m x) (hf : f = h ∨ f.Above h) : ¬x.Uses f q := by
  have := p.le_R
  rintro (lt | ⟨g, e, -⟩)
  · have below := ((hx.cut f).resolve_left (by omega)).2
    cases f <;> cases h <;> simp_all [Fam.Above, Fam.Below]
  · have := hx.cut g
    omega

/-- Lemma 24.10(e): nor does a tag of the track. -/
theorem TagOf.not_uses_of_near (hx : L.TagOf c h x) (hf : f = h ∨ f.Above h) : ¬x.Uses f q := by
  rcases hx with hx | ⟨j, b, rfl, hx⟩
  · exact hx.not_uses hf
  · obtain ⟨b', rfl⟩ : ∃ b', f = .tree j b' := by cases f <;> grind [Fam.Above]
    exact TagOf.not_uses (.inr ⟨j, b', rfl, hx⟩) q nofun

/-- Lemma 24.10(d): a filter at pass 0 or 1 is a tag. -/
theorem Cut.tagOf (hx : L.Cut c h i p.wt x) (hi : i ≤ 1) : L.TagOf c h x :=
  .inl ⟨hx.valid, fun f => (hx.cut f).imp_right fun e => ⟨e.1, by
    have := e.2
    cases f <;> cases h <;> simp_all [Fam.Below]
    omega⟩⟩

variable {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X}

/-- **Corollary 24.19(d).** A short term of literals near a track, together with sixteen tags of that track that fit one
label, is sheet-feasible. -/
theorem realizable_tags {G : Finset (Grid p Nd C)} {ω : C.Label} {τ : Finset (Lit Nd C)}
    (tag : ∀ x ∈ G, L.TagOf c h x) (fits : ∀ x ∈ G, L.Fits c ω x) (card : #G ≤ 16) (hτ : Fresh (L.Near c h) p.nS τ) :
    L.Realizable c σ (Atom.ofTerm τ ∪ G.map ⟨.grid, Atom.grid_injective⟩) :=
  realizable_of_fits (fun x hx => (tag x hx).valid) fits (fun x hx y hy => (tag x hx).joins (tag y hy)) card
    (hτ.mono (fun _ ⟨_, _, hf, e⟩ => ⟨⟨_, _, e⟩, fun x hx => ⟨_, _, e, (tag x hx).not_uses_of_near hf⟩⟩) le_rfl)

end Pke.IndependentFactors.Palette
