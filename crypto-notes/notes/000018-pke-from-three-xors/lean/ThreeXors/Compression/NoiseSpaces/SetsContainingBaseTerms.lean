import ThreeXors.Compression.NoiseSpaces.TermsFollowingAssignment
import ThreeXors.Compression.NoiseSpaces.WindowsOfHelpers

/-! # Cross terms of helper names lie in the space B

Lemmas 24.50 and 24.51. In the product m_h q, a window w₁ of q meets an output grid or a window w₀ of the helper frame.
Unless w₀ and w₁ have the same helper name, the intersection contains a base term (`hasBase_final`, `hasBase_cross`), so
the table t absorbs this part of the product. For the proof, both windows are anchored under one label. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise.Sys

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}
  (N : Sys w) (l : Lane w.p)

/-- The set `T` contains a window of the space B of the noise factor `l`, that is, a base term of its sort. -/
def HasBase (T : Finset X) : Prop := ∃ β, w.ground.IsBase N.me (l.sort N.me) β ∧ w.ground.ztermSet (true, β) ⊆ T

/-- The label `ω` is adapted to the helper name `v` and the sign choice `m` (Definition 24.49). It matches the helper
and the helper for the inputs of the same sort, makes the choice `m` in the helper's code and, for an edge, chooses the
sign of the helper tag in the other code. -/
structure AdaptedLabel (v : HName w.p Nd C) (m : Signs C) (ω : C.Label) : Prop where
  seated : w.ground.MatchesHelper N.me (v.helper N.me) ω
  seated_false : w.ground.MatchesHelper N.me ((v.helper N.me).1, false) ω
  fits : m.Fits ((w.codes.high N.me (v.helper N.me)).region none) ω
  tag : v.e = true → (Signs.const v.t.form.sign).Fits ((w.codes.high N.me ((v.helper N.me).1, false)).region none) ω

variable {N l} {T T' : Finset X} {v v' : HelperIndex w.p Nd C} {m : Signs C} {ω : C.Label} {a : Bool}

/-- Lemma 24.51(a): if a set contains a base term, then the tables that are blind to it lie in the space B. -/
theorem HasBase.Bl_le (h : N.HasBase l T) : Bl T ≤ N.space (.B l) :=
  let ⟨β, hβ, sub⟩ := h
  Bl_le_space (s := .B l) (o := .base β) hβ sub

/-- Any label becomes adapted after a change on the upper codes of the two helpers. -/
theorem exists_adaptedLabel_agreeing (ω₀ : C.Label) (v : HName w.p Nd C) (m : Signs C) : ∃ ω, N.AdaptedLabel v m ω ∧
    ∀ l : Lit Nd C, ¬(w.codes.high N.me (v.helper N.me)).Own l →
      ¬(w.codes.high N.me ((v.helper N.me).1, false)).Own l → l.Holds ω₀ → l.Holds ω :=
  let ⟨ω, h₁, h₂, h₃, h₄, h₅⟩ := Ground.exists_label (w := w.ground) (c := N.me) ω₀ (v.helper N.me) m v.t.form.sign
  ⟨ω, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩

theorem exists_adaptedLabel (v : HName w.p Nd C) (m : Signs C) : ∃ ω, N.AdaptedLabel v m ω :=
  let ⟨ω₀, _⟩ := noClash_iff_exists_label.1 (noClash_empty (Nd := Nd) (C := C))
  (exists_adaptedLabel_agreeing ω₀ v m).imp fun _ => And.left

/-- **Lemma 24.50(a).** A half of a helper index is anchored under a label that matches the helper and gives the helper
name the sign of this half. -/
theorem holds_helperHalf (h : N.IsHelperIndex v) (seated : w.ground.MatchesHelper N.me (v.helper N.me) ω)
    (fits : m.Fits ((w.codes.high N.me (v.helper N.me)).region none) ω) (e : m.at (N.enc₃ v.toHName) = a) :
    w.ground.Holds N.me (v.lane.sort N.me) ω 0 4 (N.helperHalf v a) :=
  ((h.core.holds seated).inter (Ground.holds_highSet fits e)).of_upper fun _ hx hz =>
    (mem_helperHalf_upper hz).2 (mem_inter.1 hx)

/-- For the negative sign, so is the window w₀. -/
theorem holds_helperWindow_false (h : N.IsHelperIndex v) (seated : w.ground.MatchesHelper N.me (v.helper N.me) ω)
    (fits : m.Fits ((w.codes.high N.me (v.helper N.me)).region none) ω) (e : m.at (N.enc₃ v.toHName) = false) :
    w.ground.Holds N.me (v.lane.sort N.me) ω 0 4 (N.helperWindow v false) :=
  (holds_helperHalf h seated fits e).mono subset_union_right

/-- Lemma 24.50(b): the helper tag is anchored under an adapted label. -/
theorem holds_tagSet {v : HName w.p Nd C} (h : N.IsHName v) (hω : N.AdaptedLabel v m ω) :
    w.ground.Holds N.me (v.lane.sort N.me) ω 1 4 (N.tagSet v.lane v.e v.t) :=
  h.tag.holds (v.lane.avoids_sort N.me _) hω.seated_false hω.tag

/-- So is the window w₁, if the helper name gets the positive sign. -/
theorem holds_helperWindow_true (h : N.IsHelperIndex v) (hω : N.AdaptedLabel v.toHName m ω)
    (e : m.at (N.enc₃ v.toHName) = true) :
    w.ground.Holds N.me (v.lane.sort N.me) ω 1 8 (N.helperWindow v true) :=
  ((holds_helperHalf h hω.seated hω.fits e).inter (holds_tagSet h.toIsHName hω)).mono subset_union_right

/-- Lemma 24.50(c): a window w₀ of the noise factor's own frame is anchored under every label, because that frame has
another variant. -/
theorem holds_helperWindow_frame (h : N.IsHelperIndex v) (e : v.frame N.me = l.frame) :
    w.ground.Holds N.me (l.sort N.me) ω 0 4 (N.helperWindow v false) :=
  (h.core.holds_coarse (l.avoids_sort N.me l.2 _ e.symm) _).mono (winOf_subset_helperWindow v)

/-- **Lemma 24.51(b).** The intersection of w₁ with an output grid of the other sheet contains a base term. -/
theorem hasBase_final (h : N.IsHelperIndex v) {φ} (hφ : w.ground.Terminal (!N.me) φ) :
    N.HasBase v.lane (w.real φ ∩ N.helperWindow v true) :=
  let ⟨_, hω⟩ := exists_adaptedLabel v.toHName (.const true)
  ((Ground.holds_terminal hφ).inter (holds_helperWindow_true h hω rfl)).exists_isBase_of_le

/-- So does its intersection with the window w₀ of another name of the same helper. Take a sign choice that separates
the two names. -/
theorem hasBase_cross (h : N.IsHelperIndex v) (h' : N.IsHelperIndex v') (ne : v'.toHName ≠ v.toHName)
    (e : v'.helper N.me = v.helper N.me) : N.HasBase v.lane (N.helperWindow v' false ∩ N.helperWindow v true) := by
  obtain ⟨m, neg, pos⟩ := Signs.exists_separating_choice (N.enc₃_injOn.ne h'.toIsHName h.toIsHName ne)
  obtain ⟨ω, hω⟩ := exists_adaptedLabel (N := N) v.toHName m
  have left := holds_helperWindow_false h' (e ▸ hω.seated) (e ▸ hω.fits) neg
  rw [show v'.lane.sort N.me = v.lane.sort N.me from congrArg Prod.fst e] at left
  exact (left.inter (holds_helperWindow_true h hω pos)).exists_isBase_of_le

end Pke.IndependentFactors.Noise.Sys
