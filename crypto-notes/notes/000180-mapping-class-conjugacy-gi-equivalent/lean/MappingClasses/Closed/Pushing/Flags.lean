import MappingClasses.Arcs.Systems
import MappingClasses.Cover.Lifts

/-!
# The regions between the lifts of an arc system

To speak of points of the plane we use *flags*. The flag `(p, q)` is a point near the cusp `p`, just to the left of the
chord from `p` to `q`. In this way an oriented lift of an arc also stands for the region on its left. Only finitely many
lifts of an arc system lie between two of them, so we can walk from any region to any other by crossing one lift at a
time. This gives a principle of induction, and generators for the deck group.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The flag `f` lies on the left of the chord `e`. -/
def OnLeft (e f : Chord) : Prop :=
  Ccw e.1 e.2 f.1 ∨ (f.1 = e.1 ∨ f.1 = e.2) ∧ Ccw e.1 e.2 f.2 ∨ f.1 = e.1 ∧ f.2 = e.2

/-- No chord in `E` lies between the two flags. -/
def SameRegion (E : Set Chord) (f g : Chord) : Prop := ∀ e ∈ E, OnLeft e f ↔ OnLeft e g

variable {T T' : Triangulation} {γ φ : Perm Cusp} {E E' : Set Chord} {a e f g k : Chord} {p q r : Cusp}

theorem onLeft_self (e : Chord) : OnLeft e e := .inr (.inr ⟨rfl, rfl⟩)

theorem onLeft_swap (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) : OnLeft e.swap f ↔ ¬ OnLeft e f := by
  dsimp only [OnLeft, Prod.swap]
  by_picture [he, hf]

theorem onLeft_smul (hφ : PreservesOrder φ) : OnLeft (φ • e) (φ • f) ↔ OnLeft e f := by
  simp only [OnLeft, smul_chord, hφ.ccw_iff, φ.injective.eq_iff]

namespace SameRegion

theorem refl (f : Chord) : SameRegion E f f := fun _ _ => .rfl
theorem symm (h : SameRegion E f g) : SameRegion E g f := fun e he => (h e he).symm
theorem trans (h : SameRegion E f g) (h' : SameRegion E g k) : SameRegion E f k := fun e he => (h e he).trans (h' e he)
theorem mono (h : SameRegion E f g) (sub : E' ⊆ E) : SameRegion E' f g := fun e he => h e (sub he)

end SameRegion

namespace Triangulation.IsLiftedSystem

variable (hE : T.IsLiftedSystem E)
include hE

theorem sameRegion_smul (h : SameRegion E f g) (hγ : γ ∈ T.deck) : SameRegion E (γ • f) (γ • g) := fun e he => by
  have := h (γ⁻¹ • e) (hE.apply_mem (inv_mem hγ) he)
  rwa [← onLeft_smul (preservesOrder_of_mem hγ), ← onLeft_smul (f := g) (preservesOrder_of_mem hγ),
    smul_inv_smul] at this

/-- A chord that runs inside a region has that region on both sides. -/
theorem sameRegion_swap (ne : p ≠ q) (misses : Misses E p q) (new : (p, q) ∉ E) : SameRegion E (p, q) (q, p) := by
  rintro ⟨u, v⟩ he
  have h₁ : ¬ (p = u ∧ q = v) := by rintro ⟨rfl, rfl⟩; exact new he
  have h₂ : ¬ (p = v ∧ q = u) := by rintro ⟨rfl, rfl⟩; exact new (hE.swap_mem he)
  dsimp only [OnLeft]
  by_picture [ne, misses he, h₁, h₂]

/-- We stay in one region if we turn about a cusp without passing a chord. -/
theorem sameRegion_turn (ccw : Ccw p q r) (empty : ∀ z, (p, z) ∈ E → ¬ (z = r ∨ Ccw q z r)) :
    SameRegion E (p, q) (p, r) := by
  rintro ⟨u, v⟩ he
  have h₁ : p = u → ¬ (v = r ∨ Ccw q v r) := by rintro rfl; exact empty v he
  have h₂ : p = v → ¬ (u = r ∨ Ccw q u r) := by rintro rfl; exact empty u (hE.swap_mem he)
  dsimp only [OnLeft]
  by_picture [ccw, h₁, h₂]

/-- We stay in one region if we follow a chord and then turn left without passing another. -/
theorem sameRegion_corner (ccw : Ccw p q r) (misses : Misses E p q) (empty : ∀ z, (q, z) ∈ E → ¬ Ccw r z p) :
    SameRegion E (p, q) (q, r) := by
  rintro ⟨u, v⟩ he
  have h₁ : q = u → ¬ Ccw r v p := by rintro rfl; exact empty v he
  have h₂ : q = v → ¬ Ccw r u p := by rintro rfl; exact empty u (hE.swap_mem he)
  dsimp only [OnLeft]
  by_picture [ccw, misses he, h₁, h₂]

/-- Two lifts have the same region on their left, or some lift lies between those regions. -/
theorem sameRegion_or (hf : f ∈ E) (hg : g ∈ E) : SameRegion E f g ∨ ∃ e ∈ E, OnLeft e f ∧ ¬ OnLeft e g := by
  refine or_iff_not_imp_right.2 fun none e he => ⟨fun left => ?_, fun left => ?_⟩ <;> by_contra right
  · exact none ⟨e, he, left, right⟩
  · exact none ⟨_, hE.swap_mem he, (onLeft_swap (hE.ne he) (hE.ne hf)).2 right,
      fun h => (onLeft_swap (hE.ne he) (hE.ne hg)).1 h left⟩

/-- Only finitely many lifts lie between two given ones. -/
theorem finite_between (hf : f ∈ E) (hg : g ∈ E) : {e ∈ E | OnLeft e f ∧ ¬ OnLeft e g}.Finite := by
  -- Such a lift is one of the two, or crosses a chord from just before or after `f.1` to just before or after `g.1`.
  obtain ⟨u, hu⟩ := exists_ccw (hE.ne hf)
  obtain ⟨u', hu'⟩ := exists_ccw (hE.ne hf).symm
  obtain ⟨v, hv⟩ := exists_ccw (hE.ne hg)
  obtain ⟨v', hv'⟩ := exists_ccw (hE.ne hg).symm
  refine (((hE.finite_linked u v).union (hE.finite_linked u v')).union
    ((hE.finite_linked u' v).union (hE.finite_linked u' v'))).subset ?_
  rintro e ⟨he, left, right⟩
  have linked {u v} (hu : Ccw e.1 e.2 u) (hv : Ccw e.1 v e.2) : e ∈ {w ∈ E | Linked u v w.1 w.2} :=
    ⟨he, by by_picture [hu, hv]⟩
  have h₁ : Ccw e.1 e.2 u ∨ Ccw e.1 e.2 u' := by by_picture [left, hE.not_linked he hf, hu, hu']
  have h₂ : Ccw e.1 v e.2 ∨ Ccw e.1 v' e.2 := by by_picture [hE.ne he, right, hE.not_linked he hg, hv, hv']
  exact h₁.imp (fun h => h₂.imp (linked h) (linked h)) fun h => h₂.imp (linked h) (linked h)

/-- The number of lifts between two flags. -/
def _root_.MappingClasses.chordsBetween (E : Set Chord) (f g : Chord) : ℕ := {e ∈ E | OnLeft e f ∧ ¬ OnLeft e g}.ncard

/-- Crossing a lift that lies between `f` and `g` brings us nearer to `f`. -/
theorem chordsBetween_lt (hf : f ∈ E) (hg : g ∈ E) (he : e ∈ E) (left : OnLeft e f) (right : ¬ OnLeft e g) :
    chordsBetween E f e < chordsBetween E f g ∧ chordsBetween E e.swap g < chordsBetween E f g := by
  have ne := hE.ne he
  refine ⟨Set.ncard_lt_ncard ⟨fun k ⟨hk, l, r⟩ => ⟨hk, l, ?_⟩, fun sub => (sub ⟨he, left, right⟩).2.2 (onLeft_self e)⟩
    (hE.finite_between hf hg), Set.ncard_lt_ncard ⟨fun k ⟨hk, l, r⟩ => ⟨hk, ?_, r⟩, fun sub =>
      (onLeft_swap ne ne.symm).1 (onLeft_self e.swap) (sub ⟨he, left, right⟩).2.1⟩ (hE.finite_between hf hg)⟩
  · have nested : Beyond k.2 k.1 e.2 e.1 ∨ Beyond k.2 k.1 e.1 e.2 := by
      by_picture [r, hE.ne hk, ne, hE.not_linked hk he]
    rcases nested with h | h
    · by_picture [h, r, hE.ne hk, ne, right, hE.ne hg]
    · exfalso; by_picture [h, r, hE.ne hk, ne, left, l]
  · dsimp only [OnLeft, Prod.swap] at l
    have nested : Beyond k.1 k.2 e.1 e.2 ∨ Beyond k.1 k.2 e.2 e.1 := by
      by_picture [l, hE.ne hk, ne, hE.not_linked hk he]
    rcases nested with h | h
    · by_picture [h, l, hE.ne hk, ne, left]
    · exfalso; by_picture [h, l, hE.ne hk, ne, right, r, hE.ne hg]

/-- A property that passes across lifts and across regions holds for all lifts, if it holds for one. -/
theorem induction {P : Chord → Prop} (hf : f ∈ E) (base : P f) (swap : ∀ e ∈ E, P e → P e.swap)
    (region : ∀ e ∈ E, ∀ e' ∈ E, SameRegion E e e' → P e → P e') (hg : g ∈ E) : P g := by
  induction n : chordsBetween E f g using Nat.strong_induction_on generalizing f g with | _ _ ih
  subst n
  obtain same | ⟨e, he, left, right⟩ := hE.sameRegion_or hf hg
  · exact region f hf g hg same base
  · have lt := hE.chordsBetween_lt hf hg he left right
    exact ih _ lt.2 (hE.swap_mem he) (swap e he (ih _ lt.1 hf base he rfl)) hg rfl

/-- If `S` has a lift of each arc, the deck group is generated by the elements that take some member of `S` into the
region of another. -/
theorem deck_le {S : Set Chord} {H : Subgroup (Perm Cusp)} (hf : f ∈ S) (sub : S ⊆ E) (swap : ∀ s ∈ S, s.swap ∈ S)
    (covers : ∀ e ∈ E, ∃ s ∈ S, T.SameArc s e)
    (generators : ∀ s ∈ S, ∀ s' ∈ S, ∀ γ ∈ T.deck, SameRegion E s (γ • s') → γ ∈ H) : T.deck ≤ H := by
  have step {γ δ s s'} (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (hs : s ∈ S) (hs' : s' ∈ S) (mem : γ ∈ H)
      (same : SameRegion E (γ • s) (δ • s')) : δ ∈ H := by
    have := hE.sameRegion_smul same (inv_mem hγ)
    rw [inv_smul_smul, ← mul_smul] at this
    simpa using mul_mem mem (generators s hs s' hs' _ (mul_mem (inv_mem hγ) hδ) this)
  intro δ hδ
  suffices ∃ γ ∈ T.deck, γ ∈ H ∧ ∃ s ∈ S, γ • s = δ • f from
    let ⟨γ, hγ, mem, s, hs, eq⟩ := this
    step hγ hδ hs hf mem (eq ▸ .refl _)
  refine hE.induction (P := fun e => ∃ γ ∈ T.deck, γ ∈ H ∧ ∃ s ∈ S, γ • s = e) (sub hf)
    ⟨1, one_mem _, one_mem _, f, hf, rfl⟩ ?_ ?_ (hE.apply_mem hδ (sub hf))
  · rintro _ - ⟨γ, hγ, mem, s, hs, rfl⟩
    exact ⟨γ, hγ, mem, _, swap s hs, rfl⟩
  · rintro _ - e he same ⟨γ, hγ, mem, s, hs, rfl⟩
    obtain ⟨s', hs', arc⟩ := covers e he
    obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 arc
    exact ⟨δ, hδ, step hγ hδ hs hs' mem same, s', hs', rfl⟩

/-- The end of a lift lies on or beyond a side of any given region. -/
theorem exists_side (hf : f ∈ E) (hp : (p, q) ∈ E) : ∃ e ∈ E, SameRegion E f e ∧ ¬ Ccw e.1 e.2 p := by
  obtain ⟨g, hg, faces, hides⟩ : ∃ g ∈ E, OnLeft g f ∧ ¬ Ccw g.1 g.2 p := by
    by_cases left : OnLeft (p, q) f
    exacts [⟨_, hp, left, not_ccw_self_outer⟩,
      ⟨_, hE.swap_mem hp, (onLeft_swap (e := (p, q)) (hE.ne hp) (hE.ne hf)).2 left, not_ccw_self_right⟩]
  induction n : chordsBetween E f g using Nat.strong_induction_on generalizing g with | _ _ ih
  obtain same | ⟨e, he, left, right⟩ := hE.sameRegion_or hf hg
  · exact ⟨g, hg, same, hides⟩
  · exact ih _ (n ▸ (hE.chordsBetween_lt hf hg he left right).1) e he left
      (by by_picture [right, hE.ne he, hE.ne hg, hE.not_linked he hg, left, faces, hides]) rfl

end Triangulation.IsLiftedSystem

end MappingClasses
