import SymmetricActions.FalseSymmetry
import Shared.Complexity.Definitions.Bits
import Shared.Probability.Basic

/-! # Cards

A card is an object on which some points have been painted. The paint travels with the points when the card is shuffled.
Where the paper masks an object by the stabilizer of some points, we paint these points and shuffle by the whole symmetric
group. A claim has two sides, its sources and its targets. It is true exactly when shuffled cards that show the one side
look like shuffled cards that show the other. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
open scoped Pointwise

variable {n : ℕ} {X : Type} [MulAction (Perm (Fin n)) X]

/-- There is one color for each pair of points. -/
abbrev Color (n : ℕ) : Type := Fin n × Fin n

/-- For each color, the points that have it. -/
abbrev Painting (n : ℕ) : Type := Color n → Finset (Fin n)

/-- An object, its painting, and the points that bear a dot. -/
abbrev Card (n : ℕ) (X : Type) : Type := X × Painting n × Finset (Fin n)

/-- The first point of a pair for `b = 0`, and the second for `b = 1`. -/
def endpoint (l : Color n) (b : F2) : Fin n := if b = 0 then l.1 else l.2

@[simp] theorem endpoint_zero (l : Color n) : endpoint l 0 = l.1 := rfl
@[simp] theorem endpoint_one (l : Color n) : endpoint l 1 = l.2 := rfl

/-- Each pair of the claim paints its source (side 0) or its target (side 1) in its own color. -/
def side (ρ : Claim n) (b : F2) : Painting n := fun l => if l ∈ ρ then {endpoint l b} else ∅

/-- Each color is put wherever one of the colors `mix l` was. -/
def recolor (mix : Color n → Finset (Color n)) (w : Painting n) : Painting n := fun l => (mix l).biUnion w

/-- Relabels the object, and moves the paint and the dot with it. -/
def shuffle (g : Perm (Fin n)) (card : Card n X) : Card n X := g • card

theorem shuffle_def (g : Perm (Fin n)) (card : Card n X) :
    shuffle g card = (g • card.1, fun l => (card.2.1 l).image g, card.2.2.image g) := rfl

@[simp] theorem shuffle_one (card : Card n X) : shuffle 1 card = card := one_smul ..

theorem shuffle_shuffle (g h : Perm (Fin n)) (card : Card n X) : shuffle g (shuffle h card) = shuffle (g * h) card := smul_smul ..

/-- One card is a shuffle of the other. -/
def Alike (card card' : Card n X) : Prop := MulAction.orbitRel (Perm (Fin n)) _ card card'

theorem alike_iff {card card' : Card n X} : Alike card card' ↔ ∃ g, card = shuffle g card' := exists_congr fun _ => eq_comm

@[refl] theorem Alike.refl (card : Card n X) : Alike card card := Setoid.refl' _ card

theorem Alike.symm {card card' : Card n X} : Alike card card' → Alike card' card := Setoid.symm' _

theorem Alike.trans {card card' card'' : Card n X} : Alike card card' → Alike card' card'' → Alike card card'' := Setoid.trans' _

theorem alike_shuffle (g : Perm (Fin n)) (card : Card n X) : Alike (shuffle g card) card := MulAction.mem_orbit card g

/-- The unshuffled card that shows side `b` of a claim about `x`. -/
def face (x : X) (ρ : Claim n) (b : F2) : Card n X := (x, side ρ b, ∅)

/-- A claim is true exactly when its two sides are alike. -/
theorem alike_face_iff (x : X) (ρ : Claim n) :
    Alike (face x ρ 1) (face x ρ 0) ↔ ρ.TrueIn (MulAction.stabilizer (Perm (Fin n)) x) := by
  refine alike_iff.trans (exists_congr fun g => ?_)
  simp only [face, shuffle_def, Prod.mk.injEq, Finset.image_empty, and_true, funext_iff, Prod.forall]
  refine and_congr eq_comm (forall_congr' fun p => forall_congr' fun q => ?_)
  by_cases h : (p, q) ∈ ρ <;> simp [side, h, eq_comm]

/-- Once every card has been shuffled, it no longer matters which of several alike cards it was. -/
theorem ex_shuffle_congr {ι : Type} [Finite ι] {deck deck' : ι → Card n X} (h : ∀ i, Alike (deck i) (deck' i))
    (φ : (ι → Card n X) → ℝ) :
    ((unif (ι → Perm (Fin n))).ex fun π => φ fun i => shuffle (π i) (deck i)) =
      (unif (ι → Perm (Fin n))).ex fun π => φ fun i => shuffle (π i) (deck' i) := by
  choose g hg using fun i => alike_iff.1 (h i)
  simp only [hg, shuffle_shuffle]
  exact ex_unif_comp (law_mul_right g) fun π => φ fun i => shuffle (π i) (deck' i)

end SymmetricActions.Cards
