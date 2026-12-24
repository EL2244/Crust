import Shared.Complexity.Definitions.Encoding

/-! # Claims of symmetry, and false symmetries

A claim says that some symmetry of the object sends certain points to certain others. A layout names a few clusters of
points that the parties know, and many cells, each of which should contain one more cluster. It is a false symmetry if the
clusters seem to be interchangeable while any single other point is held still, but are not. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity

variable {n ζ : ℕ}

/-- The claim that some symmetry sends `p` to `q` for all the pairs `(p, q)` in this set. These are the only literals that
the derivation needs: their cosets are those of pointwise stabilizers. -/
abbrev Claim (n : ℕ) : Type := Finset (Fin n × Fin n)

/-- The claim is true of an object whose group of symmetries is `K`. -/
def Claim.TrueIn (ρ : Claim n) (K : Subgroup (Perm (Fin n))) : Prop := ∃ g ∈ K, ∀ p q, (p, q) ∈ ρ → g p = q

/-- The claim that some symmetry agrees with `g` on `F`. -/
def agrees (g : Perm (Fin n)) (F : Finset (Fin n)) : Claim n := F.image fun p => (p, g p)

@[simp] theorem mem_agrees {g : Perm (Fin n)} {F : Finset (Fin n)} {p q : Fin n} :
    (p, q) ∈ agrees g F ↔ p ∈ F ∧ g p = q := by
  simp only [agrees, Finset.mem_image, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, h, rfl, rfl⟩; exact ⟨h, rfl⟩, fun h => ⟨p, h.1, rfl, h.2⟩⟩

/-- A cluster is a list of `ζ` points that move together. -/
abbrev Cluster (n ζ : ℕ) : Type := Fin ζ → Fin n

/-- Exchanges two disjoint clusters, point by point. -/
def exchange (a b : Cluster n ζ) : Perm (Fin n) := ((List.finRange ζ).map fun k => swap (a k) (b k)).prod

/-- Sends the cluster `a` to `b`, `b` to `c` and `c` to `a`. -/
def rotation (a b c : Cluster n ζ) : Perm (Fin n) := exchange a b * exchange b c

/-- A place to look for a false symmetry (Definition 10.1). The paper has more anchors, and its clusters are unordered. -/
structure Layout (n : ℕ) where
  ζ : ℕ
  anchor : Fin 3 → Cluster n ζ
  cells : List (Finset (Fin n))
  /-- The further points that are to be held still. -/
  rest : Finset (Fin n)

instance : Coded (Layout n) :=
  .comap (fun L : Layout n => ((⟨L.ζ, L.anchor⟩ : Σ ζ, Fin 3 → Cluster n ζ), L.cells, L.rest)) <| by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl

namespace Layout
variable (L : Layout n)

/-- The anchors and cells are disjoint, and there is a point to hold still. -/
structure Valid : Prop where
  anchors : ∀ i j k l, L.anchor i k = L.anchor j l → i = j ∧ k = l
  cells : L.cells.Pairwise Disjoint
  apart : ∀ V ∈ L.cells, ∀ i k, L.anchor i k ∉ V
  rest : L.rest.Nonempty

/-- The points of the anchors and cells. -/
def points : Finset (Fin n) := {p | (∃ i k, L.anchor i k = p) ∨ ∃ V ∈ L.cells, p ∈ V}

/-- Some symmetry rotates the first two anchors and `β`, and fixes the other points of the anchors, the cells and `F`. -/
def claim (β : Cluster n L.ζ) (F : Finset (Fin n)) : Claim n :=
  agrees (rotation (L.anchor 0) (L.anchor 1) β) (L.points ∪ F)

/-- The claims from which the parties start (the formula (10.2)): the third anchor, and some cluster in each cell, can be
rotated with the first two anchors while any one point is held still. -/
def LooksSymmetric (looksTrue : Claim n → Prop) : Prop :=
  (∀ p ∈ L.rest, looksTrue (L.claim (L.anchor 2) {p})) ∧
    ∀ V ∈ L.cells, ∃ β : Cluster n L.ζ, Function.Injective β ∧ (∀ k, β k ∈ V) ∧ ∀ p ∈ L.rest, looksTrue (L.claim β {p})

/-- The claim at which they end: the anchors can be rotated while all the points are held still at once. -/
def conclusion : Claim n := L.claim (L.anchor 2) L.rest

/-- The clusters look interchangeable, and are not. -/
def IsFalseSymmetry (K : Subgroup (Perm (Fin n))) (looksTrue : Claim n → Prop) : Prop :=
  L.LooksSymmetric looksTrue ∧ ¬L.conclusion.TrueIn K

end Layout
end SymmetricActions
