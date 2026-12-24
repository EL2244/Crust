import BraidConjugacy.Braids.CompareFrames
import Shared.Complexity.Definitions.PolyTime

/-!
# The problem outside the tubes

The proof has two halves, and this file is the seam between them. The outer half finds tubes for two tuples and says how
a conjugator can act outside them. The other half, in the folder `Tubes`, compares the contents of the tubes by
recursion and assembles a conjugator. It checks everything that it is given, so the outer half only has to be right when
the two tuples are conjugate.
-/

noncomputable section

namespace BraidConjugacy

open Complexity Finset

/-- A conjugacy problem: a number of strands, and two tuples written as the list of the pairs `(fᵢ, fᵢ')`. -/
abbrev Problem : Type := ℕ × List (Word × Word)

namespace Problem

variable (I : Problem)

/-- All the words lie on the given number of strands. -/
def Valid : Prop := ∀ f ∈ I.2, OnStrands 0 I.1 f.1 ∧ OnStrands 0 I.1 f.2

/-- The braid `φ` conjugates the first tuple to the second. -/
structure Conjugator (φ : Braid) : Prop where
  mem : φ ∈ Br 0 I.1
  conj : ∀ f ∈ I.2, φ * braid f.1 = braid f.2 * φ

/-- The group that the first tuple generates. -/
def group : Subgroup Braid := Subgroup.closure {γ | ∃ f ∈ I.2, braid f.1 = γ}

/-- The braid `ψ` conjugates the first tuple to the second outside the tubes of `T`. -/
def ConjugatesOutside (T : Frame) (ψ : Braid) : Prop := ∀ f ∈ I.2, (braid f.2 * ψ)⁻¹ * (ψ * braid f.1) ∈ T.inside I.1

/-- The braid `g` commutes with the first tuple outside the tubes of `T`. -/
def CommutesOutside (T : Frame) (g : Braid) : Prop := ∀ f ∈ I.2, (braid f.1 * g)⁻¹ * (g * braid f.1) ∈ T.inside I.1

/-- Cases (i) and (ii) of the paper's Lemma 18.4. Every conjugator `φ` moves the tubes as `ψ * g ^ t` does, for a pair
`(ψ, g)` from a list, and `t` is at most `bound` of the length of `φ`. -/
def Rigid (T : Frame) (candidates : List (Word × Word)) (bound : ℕ → ℕ) : Prop :=
  ∀ φ : Word, OnStrands 0 I.1 φ → I.Conjugator (braid φ) → ∃ ψ g, (ψ, g) ∈ candidates ∧
    OnStrands 0 I.1 ψ ∧ I.ConjugatesOutside T (braid ψ) ∧
    OnStrands 0 I.1 g ∧ braid g ∈ I.group ∧ I.CommutesOutside T (braid g) ∧
    ∃ t : ℕ, t ≤ bound φ.length ∧ ∀ A ∈ T.tubes, (braid ψ * braid g ^ t) • A = braid φ • A

/-- A bijection between the tubes that preserves their sizes and takes the action of one tuple to that of the other. -/
structure IsMatching (T T' : Frame) (ω : Finset ℕ → Finset ℕ) : Prop where
  bijOn : Set.BijOn ω T.tubes T'.tubes
  card_eq : ∀ A ∈ T.tubes, #(ω A) = #A
  equivariant : ∀ f ∈ I.2, ∀ A ∈ T.tubes, ω (braid f.1 • A) = braid f.2 • ω A

/-- Case (iii), in which the tuples are rotations outside the tubes. From the graph of any matching of the tubes,
`realize` makes a braid that induces it and conjugates outside the tubes. -/
def Flexible (T T' : Frame) (realize : Finset (Finset ℕ × Finset ℕ) → Word) : Prop :=
  ∀ ω, I.IsMatching T T' ω → ∀ ψ, ψ = realize (T.tubes.image fun A => (A, ω A)) →
    OnStrands 0 I.1 ψ ∧ I.ConjugatesOutside T (braid ψ) ∧ ∀ A ∈ T.tubes, braid ψ • A = ω A

/-- `T` has at least two tubes, the first tuple permutes them, and every conjugator takes them to the tubes of `T'`. -/
structure HasTubes (T T' : Frame) : Prop where
  valid : T.Valid I.1
  valid' : T'.Valid I.1
  proper : 2 < #T.2
  preserved : ∀ f ∈ I.2, braid f.1 ∈ T.preserving I.1
  canonical : ∀ φ, I.Conjugator φ → ∀ A ∈ T.tubes, φ • A ∈ T'.tubes

end Problem

/-- An algorithm for the problem outside the tubes. -/
structure OuterAlgorithm where
  /-- The tubes of the first tuple. -/
  frame : Problem → Frame
  /-- The tubes of the second tuple. -/
  frame' : Problem → Frame
  /-- The list of candidates, in the rigid case. -/
  candidates : Problem → List (Word × Word)
  /-- The braid for a matching, in the flexible case. -/
  realize : Problem → Finset (Finset ℕ × Finset ℕ) → Word
  frame_polyTime : PolyTime frame
  frame'_polyTime : PolyTime frame'
  candidates_polyTime : PolyTime candidates
  realize_polyTime : PolyTime fun x : Problem × Finset (Finset ℕ × Finset ℕ) => realize x.1 x.2
  /-- The degree of the polynomial that bounds the exponent `t` in the rigid case. -/
  degree : ℕ
  correct (I : Problem) : I.Valid → 2 ≤ I.1 → (∃ φ, I.Conjugator φ) →
    I.HasTubes (frame I) (frame' I) ∧
      (I.Rigid (frame I) (candidates I) (fun ℓ => (codeLength I + ℓ + 1) ^ degree) ∨
        I.Flexible (frame I) (frame' I) (realize I))

end BraidConjugacy
