import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import ThreeXors.Pads.Splitting.MovingWindows
import Foundations.Bits.DegreeSmul
import Foundations.Circuit.ClassW
import Foundations.Math.Growth
import Foundations.Notions.EveryLength
import Foundations.Prob.Hits
import Foundations.Prob.Independent
import Foundations.Prob.MapsIn

/-! # Local generators and their compositions

The definitions for Section 17.1. A local generator (`HasLocalGenerator`, Definition 12.30) is composed with itself to
increase its stretch. Each output of the composition is one fixed function of a few lookups in the seed and of a short
function index (`HasComposedGenerator`). Adding up independent copies then makes the advantage small
(`XorLemmaForGenerators`, Lemma 12.29).

The two-part forms of Section 18.6 are also defined here. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Filter Finset Notions Pke.Keys Pke.BiasedNoise.Node Pke.Split

/-- **Definition 18.24.** The table T is a two-part form for the rules D and Z, with the exponents La₁ and La₂. It is a
sum of 2^La₁ products whose factor l is blind to `D l`, plus a sum of 2^La₂ products of two factors, blind to `Z 0` and
to `Z 1`. -/
def TwoForm {X L : Type} [Fintype L] (D : L → (X → F2) → Finset X) (Z : Fin 2 → (X → F2) → Finset X) (La₁ La₂ : ℕ)
    (T : Table X) : Prop :=
  ∃ (h : (Fin La₁ → F2) → L → Table X) (E W : (Fin La₂ → F2) → Table X), (∀ ι l, Free (D l) (h ι l)) ∧
    (∀ c, Free (Z 0) (E c)) ∧ (∀ c, Free (Z 1) (W c)) ∧ T = ∑ ι, ∏ l, h ι l + ∑ c, E c * W c

/-- The indicator vector of a. When a position is written in this way, a lookup at that position is an inner product. -/
def indicatorVec {α : Type} [DecidableEq α] (a : α) : α → F2 := fun x => if a = x then 1 else 0

/-- The inner product with an indicator vector picks out one entry. -/
theorem inner_indicatorVec {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → F2) :
    ∑ i, indicatorVec a i * f i = f a := by
  simp [indicatorVec]

/-- **Definition 12.30.** There is an (s, ε)-secure k-local generator from 2^u to 2^m bits with a public index of p
bits. Its index map, which computes the indicator vectors of the positions and the truth tables of the predicates, has
size c. -/
def HasLocalGenerator (k u m p s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (place : V p → V m → Fin k → V u) (pred : V p → V m → V k → F2),
  HasCirc (fun w => (fun i j => indicatorVec (place w i j), pred w)) c ∧
  Pseudorandom s ε fun ω : V p × (V u → F2) => (ω.1, fun i => pred ω.1 i fun j => ω.2 (place ω.1 i j))

/-- A map from 2^b to 2^n bits with a public index, of the shape that composing local maps gives. Each output applies
one function Φ to a function index and to a few lookups in the seed. The types W, κ and Λ index the bits of the public
index, the lookups of an output and the bits of a function index. -/
structure ComposedMap (W κ Λ : Type) (b n : ℕ) where
  /-- The pointers of an output into the seed. -/
  ptr : (W → F2) → V n → κ → V b
  /-- The function index of an output. -/
  lab : (W → F2) → V n → Λ → F2
  /-- The value of an output, from its function index and the results of its lookups. -/
  Φ : (Λ → F2) → (κ → F2) → F2

namespace ComposedMap
variable {W κ Λ : Type} {b n ν : ℕ} (G : ComposedMap W κ Λ b n)

/-- The output G(w; σ) for the public index w and the seed σ. -/
def outputBits (w : W → F2) (σ : V b → F2) (x : V n) : F2 := G.Φ (G.lab w x) fun a => σ (G.ptr w x a)

/-- The sum G⁺(w; σ) of ν copies, each with its own public index and seed. -/
def sumOfCopies (w : Fin ν → W → F2) (σ : Fin ν → V b → F2) (x : V n) : F2 := ∑ i, G.outputBits (w i) (σ i) x

/-- The paper's map H, which lists the indicator vectors of the pointers and the function index of every output. -/
def pointersAndIndices (w : W → F2) : (V n → κ → V b → F2) × (V n → Λ → F2) :=
  (fun x a => indicatorVec (G.ptr w x a), G.lab w)

end ComposedMap

/-- What composing local generators gives in the proof of Theorem 17.2: an (s, ε)-secure `ComposedMap` from 2^b to 2^n
bits, with a public index of p bits. Each output is Φ of a function index `lab` of La bits and of the bits
of the seed at K pointers `ptr`. The function Φ has multiplicative depth D and width Sz. A circuit of size c computes
all function indices and the indicator vectors of all pointers from the public index. -/
def HasComposedGenerator (K La D Sz b n p s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (ptr : V p → V n → Fin K → V b) (lab : V p → V n → V La) (Φ : V La → V K → F2),
  HasTower (fun z : V La × V K => Φ z.1 z.2) D Sz ∧ HasCirc (fun w => (fun x a => indicatorVec (ptr w x a), lab w)) c ∧
  Pseudorandom s ε fun ω : V p × (V b → F2) => (ω.1, fun x => Φ (lab ω.1 x) fun a => ω.2 (ptr ω.1 x a))

/-- **Lemma 12.29.** Let a string Y of M bits be pseudorandom with advantage 1/4, given a uniform public string A. Then
the sum of ν independent copies of Y is pseudorandom with advantage 2^-E, given all their public strings. -/
def XorLemmaForGenerators : Prop := ∀ (Ω W : Type) [Finite Ω] [Nonempty Ω] [Bits W] [Finite W] [Nonempty W]
  (M ν τ E K K' : ℕ) (A : Ω → W) (Y : Ω → V M),
  M ≤ 2 ^ τ → ν ≤ 2 ^ τ → E + τ + 3 ≤ ν → K' + 6 * E + 14 * τ + 30 ≤ K → law A = unif W →
  Pseudorandom (2 ^ K) (1 / 4) (fun ω => (A ω, Y ω)) →
  Pseudorandom (2 ^ K') (1 / 2 ^ E) fun ω : Fin ν → Ω => (fun i => A (ω i), ∑ i, Y (ω i))

end Pke.LocalGenerators
