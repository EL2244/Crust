import AddingPhases.Definitions.Decoding
import Shared.Probability.Fourier.Characters
import Shared.Probability.Fourier.Definitions

/-!
# What the two decoders do

This file describes the decoders of Section 4 by the distributions of their outputs. One half of the proof shows that these
distributions favour the error vector, and needs no circuits. The other half builds circuits that have them.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Function

variable {n r c m : ℕ}

/-! ## One copy -/

/-- A distinguisher whose coins are fixed. Its answer is still random, being the outcome of a measurement. A distinguisher with
coins is a `Law (Test n r)`. -/
abbrev Test (n r : ℕ) : Type := Instance n r → Law F2

/-- The acceptance probability, `E_ω` in the paper. -/
def accepts (D : Test n r) (I : Instance n r) : ℝ := (D I).mass 1

/-- The signed advantage `δ` for one error vector. -/
def edge (D : Test n r) (e : Str n) : ℝ :=
  (unif (Matrix (Fin r) (Fin n) F2)).ex (fun A => accepts D (A, A *ᵥ e)) - (unif (Instance n r)).ex (accepts D)

/-- The mean `v` of `δ²`, which decides between the two decoders. -/
def spread (t : ℕ) (𝒟 : Law (Test n r)) : ℝ := 𝒟.ex fun D => (fixedWeight n t).ex fun e => edge D e ^ 2

/-- `D`, run after a permutation of the columns. -/
def permuted (D : Test n r) (π : Equiv.Perm (Fin n)) : Test n r := fun I => D (I.1.submatrix id π, I.2)

/-- A copy has its own coins and its own uniform permutation. -/
def copy (𝒟 : Law (Test n r)) : Law (Test n r) := 𝒟.bind fun D => law (permuted D)

/-- The first `r` equations. -/
def firstChecks (I : Instance n (r + c)) : Instance n r := (I.1.submatrix (Fin.castAdd c) id, I.2 ∘ Fin.castAdd c)

/-- The `c` spare equations. -/
def spareChecks (I : Instance n (r + c)) : Instance n c := (I.1.submatrix (Fin.natAdd r) id, I.2 ∘ Fin.natAdd r)

variable [NeZero c]

/-- Adds the guessed equation `(x | b)` to one of the equations `S`. -/
def addGuess (S : Instance n c) (x : Str n) (b : F2) : Instance n c :=
  (of (update (of.symm S.1) 0 (S.1 0 + x)), update S.2 0 (S.2 0 + b))

/-- The input `I(x, b, M)` for the distinguisher: add the guess to a spare equation, and then add `M` times the spare equations to
the others. -/
def mix (I : Instance n (r + c)) (x : Str n) (b : F2) (M : Matrix (Fin r) (Fin c) F2) : Instance n r :=
  firstChecks I + (M * (addGuess (spareChecks I) x b).1, M *ᵥ (addGuess (spareChecks I) x b).2)

/-- The gap `G(x)`: how much more often the guess 0 is accepted than the guess 1. -/
def gap (D : Test n r) (I : Instance n (r + c)) (x : Str n) : ℝ :=
  (unif _).ex (fun M => accepts D (mix I x 0 M)) - (unif _).ex fun M => accepts D (mix I x 1 M)

/-- The amplitude with which a copy of gap `G` returns its workspace clean. It is `exp (i G)` up to terms of order `G²`. -/
def turn (G : ℝ) : ℂ := 1 + G * Complex.I - G ^ 2

/-! ## Reading all parities at once -/

/-- Put `x` in uniform superposition, multiply by `f x` and apply Hadamard gates. This is the amplitude of the outcome `y`. -/
def amplitude (f : Str n → ℂ) (y : Str n) : ℂ := (unif (Str n)).cex fun x => bitSign (x ⬝ᵥ y) * f x

open Classical in
/-- The outcome `y` with probability `|amplitude f y|²`. What is left over is the probability of an unclean workspace, and goes to
the zero vector. There is such a law whenever `|f| ≤ 1`. -/
def readOut (f : Str n → ℂ) : Law (Str n) :=
  if h : ∃ μ : Law (Str n), ∀ y ≠ 0, μ.mass y = ‖amplitude f y‖ ^ 2 then h.choose else .pure 0

/-! ## The decoders, for given copies -/

/-- The first decoder: all copies turn the phase of the same `x`. -/
def addPhases (D : Fin m → Test n r) (I : Instance n (r + c)) : Law (Str n) := readOut fun x => ∏ j, turn (gap (D j) I x)

open Classical in
/-- The OR of some bits. -/
def anyBit {J : Type} (b : J → F2) : F2 := if b = 0 then 0 else 1

/-- The second decoder: each copy makes a single pass on an `x` of its own, and the outcomes are combined by a bitwise OR. -/
def singlePasses (D : Fin m → Test n r) (I : Instance n (r + c)) : Law (Str n) :=
  (Law.pi fun j => readOut fun x => gap (D j) I x).map fun y i => anyBit fun j => y j i

/-- The output probabilities of a decoder whose copies have independent coins. -/
def withCopies (𝒟 : Law (Test n r)) (decoder : (Fin m → Test n r) → Instance n (r + c) → Law (Str n))
    (I : Instance n (r + c)) (y : Str n) : ℝ :=
  ((copy 𝒟).iid (Fin m)).ex fun D => (decoder D I).mass y

/-- What is used about `ε` and `L = ⌈log₂ (1 / ε)⌉ + 9`. -/
structure Scale (ε : ℝ) (L : ℕ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1 / 2 ^ 10
  nineteen_le : 19 ≤ L
  inv_pow_le : 1 / 2 ^ L ≤ ε / 512

end AddingPhases
