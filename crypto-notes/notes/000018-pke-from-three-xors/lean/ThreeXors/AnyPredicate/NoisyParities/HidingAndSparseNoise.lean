import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import Foundations.Circuit.ClassW
import Foundations.Circuit.Majority
import Foundations.Math.Growth
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Prob.Rare

/-! # Hidden strings, sparse noise and shallow functions

Three definitions for building a weak pseudorandom function from a table with rare errors: `Hides`, `Thin` and
`HasShallowWeakPrf`.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoisyTools
open Pke Pke.Keys Pke.Split Finset

/-- The advantage 2^-L. -/
abbrev err (L : ℕ) : ℝ := 1 / ((2 ^ L : ℕ) : ℝ)

/-- Given the public part `P`, the string `Y` is indistinguishable from uniform. -/
def Hides {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Bits α] [Bits β] [Finite β] [Nonempty β] (s : ℕ) (ε : ℝ)
    (P : Ω → α) (Y : Ω → β) : Prop :=
  (law fun ω => (P ω, Y ω)) ≈[s, ε] law fun p : Ω × β => (P p.1, p.2)

/-- Each single bit of the noise e is 1 with probability at most δ. The bits need not be independent. This has nothing
to do with thin tables. -/
def Thin {Ω A : Type} [Finite Ω] [Nonempty Ω] (δ : ℝ) (e : Ω → A → F2) : Prop :=
  ∀ a, ((unif Ω).pr fun ω => e ω a = 1) ≤ δ

/-- There is a function f of a key and an input, each of at most 2^w bits, that D layers of quadratic polynomials of
width 2^w compute, as does a branching program of size 2^w. Its values at 2^(4n+3) public inputs are pseudorandom
against size 2^L with advantage 2^-L.

The inputs P need not be uniform. For fixed coins, each of their bits is a constant, or a key bit plus a constant. -/
def HasShallowWeakPrf (n w D L : ℕ) : Prop :=
  ∃ (κ π : ℕ) (f : V κ → V π → F2), κ ≤ 2 ^ w ∧ π ≤ 2 ^ w ∧
    HasTower (fun p : V κ × V π => f p.1 p.2) D (2 ^ w) ∧ HasProg (fun p : V κ × V π => f p.1 p.2) (2 ^ w) ∧
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (P : Ω → V κ → V (4 * n + 3) → V π), (∀ ω, IsShift (P ω)) ∧
      Hides (2 ^ L) (err L) (fun p : Ω × V κ => P p.1 p.2) fun p a => f p.2 (P p.1 p.2 a)

end NoisyTools
