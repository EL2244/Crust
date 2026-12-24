import Mathlib
import Shared.Cryptography.Definitions.Encryption
import BlockCiphers.Standard.Learning
import CircuitMinimization.Definitions.Lookups

/-! # Definitions

From the shared library: `F2` is the field of bits, `Str n` the type of strings of n bits, and `Law α` that of the distributions
on α with finite support. `HasCirc f s` says that a circuit with at most s gates of fan-in two computes f, and `μ ≈[S, ε] ν` that
circuits of size S tell μ from ν with advantage at most ε. Encryption schemes, their running time and the chosen-ciphertext game
are also the library's. -/

noncomputable section
namespace CircuitMinimization
open Complexity Cryptography Filter Real

/-! ## Circuit minimization -/

/-- A Boolean function of n variables. It is at the same time its own truth table, a string with one position for each of
the 2^n points, so it can be the input of another circuit. -/
abbrev TruthTable (n : ℕ) : Type := Str n → F2

/-- Some circuit with at most s gates computes f. Here s may be any nonnegative real number. -/
abbrev HasSize {X : Type} [Bits X] (f : X → F2) (s : ℝ) : Prop := HasCirc f ⌊s⌋₊

/-- The test solves Gap-MCSP[s, S]. It accepts every function of size s and rejects every function that needs more than S gates. -/
def SolvesGap {n : ℕ} (test : TruthTable n → F2) (s S : ℝ) : Prop :=
  ∀ f : TruthTable n, (HasSize f s → test f = 1) ∧ (¬HasSize f S → test f = 0)

/-- **The assumption**, for tables of N = 2^n bits: no circuit of size N^(1 + δ) solves Gap-MCSP[s, N^δ]. -/
def MinimizationIsHard (n : ℕ) (s δ : ℝ) : Prop :=
  let N : ℝ := 2 ^ n
  ¬∃ test : TruthTable n → F2, HasSize test (N ^ (1 + δ)) ∧ SolvesGap test s (N ^ δ)

/-! ## The conclusion -/

/-- A public-key encryption scheme for one-bit messages. Key generation, encryption and decryption are three machines that run in
time polynomial in the security parameter t. -/
structure PolyTimeScheme : Type where
  (publicLength secretLength cipherLength : ℕ → ℕ)
  scheme : ∀ t, Encryption (Str (publicLength t)) (Str (secretLength t)) F2 (Str (cipherLength t))
  efficient : Encryption.IsEfficient scheme

/-- At the parameter t the scheme is T-CCA-secure: all keys but a fraction 1/T decrypt every honest ciphertext correctly, and circuits
of size T have advantage at most 1/T in an adaptive chosen-ciphertext attack. -/
def PolyTimeScheme.CcaSecure (E : PolyTimeScheme) (t T : ℕ) : Prop :=
  (E.scheme t).CorrectForMostKeys (1 / T) ∧ (E.scheme t).CCA T (1 / T)

/-- At the parameter t the scheme is T-CCA-secure for T = t^((log log t)^γ). -/
def IsSecure (E : PolyTimeScheme) (γ : ℝ) (t : ℕ) : Prop := E.CcaSecure t ⌈(t : ℝ) ^ logb 2 (logb 2 t) ^ γ⌉₊

/-- E is secure under the assumption H. If H holds at infinitely many lengths n, then E is secure for infinitely many t, and if
H holds at all large lengths, then E is secure for all large t. -/
def SecureUnder (E : PolyTimeScheme) (γ : ℝ) (H : ℕ → Prop) : Prop :=
  ((∃ᶠ n in atTop, H n) → ∃ᶠ t in atTop, IsSecure E γ t) ∧ ((∀ᶠ n in atTop, H n) → ∀ᶠ t in atTop, IsSecure E γ t)

/-! ## Learning, weak pseudorandom functions and natural proofs -/

/-- Circuits with n inputs and s gates are learnable in size T. The learner is a random circuit of size T that reads T examples
and a new point. For every function f of size s and every distribution of points, it predicts the new label three times out of four.
A larger T only helps (`Learnable.mono`). -/
def Learnable (n s T : ℕ) : Prop := BlockCiphers.Standard.CanLearn (fun (f : TruthTable n) _ => HasCirc f s) T (1 / 4)

/-- Learning circuits with n inputs and s gates takes size more than 2^(δ n). -/
def LearningIsHard (n : ℕ) (s δ : ℝ) : Prop := ¬Learnable n ⌊s⌋₊ ⌊(2 : ℝ) ^ (δ * n)⌋₊

/-- There is a weak pseudorandom function on n bits that has, for each key, a circuit with s gates. Circuits of size q = 2^(δ n) tell
its values at q random points from independent uniform bits with advantage below 1/4. F is the distribution of the function and D that
of the points. Neither has to be samplable. -/
def WeakPrfExists (n : ℕ) (s δ : ℝ) : Prop :=
  let q := ⌊(2 : ℝ) ^ (δ * n)⌋₊
  ∃ (F : Law (TruthTable n)) (D : Law (Str n)), (∀ f ∈ F.support, HasSize f s) ∧ ∃ ε < 1 / 4,
    (F.bind fun f => (D.map fun x => (x, f x)).iid (Fin q)) ≈[q, ε] (D.prod (unif F2)).iid (Fin q)

/-- There is a natural property against size s. A circuit of size N = 2^n accepts at least half of all truth tables, and none
that has size s. -/
def NaturalPropertyExists (n : ℕ) (s : ℝ) : Prop :=
  ∃ test : TruthTable n → F2, HasCirc test (2 ^ n) ∧ 1 / 2 ≤ (unif (TruthTable n)).pr (test · = 1) ∧
    ∀ f : TruthTable n, HasSize f s → test f = 0

end CircuitMinimization
