import Mathlib
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.Definitions.Pseudorandomness

/-! # Definitions for the main theorem

Circuits, Turing machines, one-wayness, encryption and Goldreich's function (`localFunction`) are those of the shared
library. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography

/-! ## Levels of security

A `Level` makes a claim about the length n, the size S and the advantage ε = 1/S into an asymptotic one. The library's
`Polynomially` asks for it at every size n^c, and `Subexponentially` at the size 2^(n^δ) for some δ > 0. In the
assumption n is the length of the function's key, and in the conclusions it is the security parameter. -/

/-- The size 2^n. The schemes' keys are much longer than n, so this is subexponential in their length. -/
abbrev Exponentially : Level := AtSize (2 ^ ·)

/-- A claim about the length n and the size S holds at the level L whenever n is a power of two. -/
def AtPowersOfTwo (L : Level) (claim : ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop) : Prop :=
  L fun n S _ => ∀ u, n = 2 ^ u → claim (2 ^ u) S

/-! ## The assumption -/

/-- The predicate of the title: three XORs and an AND gate. -/
def triSumAnd (x : Str 5) : F2 := x 0 + x 1 + x 2 + x 3 * x 4

/-- P equals 1 on half of its inputs. -/
def IsBalanced {k : ℕ} (P : Str k → F2) : Prop := (unif (Str k)).pr (P · = 1) = 1 / 2

/-- For a power of two n, this is n^(1 + 1/d) rounded down to a power of two. -/
def outputs (d n : ℕ) : ℕ := 2 ^ (Nat.log 2 n + Nat.log 2 n / d)

/-- The number m(n) of outputs is at least n^σ for some σ > 1, and is polynomially bounded. -/
def HasPolynomialStretch (m : ℕ → ℕ) : Prop :=
  ∃ (σ : ℝ) (c : ℕ), 1 < σ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ σ ≤ m n ∧ m n ≤ n ^ c

/-- **Assumption 10.1.** The key has n bits, and each of m(n) outputs applies P to k of them. The positions are public,
uniform and independent, so they may repeat. No circuit of a size that L allows finds a preimage with probability
above 1/2. -/
def HardToInvert {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) (L : Level) : Prop :=
  AtPowersOfTwo L fun n _ S => OneWayFamily (unif (Tuples n (m n) k)) (localFunction P) S (1 / 2)

/-! ## The conclusions -/

/-- There is a polynomial-time indistinguishability obfuscator for circuits with n inputs, gates and outputs. This is
the library's `ObfuscationExists` with stronger correctness: almost all coins ρ serve for all circuits at once. -/
def AlmostPerfectObfuscationExists (L : Level) : Prop :=
  ∃ (r p : ℕ → ℕ) (obf : ∀ n, Gates (Fin n) (Fin n) n × Str (r n) → Str (p n)) (eval : ∀ n, Str (p n) × Str n → Str n),
    PolyTime r ∧ Efficient obf ∧ Efficient eval ∧ L fun n S ε =>
      ((unif (Str (r n))).pr fun ρ => ∃ C x, eval n (obf n (C, ρ), x) ≠ C.run x) ≤ ε ∧
      ∀ C C' : Gates _ _ n, C.run = C'.run → (law fun ρ => obf n (C, ρ)) ≈[S, ε] law fun ρ => obf n (C', ρ)

/-- Against polynomial size, the assumption gives encryption secure against chosen-ciphertext attacks. Against
subexponential size, it gives such encryption and also indistinguishability obfuscation, both 2^n-secure. -/
def GivesPublicKeys (assumption : Level → Prop) : Prop :=
  (assumption Polynomially → CCAEncryptionExists Polynomially) ∧
  (assumption Subexponentially → CCAEncryptionExists Exponentially ∧ AlmostPerfectObfuscationExists Exponentially)

end ThreeXors.Paper
