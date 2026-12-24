import RandomWiring.Definitions.Basic

/-!
# The substitution-permutation network

A state has `h` columns of `a` words. Rounds and levels are numbered as in the paper, and columns and words from 0.
-/

noncomputable section
namespace RandomWiring
open Complexity Filter

/-- A column, and the number of a word in it. -/
abbrev Position (a h : ℕ) : Type := Fin h × Fin a

/-- Plaintexts, ciphertexts, keys and round constants are states. -/
abbrev State (F : Type) (a h : ℕ) : Type := Position a h → F

abbrev Wiring (a h : ℕ) : Type := Equiv.Perm (Position a h)

/-- One S-box, one matrix and one wiring serve all rounds. -/
structure Network (F : Type) (a h : ℕ) where
  S : Equiv.Perm F
  M : Matrix (Fin a) (Fin a) F
  W : Wiring a h

variable {F : Type} [Words F] {a h : ℕ}

namespace Network

/-- A round up to its key addition: permute the words, apply the S-boxes, and multiply each column by the matrix. -/
def round (N : Network F a h) (x : State F a h) : State F a h :=
  fun u => ∑ j, N.M u.2 j * N.S (x (N.W (u.1, j)))

/-- `N.encrypt κ r x` is the state after `r` rounds, for the round keys `κ` and the plaintext `x`. -/
def encrypt (N : Network F a h) (κ : ℕ → State F a h) : ℕ → State F a h → State F a h
  | 0, x => x + κ 0
  | r + 1, x => N.round (N.encrypt κ r x) + κ (r + 1)

/-- The cipher with `r` rounds, the key schedule `f` and the round constants `c`, as a function of key and plaintext. -/
def cipher (N : Network F a h) (r : ℕ) (f : ℕ → State F a h → State F a h) (c : ℕ → State F a h) (k : State F a h) :
    State F a h → State F a h :=
  N.encrypt (fun ℓ => f ℓ k + c ℓ) r

end Network

/-- The number `n` of bits in a state. -/
def blockLength (F : Type) [Words F] (a h : ℕ) : ℕ := h * a * width F

/-- The number `D` of rounds that must pass before every word can depend on every other. -/
def diffusion (a h : ℕ) : ℝ := Real.logb a (h * a : ℕ)

/-- Round constants that are independent and uniform at the levels in `T`, and fixed at the others. -/
def randomOn (T : Finset ℕ) (fixed : ℕ → State F a h) : Law (ℕ → State F a h) :=
  law fun c : T → State F a h => Function.updateFinset fixed T c

/-! ## The assumption -/

variable (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F)

/-- **Key recovery is hard at the exponent `s`** for the cipher with `r h` rounds that adds the key itself in every
round: for all large `h`, with probability at least 1/4 over the wiring and the constants, no attacker of size
`2 ^ n ^ s` recovers more than 3/4 of the keys. -/
def HardAtExponent (r : ℕ → ℕ) (s : ℝ) : Prop :=
  ∀ᶠ h in atTop, (1 / 4 : ℝ) ≤ ((unif (Wiring a h)).prod (randomOn (.range (r h + 1)) 0)).pr fun (W, c) =>
    KeyRecoveryHard (Network.cipher ⟨S, M, W⟩ (r h) (fun _ k => k) c) (unif _) (subexp s (blockLength F a h)) (3 / 4)

/-- The general theorem needs random constants only near these five levels. -/
def fiveLevels (s D : ℝ) : List ℝ :=
  [(1 - 0.15 * s) * D, (1 - 0.13 * s) * D, D + 2 * √D, D + D ^ (2 / 3 : ℝ), (1 + 0.001 * s) * D]

/-- The assumption of the general theorem, for `h` columns. Some cipher with at most `C log n` rounds, a key schedule of
size `n ^ C` that begins with the key itself, and five well-placed random constants hides a fraction `ε` of its keys, in
some distribution, with probability `ε` over the wiring and the constants. -/
def SomeCipherIsHard (s ε : ℝ) (C h : ℕ) : Prop :=
  let n := blockLength F a h
  let D := diffusion a h
  ∃ (r : ℕ) (f : ℕ → State F a h → State F a h) (T : Finset ℕ) (fixed : ℕ → State F a h) (keys : Law (State F a h)),
    r ≤ C * Real.logb 2 n ∧ f 0 = id ∧ (∀ ℓ, HasCirc (f ℓ) (n ^ C)) ∧
    (∀ x ∈ fiveLevels s D, ∃ ℓ ∈ T, ℓ ≤ r ∧ |ℓ - x| ≤ √D) ∧
    ε ≤ ((unif (Wiring a h)).prod (randomOn T fixed)).pr fun (W, c) =>
      KeyRecoveryHard (Network.cipher ⟨S, M, W⟩ r f c) keys (subexp s n) (1 - ε)

end RandomWiring
