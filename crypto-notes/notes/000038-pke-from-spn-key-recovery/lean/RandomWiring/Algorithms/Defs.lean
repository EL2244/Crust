import RandomWiring.Definitions.RandomMatrix
import Shared.Complexity.Bits.Basic

/-!
# The solver, pseudorandom formulas, and recovery procedures

If the public-key scheme is insecure, then there is a natural property, or else there are pseudorandom formulas and the
hint problem is easy. Either case gives a *recovery procedure*, which notices a fault without seeing the fault-free
ciphertexts. Nothing here depends on the design of the cipher.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography

/-! ## The hint problem -/

/-- The hints for the hidden bits `V`: the right guess for bit `q` has the hint `labels q`, and the wrong one a uniform
string. -/
def hints {I : Type} [Finite I] {l : ℕ} (V : I → F2) (labels : I → Str l) : Law (I → F2 → Str l) :=
  law fun (noise : I → Str l) q b => if b = V q then labels q else noise q

/-- The hint problem of length `l` is solved in size `Z` (Definitions 8.6 and 8.8, in the form that Fact 8.7 gives
them). Whenever the labels are a function `φ` of size about `l ^ 3` of a public parameter and at most `l` hidden bits, a
random circuit of size `Z` guesses any given hidden bit with advantage `1 / Z`, for all parameters and hidden bits. -/
def HintSolved (l Z : ℕ) : Prop :=
  ∀ (R I : Type) [Bits R] [Fintype I] (φ : R × (I → F2) → I → Str l) (T : ℕ),
    Fintype.card I ≤ l → HasCirc φ T → T + len R ≤ l ^ 3 → ∀ q,
    ∃ solver : Law (R × (I → F2 → Str l) → F2), (∀ A ∈ solver.support, HasCirc A Z) ∧
      ∀ ρ V, 1 / 2 + 1 / (Z : ℝ) ≤ (solver.prod (hints V (φ (ρ, V)))).pr fun p => p.1 (ρ, p.2) = V q

/-- The number `y` is `γ`-easy (Definition 8.12). -/
def Easy (γ y : ℕ) : Prop := HintSolved (2 ^ y) (2 ^ y ^ γ)

/-- Some random function of depth `e` on `μ` bits has a truth table that looks uniform to tests of size `Z`. -/
def PseudorandomFormulas (μ e Z : ℕ) : Prop :=
  ∃ Ψ : Law (Str μ → F2), (∀ ψ ∈ Ψ.support, HasDepth e ψ) ∧ Ψ ≈[Z, 1 / Z] unif _

/-! ## Recovery procedures -/

section
variable {F X Q : Type} [AddCommGroup X] [Bits X] {μ : ℕ}

/-- The plaintexts `x q b p` *test* the words `V q` (Definition 13.1). Here `E` is the intended cipher, `faulty ψ` is
its copy with the fault that carries a formula `ψ` of depth `e`, the word `b` is a guess for `V q`, and `p` is the input
of the formula. -/
structure Tests (e d : ℕ) (E : X → X) (faulty : (Str μ → F2) → X → X) (x : Q → F → Str μ → X) (V : Q → F) : Prop where
  /-- The fault shows exactly when it is switched on and the guess is wrong. -/
  shows : ∀ q b p, ∃ Γ : X, (Γ = 0 ↔ b = V q) ∧
    ∀ ψ, HasDepth e ψ → faulty ψ (x q b p) = E (x q b p) + if ψ p = 1 then Γ else 0
  /-- The fault-free ciphertexts have depth `d` as functions of `p`. -/
  shallow : ∀ q b i, HasDepth d fun p => bit i (E (x q b p))

end

/-- A recovery procedure (Definition 14.1) draws a formula for the switch, and then finds the tested words from the
plaintexts and their faulty ciphertexts, except with probability `δ`. It may use a circuit `E` of size `Z` that computes
the intended cipher from the tested words and an auxiliary input `σ`. (In the paper, this circuit decodes the key and
then encrypts.) -/
structure RecoveryProcedure (F X Q Aux : Type) [Words F] [AddCommGroup X] [Bits X] [Finite Q] [Bits Aux]
    (μ e d Z : ℕ) (δ : ℝ) where
  Coins : Type
  coins : Law Coins
  switch : Coins → Str μ → F2
  depth_switch : ∀ ω, HasDepth e (switch ω)
  recover : Coins → (Aux × (Q → F) × X → X) → Aux × (Q → F → Str μ → X) × (Q → F → Str μ → X) → Q → F
  size_recover : ∀ ω E, HasCirc E Z → HasCirc (recover ω E) (2 ^ μ ^ 2)
  recovers : ∀ E, HasCirc E Z → ∀ σ V faulty x, Tests e d (fun y => E (σ, V, y)) faulty x V →
    (coins.pr fun ω => recover ω E (σ, x, fun q b p => faulty (switch ω) (x q b p)) ≠ V) ≤ δ

/-- There is a recovery procedure for blocks of `n` bits, up to `n ^ 2` tested words and `Z` bits of auxiliary input. -/
def HasRecoveryProcedure (F : Type) [Words F] (n μ e d Z : ℕ) (δ : ℝ) : Prop :=
  ∀ (X Q Aux : Type) [AddCommGroup X] [Bits X] [LinearBits X] [Fintype X] [Fintype Q] [Bits Aux] [Finite Aux],
    len X = n → Fintype.card Q ≤ n ^ 2 → len Aux ≤ Z → Nonempty (RecoveryProcedure F X Q Aux μ e d Z δ)

end RandomWiring
