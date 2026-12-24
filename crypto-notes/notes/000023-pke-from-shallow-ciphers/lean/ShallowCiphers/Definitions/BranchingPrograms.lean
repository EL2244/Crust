import ShallowCiphers.Definitions

/-! # Verifiers that are branching programs

Part II of the paper weakens the hypothesis on short witnesses: the verifier may be an algebraic branching program of
polynomial size. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

/-- f has an algebraic branching program of size B (Section 7.1): there is a list 1 = p₀, p₁, ..., p_B = f of functions, each
of which is a sum of earlier ones times affine functions. An affine function is a sum of input bits and constants. -/
def HasProgram {α : Type} [Bits α] (f : α → F2) (B : ℕ) : Prop :=
  ∃ (p : ℕ → α → F2) (affine : ℕ → ℕ → α → F2), (∀ i j, affine i j ∈ Submodule.span F2 (inputs α)) ∧
    p 0 = 1 ∧ (∀ i < B, p (i + 1) = ∑ j ≤ i, p j * affine i j) ∧ p B = f

/-- Short witnesses are hard at the exponent σ, for a verifier that is a branching program (Definition 9.1(b)). -/
def ProgramWitnessesAreHard (σ : ℝ) : Prop := ∃ c, ∀ᶠ v in atTop, ∃ p ≤ v ^ c, ∃ Ver : Str p × Str v → F2,
  HasProgram Ver (v ^ c) ∧ ¬DecidedInSize (fun y => ∃ k, Ver (y, k) = 1) (expSize σ v)

/-- Sums are hard at the exponent σ (Definition 9.19). No circuit of size 2^(v^σ) adds up the values of some branching
program over v of its input bits. -/
def SumsAreHard (σ : ℝ) : Prop := ∃ c, ∀ᶠ v in atTop, ∃ p ≤ v ^ c, ∃ M : Str p × Str v → F2,
  HasProgram M (v ^ c) ∧ ¬HasCirc (fun y => ∑ x, M (y, x)) (expSize σ v)

end ShallowCiphers
