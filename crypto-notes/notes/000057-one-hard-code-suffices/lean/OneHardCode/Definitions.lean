import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Algebra.Codes.Defs

/-!
# The hypotheses and the conclusion

Attackers are Boolean circuits with arbitrary gates of two inputs. `μ ≈[S, ε] ν` says that circuits of size `S` have advantage
at most `ε`, and `Polynomially` asks for size `n ^ j` and advantage `1 / n ^ j`, for every `j` and all large `n`. These notions,
syndrome decoding and LPN come from the shared library.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Filter Matrix

/-- Binary matrices with `r` rows and `n` columns. -/
abbrev Mat (r n : ℕ) : Type := Matrix (Fin r) (Fin n) F2

/-- A claim holds with hardness `2 ^ k`: for circuits of size `2 ^ k`, with advantage or success `2 ^ (-k)`. -/
def WithBitsOfSecurity (k : ℝ) (claim : ℕ → ℝ → Prop) : Prop := claim ⌊(2 : ℝ) ^ k⌋₊ (2 ^ (-k))

/-! ## The given code -/

/-- A matrix drawn from `code`, with the syndrome of an independent vector drawn from `errors`. -/
def syndromes {r n : ℕ} (code : Law (Mat r n)) (errors : Law (Str n)) : Law (Mat r n × Str r) :=
  code.bind fun H => errors.map fun e => (H, H *ᵥ e)

/-- Some distribution of matrices with `N` columns and at least `cN` rows, and some distribution of at most `c' Nᵃ` errors, have
syndromes that look uniform with hardness `2 ^ (c Nᵃ)`. Neither distribution has to be samplable. -/
def VeryHardCodeOfLength (a c c' : ℝ) (N : ℕ) : Prop :=
  ∃ (r : ℕ) (code : Law (Mat r N)) (errors : Law (Str N)),
    c * N ≤ r ∧ (∀ e ∈ errors.support, (hammingNorm e : ℝ) ≤ c' * (N : ℝ) ^ a) ∧
    WithBitsOfSecurity (c * (N : ℝ) ^ a) fun S ε => syndromes code errors ≈[S, ε] code.prod (unif _)

/-- **The hypothesis of Theorem 1.1:** there is such a code at every large length. -/
def VeryHardCodeExists (a : ℝ) : Prop := ∃ c c' : ℝ, 0 < c ∧ ∀ᶠ N in atTop, VeryHardCodeOfLength a c c' N

/-- The same rows, weight and hardness, but the errors may depend on the matrix (Definition 7.2). Circuits of size `N ^ c₀` compute
the matrix from a public string, and the errors from that string and independent secret coins. The attacker sees the string and
the syndrome. Neither the string nor the coins have to be samplable. -/
def SampledCodeOfLength (a c c' : ℝ) (c₀ N : ℕ) : Prop :=
  ∃ (p q r : ℕ) (string : Law (Str p)) (coins : Law (Str q)) (H : Str p → Mat r N) (e : Str p × Str q → Str N),
    p ≤ N ^ c₀ ∧ HasCirc H (N ^ c₀) ∧ HasCirc e (N ^ c₀) ∧
    c * N ≤ r ∧ (∀ x ∈ (string.prod coins).support, (hammingNorm (e x) : ℝ) ≤ c' * (N : ℝ) ^ a) ∧
    WithBitsOfSecurity (c * (N : ℝ) ^ a) fun S ε =>
      (string.prod coins).map (fun x => (x.1, H x.1 *ᵥ e x)) ≈[S, ε] string.prod (unif _)

/-! ## Random codes -/

/-- No circuit of size `S` finds the planted vector, which is uniform of weight `t`, from a uniform `r × n` matrix and the
syndrome, with probability above `ε`. -/
def RandomCodeIsHard (n r t : ℕ) (S : ℕ) (ε : ℝ) : Prop := Unpredictable (syndromeDecoding r (fixedWeight n t)) S ε

/-- **The conclusion of Theorem 1.1.** -/
structure RandomCodesAreHard : Prop where
  /-- Decoding `n ^ δ` errors is polynomially hard at every constant rate `1 - ρ`. -/
  decoding : ∀ ρ δ : ℝ, 0 < ρ → ρ < 1 → 0 < δ → δ < 1 →
    Polynomially fun n => RandomCodeIsHard n ⌊ρ * n⌋₊ ⌈(n : ℝ) ^ δ⌉₊
  /-- Any polynomial number of LPN samples with the noise rate `k ^ (-φ)` look uniform. -/
  lpn : ∀ φ : ℝ, 0 < φ → φ < 1 → DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ)

/-! ## Worst-case codes -/

/-- For every circuit of size `S` there is a code of length `N` and distance at least `d` on which the circuit fails, with
probability above `κ`, to find errors of rate `η` from the parity-check matrix and the syndrome. The paper assumes this also
for circuits with coins. -/
def WorstCaseCodeIsHard (N : ℕ) (d η : ℝ) (S : ℕ) (κ : ℝ) : Prop :=
  ∀ decoder : Mat N N × Str N → Str N, HasCirc decoder S →
    ∃ H : Mat N N, (LinearCode.ofParityCheck H).DistanceAtLeast d ∧
      κ < (bernoulliBits (Fin N) η).pr fun e => decoder (H, H *ᵥ e) ≠ e

end OneHardCode
