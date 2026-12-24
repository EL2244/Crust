import Toolkit.Definitions.Reductions
/-! # Statements of Section 5: hints and small secrets -/
namespace Toolkit
noncomputable section
open Cryptography Matrix

/-! ## Equations on the secret or on the error -/

/-- The problem `P` with a hint: distinguish `(A, A s + e, hint s e)` from `(A, b, hint s e)`, for an independent uniform
`b`. -/
def _root_.Cryptography.NoisyEquations.withHint {R m n H : Type} [Ring R] [Finite R] [Fintype m] [Fintype n]
    (P : NoisyEquations R m n) (hint : (n → R) → (m → R) → H) : Decision (Samples R m n × H) where
  real := do
    let A ← P.matrix; let s ← P.secret; let e ← P.error
    pure ((A, A *ᵥ s + e), hint s e)
  random := do
    let A ← P.matrix; let b ← unif _; let s ← P.secret; let e ← P.error
    pure ((A, b), hint s e)

/-- **Theorem 5.1.** Revealing any `k` linear equations on the secret costs `k` unknowns. -/
def ExactEquations : Prop :=
  ∀ (B : Operations) (q n m k : ℕ) [NeZero q] [Arith B (ZMod q)] (χ : Law (Fin m → ZMod q))
    (H : Matrix (Fin k) (Fin (n + k)) (ZMod q)),
    Reduces B (Plain _ n m χ).adv ((Plain _ (n + k) m χ).withHint fun s _ => H *ᵥ s).adv
      (steps := 4 * (m + k + 2) * (n + k + 3) ^ 2) (bound := fun ε => ε)

/-- The numerical case: 64 equations on a secret of length 704. -/
def ExactEquations.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 15))] (H : Matrix (Fin 64) (Fin 704) (ZMod (2 ^ 15))),
    Reduces B (LWE 640 1024 (2 ^ 15) (Bin 16)).adv
      ((LWE 704 1024 (2 ^ 15) (Bin 16)).withHint fun s _ => H *ᵥ s).adv
      (steps := 2 ^ 32) (bound := fun ε => ε)

/-- **Theorem 5.2.** Over a field, revealing `Z e` costs a factor `|S|`, for any set `S` that is likely to contain `Z e`. -/
def NoiseHints : Prop :=
  ∀ (B : Operations) (F : Type) [Field F] [Fintype F] [Arith B F] (n m k : ℕ) (χ : Law (Fin m → F))
    (Z : Matrix (Fin k) (Fin m) F) (S : Finset (Fin k → F)), k ≤ n →
    Reduces B (Plain F n m χ).adv ((Plain F n m χ).withHint fun _ e => Z *ᵥ e).adv
      (programs := S.card) (steps := 4 * (m + 1) * (k + 1) * (n + k + 4))
      (bound := fun ε => S.card * (ε + (Fintype.card F : ℝ)⁻¹ ^ (n - k)) + χ.pr (Z *ᵥ · ∉ S))

/-- The numerical case: 16 parities of the error cost 16 bits. -/
def NoiseHints.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 2)] (Z : Matrix (Fin 16) (Fin 32768) (ZMod 2)),
    let P := Dec (ZMod 2) 16384 32768 160
    Reduces B P.adv (P.withHint fun _ e => Z *ᵥ e).adv
      (programs := 2 ^ 16) (steps := 2 ^ 36) (bound := fun ε => 2 ^ 16 * ε + 2⁻¹ ^ 256)

/-! ## Binary secrets -/

/-- **Theorem 5.3.** Let `σ` be a distribution on `{0, 1} ^ n` that gives no vector probability above `γ`. LWE in dimension
`k` with binomial errors reduces to the problem with a secret from `σ` and errors `√n` times as wide. -/
def BitSecret : Prop :=
  ∀ (B : Operations) (q ρ k g n m η c c' : ℕ) [NeZero q] [Arith B (ZMod q)] (σ : Law (Fin n → ZMod q)) (γ : ℝ),
    PrimePower q ρ → 1 ≤ k → 1 ≤ n → 1 ≤ η → (∀ s ∈ σ.support, ∀ j, s j = 0 ∨ s j = 1) → (∀ s, σ.mass s ≤ γ) →
    Inverts B (ZMod q) c → Draws B (inRing (ZMod q) (Bin η)) c → Draws B σ c' →
    Reduces B (LWE k (k + g + m) q (Bin η)).adv { LWE n m q (Bin (η * n)) with secret := σ }.adv
      (programs := 2 * n) (steps := c' + 30 * (m + k + g + n + 1) * (k + g + n + c + 3) ^ 2)
      (bound := fun ε => 2 * n * ε / spanProbability ρ k g + √(q * (1 + 2 * √(η * n)) ^ k * γ))

/-- A fair bit, as an integer: the paper's `β`. -/
abbrev fairBit : Law ℤ := interval 0 2

/-- The numerical case: a secret of 6272 uniform bits. The errors have variance `100352 / 2 = 224 ^ 2`. -/
def BitSecret.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 15))], Inverts B (ZMod (2 ^ 15)) 40 →
    Draws B (inRing (ZMod (2 ^ 15)) (Bin 16)) 40 → Draws B (inRing (ZMod (2 ^ 15)) fairBit) 1 →
    Reduces B (LWE 640 8842 (2 ^ 15) (Bin 16)).adv
      { LWE 6272 8192 (2 ^ 15) (Bin 100352) with secret := (inRing _ fairBit).iid _ }.adv
      (programs := 12544) (steps := 2 ^ 45) (bound := fun ε => 2 ^ 14 * ε + 2⁻¹ ^ 128)

/-! ## Ternary secrets of fixed weight -/

/-- Uniform among the vectors with entries in `{-1, 0, 1}` and exactly `h` nonzero entries (for `h ≤ n`). -/
def ternary (q n h : ℕ) [NeZero q] : Law (Fin n → ZMod q) :=
  (unif _).cond fun x => (∀ j, x j = 0 ∨ x j = 1 ∨ x j = -1) ∧ hammingNorm x = h

/-- A uniform permutation of `n` places with a uniform sign for each place. -/
def signedShuffle (q n : ℕ) [NeZero q] [NeZero n] : Law ((Fin n → Fin n) × (Fin n → ZMod q)) :=
  (unif _).cond fun x => Function.Bijective x.1 ∧ ∀ i, x.2 i = 1 ∨ x.2 i = -1

/-- **Theorem 5.4.** For an odd modulus, LWE in dimension `k` with errors in `{0, 1}` reduces to the problem with a ternary
secret of length `n` and weight `h`, in which each error is a fair bit plus a draw from `φ`. -/
def TernaryWeight : Prop :=
  ∀ (B : Operations) (q ρ k g n m h c c' : ℕ) [NeZero q] [NeZero n] [Arith B (ZMod q)] (φ : Law ℤ),
    PrimePower q ρ → Odd ρ → 1 ≤ h → h ≤ k → k ≤ min n (2 * h) →
    Inverts B (ZMod q) c → Draws B (inRing (ZMod q) φ) c → Draws B (signedShuffle q n) c' →
    Reduces B (LWE k (k + g + m) q fairBit).adv { LWE n m q (conv fairBit φ) with secret := ternary q n h }.adv
      (steps := c' + 30 * (m + n + g + 1) * (n + g + c + 3) ^ 2)
      (bound := fun ε => ε / spanProbability ρ k g)

/-- The numerical case: length 1024 and weight 512. Here `φ` is uniform on `{-1, 0}`. -/
def TernaryWeight.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 12289)], Inverts B (ZMod 12289) 40 →
    Draws B (inRing (ZMod 12289) (interval (-1) 2)) 1 → Draws B (signedShuffle 12289 1024) (2 ^ 20) →
    Reduces B (LWE 1024 2048 12289 fairBit).adv
      { LWE 1024 1024 12289 (Bin 1) with secret := ternary 12289 1024 512 }.adv
      (steps := 2 ^ 37) (bound := fun ε => 1.001 * ε)

end
end Toolkit
