import Toolkit.Definitions.Reductions
/-!
# Statements of Section 4: standard forms

Here and in the other sections, `{ P with secret := σ }` is the problem `P` with one change: its secret is drawn from `σ`.
-/
namespace Toolkit
noncomputable section
open Cryptography Matrix

/-! ## A secret drawn like the error -/

/-- **Theorem 4.1.** The plain problem with `n + g + m` samples reduces to the normal form with `m` samples, in which the
secret is drawn like the error. The `g` spare samples bring the bound close to `ε`. -/
def NormalForm : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n g m c : ℕ) (ψ : Law R),
    LocalWithResidue R ρ → 1 ≤ n → Inverts B R c →
    ReducesBoth B (Plain R n (n + g + m) (ψ.iid _)) { Plain R n m (ψ.iid _) with secret := ψ.iid _ }
      (steps := 40 * (n + g + m + 1) ^ 2 * (n + c + 5))
      (bound := fun ε => ε / spanProbability ρ n g)

/-- The numerical case, with ten spare samples. -/
def NormalForm.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 15))],
    ReducesBoth B (LWE 640 1298 (2 ^ 15) (Bin 16))
      { LWE 640 648 (2 ^ 15) (Bin 16) with secret := (inRing _ (Bin 16)).iid _ }
      (steps := 2 ^ 42) (bound := fun ε => 1.001 * ε)

/-- A uniform matrix `C` and the syndrome `[C | I] e` of an error from `χ`. -/
def systematicSyndrome (R : Type) [Ring R] [Finite R] (n m : ℕ) (χ : Law (Fin (n + m) → R)) :
    Law (Samples R (Fin m) (Fin n)) := do
  let C ← unif (Matrix (Fin m) (Fin n) R)
  let e ← χ
  pure (C, C *ᵥ (e ∘ Fin.castAdd m) + e ∘ Fin.natAdd n)

/-- **Remark 4.2.** Without spare samples, the errors need not be independent. -/
def SystematicForm : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n m c : ℕ) (χ : Law (Fin (n + m) → R)),
    LocalWithResidue R ρ → 1 ≤ n → Inverts B R c →
    Reduces B (Plain R n (n + m) χ).adv (vsUniform (systematicSyndrome R n m χ)).adv
      (steps := 40 * (n + m + 1) ^ 2 * (n + c + 5))
      (bound := fun ε => 7 / 2 * ε)

/-! ## Many secrets with one matrix -/

/-- `(A, A S + E)`, where `S` and `E` have `ℓ` independent columns, drawn like the secret and the error of `P`. -/
def _root_.Cryptography.NoisyEquations.manySecrets {R m n : Type} [Ring R] [Fintype n] (P : NoisyEquations R m n)
    (ℓ : ℕ) : Law (Matrix m n R × Matrix m (Fin ℓ) R) := do
  let A ← P.matrix
  let S ← columns (Fin ℓ) P.secret
  let E ← columns (Fin ℓ) P.error
  pure (A, A * S + E)

/-- **Theorem 4.3.** One uniform matrix serves `ℓ` secrets, with bound `ℓ ε`. The converse holds with bound `ε`. -/
def ManySecrets : Prop :=
  ∀ (B : Operations) (R : Type) [Ring R] [Finite R] [Arith B R] (n m ℓ c c' : ℕ)
    (σ : Law (Fin n → R)) (χ : Law (Fin m → R)),
    1 ≤ ℓ → Draws B σ c → Draws B χ c' →
    let P := { Plain R n m χ with secret := σ }
    Reduces B P.adv (vsUniform (P.manySecrets ℓ)).adv
      (programs := ℓ) (steps := ℓ * (2 * (m + 1) * (n + 3) + c + c')) (bound := fun ε => ℓ * ε) ∧
    Reduces B (vsUniform (P.manySecrets ℓ)).adv P.adv (steps := m) (bound := fun ε => ε)

/-- The numerical case: 256 secrets for binary LPN. -/
def ManySecrets.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 2)], Draws B (lpnError (ZMod 2) (1 / 16)) 8 →
    let P := LPN (ZMod 2) 2048 4096 (1 / 16)
    Reduces B P.adv (vsUniform (P.manySecrets 256)).adv (programs := 256) (steps := 2 ^ 33) (bound := fun ε => 256 * ε)

/-! ## The parity-check form -/

/-- Distinguish `(H, H e)` from uniform, for a uniform `r × m` matrix `H` and `e` from `χ`, or for search find `e`.
These are noisy equations with `e` as the secret and no error. -/
abbrev Syn (R : Type) [Ring R] [Finite R] (r m : ℕ) (χ : Law (Fin m → R)) : NoisyEquations R (Fin r) (Fin m) :=
  { matrix := unif _, secret := χ, error := pure 0 }

/-- **Theorem 4.4.** The plain problem with `n + r` samples and the parity-check form with `r` checks reduce to each
other. -/
def SyndromeForm : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n r m c : ℕ) (χ : Law (Fin m → R)),
    LocalWithResidue R ρ → 11 ≤ n → 11 ≤ r → m = n + r → Inverts B R c →
    let steps := 400 * (m + 1) ^ 2 * (m + c + 5)
    ReducesBoth B (Plain R n m χ) (Syn R r m χ) steps (bound := fun ε => 1.001 * ε + (ρ : ℝ)⁻¹ ^ n) ∧
    ReducesBoth B (Syn R r m χ) (Plain R n m χ) steps (bound := fun ε => 1.001 * ε + (ρ : ℝ)⁻¹ ^ r)

/-- The numerical case: binary codes of length 1280 and dimension 640, with 132 errors. -/
def SyndromeForm.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 2)],
    ReducesBoth B (Dec (ZMod 2) 640 1280 132) (Syn (ZMod 2) 640 1280 (exactWeight _ _ 132))
      (steps := 2 ^ 40) (bound := fun ε => 1.001 * ε + 2⁻¹ ^ 640)

end
end Toolkit
