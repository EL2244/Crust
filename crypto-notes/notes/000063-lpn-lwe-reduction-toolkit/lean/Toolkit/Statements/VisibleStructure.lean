import Toolkit.Definitions.Reductions
/-! # Statements of Section 8: visible structure in the matrix -/
namespace Toolkit
noncomputable section
open Matrix

/-! ## Small entries -/

/-- An `m × N` matrix modulo `q` whose entries are independent and uniform in `{0, …, β - 1}`. -/
def digitMatrix (q β m N : ℕ) [NeZero β] : Law (Matrix (Fin m) (Fin N) (ZMod q)) :=
  ((inRing (ZMod q) (interval 0 β)).iid (Fin N)).iid (Fin m)

/-- Given a matrix `A` from `𝒜`, find a nonzero integer vector `z` with entries in `[-b, b]` and `zᵀ A = 0`. The answer is
given modulo `q`, and has to be nonzero modulo `q`. -/
def SIS {q m n : ℕ} (𝒜 : Law (Matrix (Fin m) (Fin n) (ZMod q))) (b : ℕ) :
    Search (Matrix (Fin m) (Fin n) (ZMod q)) Unit (Fin m → ZMod q) where
  gen := 𝒜.map (·, ())
  win A _ z := z ≠ 0 ∧ (∀ i, ∃ x : ℤ, |x| ≤ b ∧ z i = x) ∧ z ᵥ* A = 0

/-- **Theorem 8.1.** Modulo `q = β ^ ℓ`, a matrix of digits with `n ℓ` columns is as hard as a uniform one with `n` columns:
for decision, for search, and for finding a short vanishing combination of the rows. -/
def DigitMatrix : Prop :=
  ∀ (B : Operations) (q β ℓ n m b c : ℕ) [NeZero q] [NeZero β] [Arith B (ZMod q)] (χ : Law (Fin m → ZMod q)),
    q = β ^ ℓ → ExtractsDigits B q β c →
    let 𝒜 := digitMatrix q β m (n * ℓ)
    let steps := (m + n + 1) * (n + 1) * (ℓ + 1) * (c + 11)
    ReducesBoth B (Plain _ n m χ) { Plain _ (n * ℓ) m χ with matrix := 𝒜 } steps (bound := fun ε => ε) ∧
    Reduces B (SIS (unif (Matrix (Fin m) (Fin n) (ZMod q))) b).adv (SIS 𝒜 b).adv (steps := steps) (bound := fun ε => ε)

/-- The numerical case: a matrix of zeros and ones with 9600 columns. -/
def DigitMatrix.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 15))],
    ReducesBoth B (LWE 640 19200 (2 ^ 15) (Bin 16))
      { LWE 9600 19200 (2 ^ 15) (Bin 16) with matrix := digitMatrix (2 ^ 15) 2 19200 9600 }
      (steps := 2 ^ 43) (bound := fun ε => ε)

/-! ## Two symmetric blocks -/

/-- Uniform among the matrices that consist of two symmetric `n × n` blocks and `t` further rows. -/
def symmetricBlocks (R : Type) [Ring R] [Finite R] (n t : ℕ) : Law (Matrix (Fin (2 * n + t)) (Fin n) R) :=
  (unif _).cond fun A =>
    (A.submatrix (fun i : Fin n => ⟨i, by omega⟩) id).IsSymm ∧ (A.submatrix (fun i : Fin n => ⟨n + i, by omega⟩) id).IsSymm

/-- **Theorem 8.2.** The problem with two symmetric blocks of side `n` lies between the plain problems in the dimensions
`n - g` and `n + g`. -/
def SymmetricBlocks : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n t g c : ℕ) (χ : Law (Fin (2 * n + t) → R)),
    LocalWithResidue R ρ → 2 ≤ g → g < n → Inverts B R c →
    let blocks := { Plain R n _ χ with matrix := symmetricBlocks R n t }
    ReducesBoth B (Plain R (n - g) _ χ) blocks
      (steps := 1000 * (n + 1) ^ 4 * (n ^ 2 + t + c + 1))
      (bound := fun ε => (ε + 8 * (ρ : ℝ)⁻¹ ^ (2 * g + 2)) / spanProbability ρ (n - g) g) ∧
    Reduces B blocks.adv (Plain R (n + g) _ χ).adv
      (steps := 600 * (n + 1) ^ 2 * (n + t + c + 1)) (bound := fun ε => ε + 2 * (ρ : ℝ)⁻¹ ^ g)

/-- The numerical case: two blocks of side 1024 and 8 further rows, from dimension 1020. -/
def SymmetricBlocks.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 65521)],
    ReducesBoth B (LWE 1020 2056 65521 (Bin 16))
      { LWE 1024 2056 65521 (Bin 16) with matrix := symmetricBlocks _ 1024 8 }
      (steps := 2 ^ 71) (bound := fun ε => 1.001 * ε + 2⁻¹ ^ 156)

/-- A different reduction reaches the same target from dimension 1014 in far fewer steps. -/
def SymmetricBlocks.Fast : Prop :=
  ∀ (B : Operations) [Arith B (ZMod 65521)], Inverts B (ZMod 65521) 32 →
    ReducesBoth B (LWE 1014 2056 65521 (Bin 16))
      { LWE 1024 2056 65521 (Bin 16) with matrix := symmetricBlocks _ 1024 8 }
      (steps := 2 ^ 40) (bound := fun ε => 1.001 * ε + 2⁻¹ ^ 140)

end
end Toolkit
