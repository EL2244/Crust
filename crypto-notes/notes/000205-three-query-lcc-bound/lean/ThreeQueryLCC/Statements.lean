import ThreeQueryLCC.Definitions

/-!
# Reed–Muller codes are optimal for three-query local correction

The results of the paper. They are proved in `ThreeQueryLCC.Main`, with no assumptions.
-/

namespace ThreeQueryLCC

open Fintype (card)
open Real (exp)

/-! ## Three queries -/

/-- **Theorem 1.2.** A code of length `n`, linear or not, that can be corrected with three queries and success
probability `3/4` stores `O(log² n)` bits. -/
def ThreeQueryBound : Prop :=
  ∃ K : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (ρ : ℝ) (C : Set (Fin n → A)),
    2 ≤ n → 0 < ρ → ρ ≤ 1 → IsLCC 3 ρ (1 / 4) C →
    bits C ≤ exp (K * card A ^ 3 / ρ) * log₂ n ^ 2

/-- Put the other way round, a message of `k` bits needs length `2 ^ Ω(√k)`. -/
def ThreeQueryLength : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∃ c > (0 : ℝ),
    ∀ (k n : ℕ) (encode : (Fin k → Bool) ↪ (Fin n → A)), 2 ≤ n → IsLCC 3 ρ (1 / 4) (Set.range encode) →
    (2 : ℝ) ^ (c * √k) ≤ n

/-- **Theorem 1.3.** For a linear code over a finite field, any corrector that beats guessing will do, and the bound is
linear in `1 / ρ`. -/
def FiniteFieldBound : Prop :=
  ∃ K : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (ρ ε : ℝ) (C : LinearCode F (Fin n)),
    2 ≤ n → 0 < ρ → ρ ≤ 1 → BeatsGuessing F ε → IsLCC 3 ρ ε (C : Set (Fin n → F)) →
    C.dim ≤ K * card F / ρ * log₂ n ^ 2

/-- **Theorem 1.4.** Over every field, the reals included, a linear code has dimension `O(log³ n log log n)`, with a
constant that does not depend on the field. The coins may come from any probability space. -/
def AnyFieldBound : Prop :=
  ∃ K : ℝ, ∀ (F : Type) [Field F] [DecidableEq F] (n : ℕ) (ρ ε : ℝ) (C : LinearCode F (Fin n)),
    4 ≤ n → 0 < ρ → ρ ≤ 1 → BeatsGuessing F ε → IsLCCWithAnyCoins 3 ρ ε (C : Set (Fin n → F)) →
    C.dim ≤ K / ρ * log₂ n ^ 3 * log₂ (log₂ n)

/-! ## Constructions -/

/-- **Theorem 1.5.** Over every field there are codes of dimension `k` and length `n = (2k)^(2k)`, so that
`k = Ω(log n / log log n)`. -/
def CodesOverEveryField : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F], ∀ k ≥ 1, ∃ C : LinearCode F (Fin ((2 * k) ^ (2 * k))),
    C.dim = k ∧ ∀ ρ, IsLCC 3 ρ (6 * ρ) (C : Set (Fin ((2 * k) ^ (2 * k)) → F))

/-- The standard example. If a line has at least `d + 2` points, then the Reed–Muller code of degree `d` can be
corrected with `d + 1` queries. Its length is `n = |F| ^ r` and its dimension is `Θ(log^d n)`, so three queries give
`log² n`. -/
def ReedMullerIsCorrectable : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r d : ℕ), d + 2 ≤ card F →
    let C := LinearCode.reedMuller (Fin r) F d
    C.dim = (r + d).choose d ∧ ∀ ρ, IsLCC (d + 1) ρ ((d + 1) * ρ) (C : Set ((Fin r → F) → F))

/-- **The title.** Fix a field with at least four elements, and a small fraction of errors. The quadratic Reed–Muller
code can be corrected with three queries. Up to a constant factor, it stores as much as any code with the same length
and alphabet that can be corrected with success probability `3/4`, and as any linear one whose corrector beats
guessing. -/
def ReedMullerIsOptimal : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ρ : ℝ), 4 ≤ card F → 0 < ρ → ρ ≤ 1 / 12 → ∃ K : ℝ, ∀ r ≥ 1,
    let quadratic : Set ((Fin r → F) → F) := LinearCode.reedMuller (Fin r) F 2
    IsLCC 3 ρ (1 / 4) quadratic ∧
    (∀ C : Set ((Fin r → F) → F), IsLCC 3 ρ (1 / 4) C → bits C ≤ K * bits quadratic) ∧
    ∀ (ε : ℝ) (C : LinearCode F (Fin r → F)), BeatsGuessing F ε → IsLCC 3 ρ ε (C : Set ((Fin r → F) → F)) →
      bits (C : Set ((Fin r → F) → F)) ≤ K * bits quadratic

/-- **Proposition 12.2.** For a fixed finite field, Theorem 1.3 is tight in both `n` and `ρ`, as long as `ρ n` is at
least a fixed power of `n`. -/
def FiniteFieldBoundIsTight : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ∃ c > (0 : ℝ), ∀ (n : ℕ) (ρ ε : ℝ),
    (ρ ≤ 1 / 16 ∧ ε = 1 / 4) ∨ (ρ ≤ 1 / 10 ∧ ε = 1 / 3) → 1 / c ≤ ρ * n →
    ∃ C : LinearCode F (Fin n), IsLCC 3 ρ ε (C : Set (Fin n → F)) ∧ c / ρ * log₂ (ρ * n) ^ 2 ≤ C.dim

/-- Over each alphabet, Theorem 1.2 is tight in `n`. -/
def ThreeQueryBoundIsTight : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 16 →
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : Set (Fin n → A), IsLCC 3 ρ (1 / 4) C ∧ c * log₂ n ^ 2 ≤ bits C

/-! ## More queries -/

/-- **Theorem 5.1(a).** With `q` queries and a corrector that rarely fails, the exponent of `n` is `1 - 2 / (q - 1)`. -/
def ManyQueryBound : Prop :=
  ∀ q ≥ 3, ∃ K : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (ρ ε : ℝ) (C : Set (Fin n → A)),
    2 ≤ n → 0 < ρ → ρ ≤ 1 → ε ≤ (if Odd q then 1 / 4 else 1 / 8) → IsLCC q ρ ε C →
    bits C ≤ exp (K * card A ^ q / ρ) * (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) * log₂ n ^ 2

/-- **Theorem 5.1(b).** For a linear code, any corrector that beats guessing will do, and the constant is polynomial. -/
def ManyQueryLinearBound : Prop :=
  ∀ q ≥ 3, ∃ K : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (ρ ε : ℝ) (C : LinearCode F (Fin n)),
    2 ≤ n → 0 < ρ → ρ ≤ 1 → BeatsGuessing F ε → IsLCC q ρ ε (C : Set (Fin n → F)) →
    bits (C : Set (Fin n → F)) ≤ (card F / ρ) ^ K * (n : ℝ) ^ (1 - 2 / (q - 1) : ℝ) * log₂ n ^ 2

/-! ## The two forms of Definition 1.1 -/

/-- The correctors of `IsLCC` are among those of `IsLCCWithAnyCoins`, and over a finite alphabet they correct the same
codes. -/
def AnyCoinsWillDo : Prop :=
  ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [Nonempty A] (q : ℕ) (ρ ε : ℝ) (C : Set (ι → A)),
    (IsLCC q ρ ε C → IsLCCWithAnyCoins q ρ ε C) ∧ (Finite A → IsLCCWithAnyCoins q ρ ε C → IsLCC q ρ ε C)

end ThreeQueryLCC
