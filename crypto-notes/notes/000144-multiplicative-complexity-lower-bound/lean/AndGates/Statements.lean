import AndGates.Definitions.Construction

/-!
# The results of the paper

The numbers are the paper's. One published theorem is assumed, `LiZhong`, and only Corollary 1.3 uses it.
-/

namespace AndGates

open Complexity Filter Module Real
open scoped fwdDiff

/-! ## Two inputs at once -/

/-- **Lemma 2.2.** If `f` is computed with `a + t` AND gates and `2 t < n`, then a derivative of `f` is constant on an
affine subspace of codimension at most `a`. -/
def TwoInputs : Prop :=
  ∀ (n a t : ℕ) (f : Vec n → 𝔽₂), MC f ≤ a + t → 2 * t < n →
    ∃ d ≠ 0, ∃ F : AffineSubspace 𝔽₂ (Vec n), Nonempty F ∧ n ≤ finrank 𝔽₂ F.direction + a ∧ ∃ b, ∀ x ∈ F, Δ_[d] f x = b

/-- **Theorem 1.2.** A directional affine disperser for a dimension `k ≤ n` needs `⌈3n/2⌉ - k` AND gates. -/
def DispersersNeedGates : Prop :=
  ∀ (n k : ℕ) (f : Vec n → 𝔽₂), k ≤ n → IsDirectionalDisperser k f → ⌈(3 * n / 2 : ℝ)⌉ - k ≤ MC f

/-- **Assumed: the theorem of Li and Zhong** (*Two-source and affine non-malleable extractors for small entropy*,
ICALP 2024, Theorem 8, and Theorem 6.5 of the full version). There are explicit affine non-malleable extractors with one
output bit for dimension `O(log n)`, with any constant error. We ask only for some error below 1/2. -/
def LiZhong : Prop :=
  ∃ (f : ∀ n, Vec n → 𝔽₂) (c ε : ℝ), Explicit f ∧ ε < 1 / 2 ∧
    ∀ᶠ n : ℕ in atTop, IsNonMalleableExtractor (c * logb 2 n) ε (f n)

/-- **Corollary 1.3.** There are explicit functions that need `3n/2 - O(log n)` AND gates. -/
def ExplicitLowerBound : Prop :=
  LiZhong → ∃ (f : ∀ n, Vec n → 𝔽₂) (c : ℝ), Explicit f ∧ ∀ᶠ n : ℕ in atTop, 3 * n / 2 - c * logb 2 n ≤ MC (f n)

/-! ## A single monomial -/

/-- In the field with `2 ^ n` elements, written in any basis, every function `Tr(α x ^ e)` with `α ≠ 0` and every output
bit of `x ^ e` needs `A` AND gates, and all `n` output bits together need `A + n - 1`. -/
structure PowerNeeds (n e : ℕ) (A : ℝ) : Prop where
  trace : ∀ (L : BinaryField n) (α : L), α ≠ 0 → A ≤ MC (L.traceMonomial α e)
  bit : ∀ (L : BinaryField n) (i : Fin n), A ≤ MC fun x => L.power e x i
  map : ∀ L : BinaryField n, A + n - 1 ≤ MCMap (L.power e)

/-- **Theorem 3.1(i).** -/
def DegreeFour : Prop := ∀ n : ℕ, Odd n → 19 ≤ n → PowerNeeds n 15 ((11 * n - 39) / 10)

/-- **Theorem 3.1(ii).** -/
def DegreeFive : Prop := ∀ n : ℕ, Odd n → 11 ≤ n → PowerNeeds n 31 ((7 * n - 29) / 6)

/-- **Theorem 3.1(iii).** -/
def GrowingDegree : Prop :=
  ∀ n : ℕ, n.Prime → 13 ≤ n →
    PowerNeeds n (2 ^ (⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1)
      (3 * n / 2 - 2 * (n : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ) - 5 / 2)

/-- The three cases of Theorem 3.3, for a dimension `k < n`. -/
def LargeEnough (n r k : ℕ) : Prop :=
  k < n ∧ (Odd n ∧ r = 3 ∧ 2 * n + 13 ≤ 5 * k ∨ Odd n ∧ r = 4 ∧ n + 11 ≤ 3 * k ∨
    n.Prime ∧ 2 ≤ r ∧ (r + 2 * n / r : ℝ) ≤ k ∧ 2 * √(n * (r - 1)) ≤ k)

/-- **Theorem 3.3.** The form `M_(r,β)`, the trace of `β` times the Moore determinant, is not identically zero on a
subspace of dimension `k`. -/
def MooreFormNonzero : Prop :=
  ∀ n r k : ℕ, LargeEnough n r k → ∀ (L : BinaryField n) (V : Submodule 𝔽₂ L), finrank 𝔽₂ V = k → ∀ β : L, β ≠ 0 →
    ∃ a : Fin r → L, (∀ i, a i ∈ V) ∧ Algebra.trace 𝔽₂ L (β * (Matrix.of fun b i : Fin r => a i ^ 2 ^ b.val).det) ≠ 0

/-- **Corollary 3.4**, for one output and for all of them. -/
def MonomialCount : Prop := ∀ n r k : ℕ, LargeEnough n r k → PowerNeeds n (2 ^ (r + 1) - 1) ((3 * n - 1) / 2 - k)

/-- The two examples of Section 3: 32 gates for `x ^ 31` on 31 bits, and, from Corollary 3.4, 1312 gates for `x ^ 4095`
on 1009 bits. -/
def MonomialExamples : Prop := PowerNeeds 31 31 32 ∧ PowerNeeds 1009 4095 1312

/-- **The claim of the title at prime lengths, with nothing assumed.** In a suitable basis the monomial of
Theorem 3.1(iii) is explicit, and it needs `3n/2 - O(n^(2/3))` AND gates. -/
def ExplicitAtPrimes : Prop :=
  ∃ f : ∀ n, Vec n → 𝔽₂, Explicit f ∧ ∀ n : ℕ, n.Prime → 13 ≤ n →
    (∃ L : BinaryField n, f n = L.traceMonomial 1 (2 ^ (⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1)) ∧
      3 * n / 2 - 2 * (n : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ) - 5 / 2 ≤ MC (f n)

/-- The remark after Theorem 3.1. Taken with all its `n` outputs, the same monomial is an explicit map that needs
`5n/2 - O(n^(2/3))` AND gates. -/
def ExplicitMapAtPrimes : Prop :=
  ∃ f : ∀ n, Vec n → Vec n, ExplicitMap f ∧ ∀ n : ℕ, n.Prime → 13 ≤ n →
    (∃ L : BinaryField n, f n = L.power (2 ^ (⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ + 1) - 1)) ∧
      5 * n / 2 - 2 * (n : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ) - 7 / 2 ≤ MCMap (f n)

/-! ## A disperser with only 3n/2 gates -/

/-- **Theorem 4.1.** The constant 3/2 in Theorem 1.2 is optimal. -/
def CheapDisperser : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ f : Vec n → 𝔽₂,
    IsDirectionalDisperser ⌈(n : ℝ) ^ (0.98 : ℝ)⌉₊ f ∧ MC f ≤ 3 * n / 2 + (n : ℝ) ^ (0.99 : ℝ)

/-! ## Hardness on average -/

/-- **Theorem 5.1.** There are explicit functions with which every circuit of `1.065 n` AND gates has exponentially
small correlation. -/
def HardOnAverage : Prop :=
  ∃ (f : ∀ n, Vec n → 𝔽₂) (δ : ℝ), Explicit f ∧ 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ g : Vec n → 𝔽₂, MC g ≤ (1.065 * n : ℝ) → correlation (f n) g ≤ 2 ^ (-δ * n)

/-- **Theorem 5.3.** With admissible parameters, the function of Construction 5.2 has correlation at most `6 · 2^(-τ)`
with every circuit of `A` AND gates. -/
def CorrelationBound : Prop :=
  ∀ (q m χ e s γ τ A : ℕ) (P : Construction q m χ e), Admissible q m χ e s γ τ A →
    ∀ g : Vec (q + 2 * m) → 𝔽₂, MC g ≤ A → correlation P.function g ≤ 6 / 2 ^ τ

/-- **Remark 5.4.** These parameters for `n = 2 ^ 20` are admissible, and `1.046 n` AND gates give a correlation below
`2 ^ (-40)`. -/
def CorrelationExample : Prop :=
  Admissible (2 ^ 20 - 2 * 1340) 1340 1276 114 61974 60 43 ⌈(1.046 * 2 ^ 20 : ℝ)⌉₊ ∧
    ∀ (P : Construction (2 ^ 20 - 2 * 1340) 1340 1276 114) (g : Vec (2 ^ 20) → 𝔽₂),
      MC g ≤ ⌈(1.046 * 2 ^ 20 : ℝ)⌉₊ → correlation P.function g < 1 / 2 ^ 40

/-! ## Checks on the definitions -/

/-- Every map has a circuit, so the least number of AND gates is attained. -/
def MinimumAttained : Prop :=
  ∀ (n m : ℕ) (f : Vec n → Vec m), ∃ C, C.Over andXor ∧ Computes C f ∧ andCount C = MCMap f

/-- The functions that need no AND gate are exactly the affine ones. -/
def FreeIffAffine : Prop := ∀ (n : ℕ) (f : Vec n → 𝔽₂), MC f = 0 ↔ ∃ (a : Vec n) (c : 𝔽₂), ∀ x, f x = a ⬝ᵥ x + c

/-- The classical bound: the product of `n` bits needs exactly `n - 1` AND gates. -/
def ProductOfAllBits : Prop := ∀ n : ℕ, MC (fun x : Vec n => ∏ i, x i) = n - 1

/-- Explicit families need only polynomially many AND gates. -/
def ExplicitIsCheap : Prop := ∀ f, Explicit f → ∃ c, ∀ n, MC (f n) ≤ n ^ c + c

/-- Some functions need about `2 ^ (n/2)` AND gates. The quotient is rounded down. -/
def HardFunctionsExist : Prop := ∀ᶠ n : ℕ in atTop, ∃ f : Vec n → 𝔽₂, 2 ^ (n / 2 - 1) < MC f

/-- The fields exist. -/
def FieldsExist : Prop := ∀ n : ℕ, 0 < n → Nonempty (BinaryField n)

/-- The choices in Construction 5.2 can be made for all admissible parameters. -/
def ConstructionsExist : Prop :=
  ∀ q m χ e s γ τ A : ℕ, Admissible q m χ e s γ τ A → Nonempty (Construction q m χ e)

/-- Without the word "explicit", the assumed theorem is proved here, for every constant error. -/
def ExtractorsExist : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ f : Vec n → 𝔽₂, IsNonMalleableExtractor (3 * logb 2 n) ε f

end AndGates
