import Mathlib
import Shared.Complexity.Definitions.Bits
import Shared.Probability.Definitions

/-!
# The ingredients of one stage

A stage uses its seed twice. One part gives *masks*, which choose a sample of symbols from an encoding of the public
string. The other part chooses a *hash function*, which turns the sampled symbols into the next seed. This file defines
the masks, the hash function and the code.

A string of bits is a function `ℕ → F2`, of which each operation reads only an initial segment.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Polynomial

/-- A string of `n` bits, continued by zeros. -/
def pad {n : ℕ} (x : Fin n → F2) (i : ℕ) : F2 := if h : i < n then x ⟨i, h⟩ else 0

/-- A string without its first `n` bits. -/
def skip (n : ℕ) (x : ℕ → F2) (i : ℕ) : F2 := x (n + i)

/-- The mass that has to be taken from `μ` so that no outcome keeps more than `s`. For `s = 2⁻ᵏ` this is the distance from
min-entropy `k`. For strings of `ℓ` bits and `s = (1 + ι) / 2 ^ ℓ` it is the paper's divergence `D_ι` from uniform. -/
def excess {α : Type} [Fintype α] (μ : Law α) (s : ℝ) : ℝ := ∑ a, max (μ.mass a - s) 0

/-! ## Fields -/

/-- A monic polynomial over `F₂`, given by its degree and the exponents of its lower terms. -/
structure Modulus where
  degree : ℕ
  lower : List ℕ
deriving DecidableEq

namespace Modulus
variable (P : Modulus)

/-- The polynomial itself. -/
def poly : F2[X] := X ^ P.degree + ∑ i ∈ range P.degree with i ∈ P.lower, X ^ i

theorem degree_lower_lt : (∑ i ∈ range P.degree with i ∈ P.lower, X ^ i : F2[X]).degree < P.degree := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.1 (mem_filter.1 hi).1
  rw [coeff_X_pow, ite_eq_right (by omega)]

theorem monic : P.poly.Monic := monic_X_pow_add P.degree_lower_lt

/-- The polynomials modulo `P`. -/
abbrev Residue : Type := AdjoinRoot P.poly

/-- The residues form the field with `2 ^ P.degree` elements. -/
def IsField : Prop := Irreducible P.poly

/-- The residue whose coefficients are the first bits of `x`. -/
def ofBits (x : ℕ → F2) : P.Residue := ∑ i ∈ range P.degree, x i • AdjoinRoot.root P.poly ^ i

/-- The residue whose coefficients are the binary digits of `n`. -/
def ofDigits (n : ℕ) : P.Residue := P.ofBits fun i => if n.testBit i then 1 else 0

/-- The coefficients of a residue. -/
def toBits (a : P.Residue) (i : ℕ) : F2 := (AdjoinRoot.modByMonicHom P.monic a).coeff i

end Modulus

/-! ## Masks -/

/-- The mask of the bucket `β`, of which the first `ℓ` bits are used. It is the value at `β` of a polynomial with `θ`
coefficients in the field `W`. The sampler seed `π` lists `ℓ` bits of the constant term and then the other coefficients. -/
def mask (W : Modulus) (θ ℓ : ℕ) (π : ℕ → F2) (β i : ℕ) : F2 :=
  π i + W.toBits (∑ h ∈ range (θ - 1), W.ofBits (skip (ℓ + h * W.degree) π) * W.ofDigits β ^ (h + 1)) i

/-! ## Hashing -/

/-- The parameters of the hash function. The fields `F` and `V` have the degrees that the paper calls `m` and `v`. -/
structure Hash where
  (F V : Modulus)
  (f η logC : ℕ)
deriving DecidableEq

namespace Hash
variable (H : Hash)

/-- The exponents in the condenser are reduced modulo this power of three. -/
def C : ℕ := 3 ^ H.logC

/-- A hash seed is an element `ξ` of `F` followed by an element `ζ` of `V`. -/
def seedLength : ℕ := H.F.degree + H.V.degree

/-- The `k`-th of the `f` field elements to which the `d` elements `Y` are condensed. -/
def condense (d : ℕ) (ξ : H.F.Residue) (Y : ℕ → H.F.Residue) (k : ℕ) : H.F.Residue :=
  ∑ h ∈ range d, Y h * (ξ ^ 2 ^ (H.η * k)) ^ (2 ^ ((H.F.degree - H.η) * k) * h % H.C)

/-- The condenser as a map between strings. -/
def condenseBits (d : ℕ) (ξ Y : ℕ → F2) (i : ℕ) : F2 :=
  H.F.toBits (H.condense d (H.F.ofBits ξ) (fun h => H.F.ofBits (skip (h * H.F.degree) Y)) (i / H.F.degree))
    (i % H.F.degree)

/-- Split `x` into an element `x'` of `V` and the rest, and add `(ζ x', ζ² x', …)` to the rest. -/
def fold (ζ x : ℕ → F2) (i : ℕ) : F2 :=
  x (H.V.degree + i) + H.V.toBits (H.V.ofBits ζ ^ (i / H.V.degree + 1) * H.V.ofBits x) (i % H.V.degree)

/-- The hash of a string `Y` of `d` field elements: condense, and then fold. -/
def apply (d : ℕ) (seed Y : ℕ → F2) : ℕ → F2 := H.fold (skip H.F.degree seed) (H.condenseBits d seed Y)

/-- The parameters suit inputs of `d` field elements and outputs of `ℓ` bits. -/
def Fits (d ℓ : ℕ) : Prop :=
  1 ≤ H.logC ∧ d * Nat.gcd (2 * H.C / 3) H.F.degree ≤ 2 * H.C / 3 ∧ H.V.degree + ℓ ≤ H.f * H.F.degree ∧
    H.η ≤ H.F.degree

instance (d ℓ : ℕ) : Decidable (H.Fits d ℓ) := inferInstanceAs (Decidable (_ ∧ _))

end Hash

/-! ## The base code -/

/-- A tree of AND gates. Each leaf names one of a list of linear forms in the position. -/
inductive AndTree
  | leaf (form : ℕ)
  | and (left right : AndTree)

namespace AndTree

/-- The number of AND gates. A tree holds two stored bits for each. -/
def ands : AndTree → ℕ
  | leaf _ => 0
  | and l r => l.ands + r.ands + 1

/-- The value of a tree when the forms have the values `y` and a bit of `x` is added to every wire that enters a gate. -/
def eval (y : ℕ → F2) : AndTree → (x : ℕ → F2) → F2
  | leaf a, _ => y a
  | and l r, x => (l.eval y (skip 2 x) + x 0) * (r.eval y (skip (2 + 2 * l.ands) x) + x 1)

/-- The sum of the values of several trees, which hold consecutive parts of `x`, and of one more bit of `x`. -/
def evalSum (y : ℕ → F2) : List AndTree → (x : ℕ → F2) → F2
  | [], x => x 0
  | t :: ts, x => t.eval y x + evalSum y ts (skip (2 * t.ands) x)

end AndTree

/-- Extends the first `n` values of `y` by one value for each pair of indices, the sum of the two values that it names. -/
def withSums : List (ℕ × ℕ) → (n : ℕ) → (y : ℕ → F2) → ℕ → F2
  | [], _, y => y
  | (a, b) :: rest, n, y => withSums rest (n + 1) fun i => if i = n then y a + y b else y i

/-- A code that is cheap to read. A position has `r` bits. The linear forms are these bits and then the `sums`. -/
structure BaseCode where
  r : ℕ
  sums : List (ℕ × ℕ)
  formulas : List AndTree
  /-- The number of AND gates in all formulas. -/
  ands : ℕ
  ands_eq : ands = (formulas.map AndTree.ands).sum := by decide +kernel

namespace BaseCode
variable (K : BaseCode)

/-- The number of bits in a block. -/
def blockLength : ℕ := 2 * K.ands + 1

/-- The number of gates that compute a code bit from the linear forms. -/
def gates : ℕ := 3 * K.ands + K.formulas.length

/-- The values of the linear forms at the position `z`. Only the first `r` bits of `z` count. -/
def forms (z : ℕ → F2) : ℕ → F2 := withSums K.sums K.r fun i => if i < K.r then z i else 0

/-- The bit at the position `z` in the codeword of the block `x`. -/
def codeBit (x z : ℕ → F2) : F2 := AndTree.evalSum (K.forms z) K.formulas x

/-- The symbol at the position `z` of a row of `lam` blocks. A position may have more than `r` bits. -/
def symbol {lam a : ℕ} (row : Fin lam × Fin K.blockLength → F2) (z : Fin a → F2) : Fin lam → F2 :=
  fun k => K.codeBit (pad fun i => row (k, i)) (pad z)

end BaseCode

/-! ## What is asked of a code

Here `V x z` is the symbol of the row `x` at the position `z`. -/

section
variable {X Z Y : Type} [Fintype X] [Nonempty X] (V : X → Z → Y)

open Classical in
/-- The number of rows with the same codeword as `x`. -/
def multiplicity (x : X) : ℝ := #{x' | V x' = V x}

/-- A public string is exceptional if it shares its encoding with over `2⁶⁰` times as many strings as the average one. -/
def Exceptional {Row : Type} [Fintype Row] (t : Row → X) : Prop :=
  2 ^ 60 * (unif X).ex (multiplicity V) ^ Fintype.card Row < ∏ ρ, multiplicity V (t ρ)

/-- The entropy of a row shows in its symbols, up to `loss` bits, even if `k₀` positions are erased and no symbol is
credited with more than `χ` bits. Here `P z` is any attempt to predict the symbol at `z`. In the paper's notation the loss is
`log M(k₀, χ) + λ Υ`. -/
def ShowsEntropy [Fintype Z] [DecidableEq Z] (k₀ : ℕ) (χ loss : ℝ) : Prop :=
  ∀ erased : Finset Z, #erased ≤ k₀ → ∀ P : Z → Law Y,
    (unif X).ex (multiplicity V) *
      ∑ x, (∏ z ∈ erasedᶜ, ((2 : ℝ) ^ (-χ) + (1 - (2 : ℝ) ^ (-χ)) * (P z).mass (V x z))) / multiplicity V x ≤
        (2 : ℝ) ^ loss

end

end ConcreteGap
