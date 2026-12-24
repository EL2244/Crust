import BackdooredHashes.Definitions
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-!
# One table, seen through the erasure channel

The paper keeps a set `X` of candidate tables and draws from it uniformly. Here `X` is the law of that draw, and the
restriction `X[j → u]` is a conditional law. The erasure symbol `⊥` is `none`.
-/

noncomputable section
namespace BackdooredHashes

/-- The law of a random table of bits. -/
abbrev Source (I : Type) := Law (I → Bit)

variable {I : Type} {η : ℝ}

/-- The binary erasure channel, which erases with probability `η`. -/
def erasure (η : ℝ) (u : Bit) : Law (Option Bit) := (coin η).map fun erased => if erased then none else some u

/-- The law of the symbol `x̂ⱼ`, which is bit `j` of the table after the erasure channel. -/
def symbol (η : ℝ) (X : Source I) (j : I) : Law (Option Bit) := X.bind fun x => erasure η (x j)

/-- The restriction `X[j → u]`. An erased symbol restricts nothing. -/
def restrict (X : Source I) (j : I) : Option Bit → Source I
  | none => X
  | some u => X.cond (· j = u)

/-- The probability that bit `j` is `u`. -/
def chance (X : Source I) (j : I) (u : Bit) : ℝ := X.pr (· j = u)

/-- The bias of bit `j`. -/
def bias (X : Source I) (j : I) : ℝ := X.ex fun x => bitSign (x j)

theorem bit_cases (u : Bit) : u = 0 ∨ u = 1 := by revert u; decide

theorem sum_bit (φ : Bit → ℝ) : ∑ u, φ u = φ 0 + φ 1 := Fin.sum_univ_two φ

variable (X : Source I) (j : I)

@[simp] theorem restrict_none : restrict X j none = X := rfl

theorem chance_nonneg (u : Bit) : 0 ≤ chance X j u := X.pr_nonneg _

/-- The mean of a function of one bit. -/
theorem ex_bit (φ : Bit → ℝ) : (X.ex fun x => φ (x j)) = ∑ u, chance X j u * φ u :=
  (X.map (· j)).ex_eq_sum φ

theorem chance_eq (u : Bit) : chance X j u = (1 + bitSign u * bias X j) / 2 := by
  have total := ex_bit X j fun _ => 1
  rw [Law.ex_const, sum_bit] at total
  rw [bias, ex_bit, sum_bit]
  rcases bit_cases u with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;> linarith

theorem abs_bias_le_one : |bias X j| ≤ 1 := X.abs_ex_le_const fun _ => (abs_bitSign _).le

theorem chance_le (u : Bit) : chance X j u ≤ (1 + |bias X j|) / 2 := by
  rw [chance_eq]
  rcases bit_cases u with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;>
    linarith [le_abs_self (bias X j), neg_abs_le (bias X j)]

theorem le_chance (u : Bit) : (1 - |bias X j|) / 2 ≤ chance X j u := by
  rw [chance_eq]
  rcases bit_cases u with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;>
    linarith [le_abs_self (bias X j), neg_abs_le (bias X j)]

theorem ex_erasure (h0 : 0 ≤ η) (h1 : η ≤ 1) (u : Bit) (φ : Option Bit → ℝ) :
    (erasure η u).ex φ = η * φ none + (1 - η) * φ (some u) := by
  rw [erasure, Law.ex_map, ex_coin h0 h1]; rfl

theorem ex_symbol (h0 : 0 ≤ η) (h1 : η ≤ 1) (φ : Option Bit → ℝ) :
    (symbol η X j).ex φ = η * φ none + (1 - η) * X.ex fun x => φ (some (x j)) := by
  simp only [symbol, Law.ex_bind, ex_erasure h0 h1, Law.ex_add, Law.ex_const_mul, Law.ex_const]

/-- Drawing a bit and then a table that has this bit is the same as drawing a table. -/
theorem ex_restrict_some (φ : Bit → (I → Bit) → ℝ) :
    (X.ex fun x => (restrict X j (some (x j))).ex (φ (x j))) = X.ex fun x => φ (x j) x :=
  X.ex_ex_cond (· j) φ

end BackdooredHashes
