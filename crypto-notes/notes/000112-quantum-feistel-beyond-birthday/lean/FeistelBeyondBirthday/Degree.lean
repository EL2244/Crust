import FeistelBeyondBirthday.Degree.Tuples
import FeistelBeyondBirthday.Degree.Exact

/-! # From quantum queries to classical biases (Sections 2 and 8)

If the sum of a cipher's biases is small, then the cipher fools all polynomials of low degree. So it resists quantum queries, and two
such ciphers in a row are close to exact independence. Nothing here is special to Feistel networks. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The sum (2.1) of the biases of `μ` on up to `D` plaintexts is at most `S`. -/
def BiasSumAtMost (μ : Law (Perm V)) (D : ℕ) (S : ℝ) : Prop :=
  ∃ β : ℕ → ℝ, (∀ t ∈ Icc 1 D, 0 ≤ β t ∧ BiasAtMost μ t (β t)) ∧
    ∑ t ∈ Icc 1 D, (Fintype.card V).choose t * (Fintype.card V : ℝ) ^ t * β t ≤ S

theorem BiasSumAtMost.fools {μ : Law (Perm V)} {D : ℕ} {S : ℝ} (h : BiasSumAtMost μ D S) : Fools μ D S := by
  obtain ⟨β, bias, sum⟩ := h
  refine .mono ?_ sum
  clear sum
  induction D with
  | zero => simpa using fools_zero μ
  | succ D ih =>
    obtain ⟨nonneg, last⟩ := bias (D + 1) (by simp)
    rw [sum_Icc_succ_top (by omega)]
    exact (ih fun t ht => bias t (Icc_subset_Icc_right D.le_succ ht)).succ last nonneg

/-- **The squared advantage is at most the sum of the biases** (2.1). -/
theorem BiasSumAtMost.resists [AddCommGroup V] {μ : Law (Perm V)} {D : ℕ} {a : ℝ} (h : BiasSumAtMost μ D (a ^ 2))
    (ha : 0 ≤ a) : Resists μ (D / 2) a := h.fools.resists ha

/-- **Twice the rounds give exact independence** (Lemma 8.3). -/
theorem BiasSumAtMost.exists_wiseIndependent {μ μ' : Law (Perm V)} {D : ℕ} {S : ℝ} (h : BiasSumAtMost μ D S)
    (h' : BiasSumAtMost μ' D S) : ∃ ν, WiseIndependent D ν ∧ ∀ π, (andThen μ μ').mass π ≤ (1 + S) * ν.mass π := by
  obtain ⟨L, looks, small⟩ := h.fools.exists_looksLike_andThen h'.fools
  exact looks.exists_wiseIndependent small

end FeistelBeyondBirthday
