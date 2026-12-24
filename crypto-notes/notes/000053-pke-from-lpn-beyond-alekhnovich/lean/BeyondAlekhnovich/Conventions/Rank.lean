import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Rank

/-!
# Matrices of low rank

Inside the proof a matrix is a plain function of two indices, since indices are regrouped all the time, and a bound on
its rank is a real number, usually a fraction of the number of its rows.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {α β α' β' γ κ : Type} [Fintype β] [Fintype β'] {M M' : α → β → F2} {r r' ε ε' : ℝ}

/-- `M` has rank at most `r`. -/
def RankLE (M : α → β → F2) (r : ℝ) : Prop := (Matrix.of M).rank ≤ r

namespace RankLE

theorem mono (h : RankLE M r) (le : r ≤ r') : RankLE M r' := le_trans h le

theorem of_rank_le {k : ℕ} (h : (Matrix.of M).rank ≤ k) (le : k ≤ r) : RankLE M r := (Nat.cast_le.2 h).trans le

theorem of_factors [Fintype κ] (P : α → κ → F2) (Q : κ → β → F2) (hr : (Fintype.card κ : ℝ) ≤ r)
    (h : ∀ a b, M a b = ∑ k, P a k * Q k b) : RankLE M r :=
  of_rank_le (Matrix.rank_le_card_iff_exists_mul.2 ⟨.of P, .of Q, Matrix.ext h⟩) hr

/-- The left factor may also depend on a part `q b` of the column index, and the right factor on a part `p a` of the row
index, at the price of multiplying the rank by the numbers of values of these parts. -/
theorem of_factors_along [Fintype κ] [Fintype α'] (p : α → α') (q : β → β') (P : α → κ → β' → F2)
    (Q : κ → α' → β → F2) (hr : (Fintype.card κ * (Fintype.card α' * Fintype.card β') : ℝ) ≤ r)
    (h : ∀ a b, M a b = ∑ k, P a k (q b) * Q k (p a) b) : RankLE M r := by
  classical
  refine of_factors (κ := κ × α' × β') (fun a k => if p a = k.2.1 then P a k.1 k.2.2 else 0)
    (fun k b => if q b = k.2.2 then Q k.1 k.2.1 b else 0) (by simpa using hr) fun a b => ?_
  simp [h, Fintype.sum_prod_type]

/-- The factors may have any inner dimension that is large enough. -/
theorem exists_factors (h : RankLE M r) (κ : Type) [Fintype κ] (le : ⌊r⌋₊ ≤ Fintype.card κ) :
    ∃ (P : α → κ → F2) (Q : κ → β → F2), ∀ a b, M a b = ∑ k, P a k * Q k b :=
  let ⟨P, Q, eq⟩ := Matrix.rank_le_card_iff_exists_mul.1 ((Nat.le_floor h).trans le)
  ⟨P, Q, Matrix.ext_iff.2 eq⟩

theorem nonneg (h : RankLE M r) : 0 ≤ r := (Nat.cast_nonneg _).trans h

/-- The converse of `of_factors`. -/
theorem factorization (h : RankLE M r) : ∃ (κ : Type) (_ : Fintype κ) (P : α → κ → F2) (Q : κ → β → F2),
    (Fintype.card κ : ℝ) ≤ r ∧ ∀ a b, M a b = ∑ k, P a k * Q k b :=
  let ⟨P, Q, eq⟩ := h.exists_factors _ (Fintype.card_fin _).ge
  ⟨_, inferInstance, P, Q, by simpa using Nat.floor_le h.nonneg, eq⟩

theorem congr (h : RankLE M r) (e : ∀ a b, M' a b = M a b) : RankLE M' r := funext₂ e ▸ h

theorem zero (hr : 0 ≤ r) : RankLE (0 : α → β → F2) r := of_rank_le Matrix.rank_zero.le (by simpa)

theorem eq_zero (h : RankLE M 0) : M = 0 := Matrix.rank_eq_zero_iff (A := .of M).1 (Nat.cast_nonpos.1 h)

theorem add (h : RankLE M r) (h' : RankLE M' r') : RankLE (M + M') (r + r') :=
  of_rank_le (Matrix.rank_add_le (.of M) (.of M')) ((Nat.cast_add ..).trans_le (add_le_add h h'))

theorem submatrix (h : RankLE M r) (f : α' → α) (g : β' → β) : RankLE (fun a b => M (f a) (g b)) r :=
  of_rank_le ((Matrix.of M).rank_submatrix_le f g) h

theorem transpose [Fintype α] (h : RankLE M r) : RankLE (fun b a => M a b) r :=
  of_rank_le (Matrix.of M).rank_transpose.le h

end RankLE

/-- The rank of `M` is at most a fraction `ε` of its number of rows. -/
def Narrow [Fintype α] (ε : ℝ) (M : α → β → F2) : Prop := RankLE M (ε * Fintype.card α)

namespace Narrow
variable [Fintype α]

theorem mono (h : Narrow ε M) (le : ε ≤ ε') : Narrow ε' M := RankLE.mono h (by gcongr)

theorem zero (h : 0 ≤ ε) : Narrow ε (0 : α → β → F2) := RankLE.zero (by positivity)

theorem add (h : Narrow ε M) (h' : Narrow ε' M') : Narrow (ε + ε') (M + M') := (RankLE.add h h').mono (add_mul ..).ge

/-- If `M` is narrow, so is `(M ⊗ I) N`. The rows of this matrix are numbered by `γ`, which splits into `α` and `α'`. -/
theorem kron [Fintype α'] [Fintype γ] (h : Narrow ε M) (p : γ → α) (q : γ → α')
    (card : Fintype.card α * Fintype.card α' = Fintype.card γ) [Fintype κ] (col : κ → β' → β) (N : κ → α' → β' → F2) :
    Narrow ε fun c b => ∑ k, M (p c) (col k b) * N k (q c) b := by
  obtain ⟨ι, _, P, Q, hr, h⟩ := h.factorization
  refine RankLE.of_factors_along q (fun _ => ()) (fun c i _ => P (p c) i) (fun i a b => ∑ k, Q i (col k b) * N k a b) ?_
    fun c b => ?_
  · simpa [← card, mul_assoc] using mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card α'))
  · simp only [h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Renumbering the rows and selecting columns. -/
theorem reindex [Fintype α'] (h : Narrow ε M) (f : α' → α) (g : β' → β) (card : Fintype.card α = Fintype.card α') :
    Narrow ε fun a b => M (f a) (g b) :=
  (RankLE.submatrix h f g).mono (by rw [card])

end Narrow

end BeyondAlekhnovich
