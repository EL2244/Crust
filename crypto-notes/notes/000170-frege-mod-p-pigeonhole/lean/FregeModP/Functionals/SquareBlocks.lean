import FregeModP.Functionals.Survivors
import FregeModP.Matchings.Good
/-!
# A square block, filled in all ways

The block consists of the rows and columns of a matching `β`. Its perfect matchings are the permutations of `β`, and we
list them with their signs.
-/
noncomputable section
namespace FregeModP
open Finset Equiv
variable {p m n : ℕ} {σ K : Finset (Cell m n)} {corner : Cell m n}

namespace SquareBlock
variable {β : Matching m n} {π : Perm β.1}

/-- The matching that sends the row of each cell `e` of `β` to the column of `π e`. -/
def filling (β : Matching m n) (π : Perm β.1) : Matching m n :=
  ⟨univ.image fun e : β.1 => (e.1.1, (π e).1.2), by
    simp only [IsMatching, forall_mem_image]
    intro a _ b _
    have eq_iff (a b : β.1) : a = b ↔ a.1.2 = b.1.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff, β.2 a a.2 b b.2, and_self]
    rw [β.2 a a.2 b b.2, ← eq_iff, ← eq_iff, π.injective.eq_iff]⟩

theorem mem_filling {x : Cell m n} : x ∈ (filling β π).1 ↔ ∃ e : β.1, (e.1.1, (π e).1.2) = x := by
  simp only [filling, mem_image, mem_univ, true_and]

theorem coveredBy_filling : coveredBy (filling β π).1 = coveredBy β.1 := by
  ext (i | j) <;> simp only [mem_coveredBy, mem_filling, exists_exists_eq_and, mem_cellsAt_inl, mem_cellsAt_inr]
  · exact ⟨fun ⟨e, h⟩ => ⟨e, e.2, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩
  · exact ⟨fun ⟨e, h⟩ => ⟨π e, (π e).2, h⟩, fun ⟨e, he, h⟩ => ⟨π.symm ⟨e, he⟩, by simpa using h⟩⟩

theorem mem_filling_iff_fixed (e : β.1) : e.1 ∈ (filling β π).1 ↔ π e = e := by
  refine ⟨fun h => ?_, fun h => mem_filling.2 ⟨e, by rw [h]⟩⟩
  have sameColumn : (π e).1.2 = e.1.2 := ((filling β π).2 _ (mem_filling.2 ⟨e, rfl⟩) _ h).1 rfl
  exact Subtype.ext (Prod.ext ((β.2 _ (π e).2 _ e.2).2 sameColumn) sameColumn)

/-- The sum over all perfect matchings of the block, with their signs. -/
def signedSum (p : ℕ) (β : Matching m n) : Functional p m n :=
  ∑ π : Perm β.1, ((Perm.sign π : ℤ) : ZMod p) • LinearMap.proj (filling β π)

theorem signedSum_apply (f : Matching m n → ZMod p) :
    signedSum p β f = ∑ π : Perm β.1, ((Perm.sign π : ℤ) : ZMod p) * f (filling β π) := by
  simp only [signedSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

theorem signedSum_eq_zero {f : Matching m n → ZMod p} (h : ∀ π, f (filling β π) = 0) : signedSum p β f = 0 := by
  simp [signedSum_apply, h]

/-- If `σ` leaves two rows of the block free, then exchanging them pairs off the terms with opposite signs. -/
theorem two_free_rows {a b : β.1} (ne : a ≠ b) (ha : ∀ x ∈ σ, x.1 ≠ a.1.1) (hb : ∀ x ∈ σ, x.1 ≠ b.1.1) :
    signedSum p β (monomial p σ) = 0 := by
  have exchange (π : Perm β.1) (sub : σ ⊆ (filling β π).1) : σ ⊆ (filling β (π * swap a b)).1 := fun x hx => by
    obtain ⟨e, rfl⟩ := mem_filling.1 (sub hx)
    refine mem_filling.2 ⟨e, ?_⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => ha _ hx (by rw [h])) fun h => hb _ hx (by rw [h])]
  have twice := mul_swap_mul_self a b
  rw [signedSum_apply]
  refine sum_ninvolution (· * swap a b) (fun π => ?_) (fun π _ => by simp [ne]) (fun _ => mem_univ _) twice
  have same : σ ⊆ (filling β (π * swap a b)).1 ↔ σ ⊆ (filling β π).1 := ⟨fun h => twice π ▸ exchange _ h, exchange π⟩
  simp [same, Perm.sign_swap ne, ite_add_ite]

/-- A block of side b + 1 absorbs b degrees. -/
theorem absorbs (small : #σ + 1 < #β.1) : signedSum p β (monomial p σ) = 0 := by
  have used : #{e ∈ β.1 | e.1 ∈ σ.image Prod.fst} ≤ #σ :=
    (card_le_card_of_injOn Prod.fst (fun e he => (mem_filter.1 he).2) fun e he x hx same =>
      Prod.ext same ((β.2 e (mem_filter.1 he).1 x (mem_filter.1 hx).1).1 same)).trans card_image_le
  have := card_filter_add_card_filter_not (s := β.1) fun e => e.1 ∈ σ.image Prod.fst
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 (show 1 < #{e ∈ β.1 | e.1 ∉ σ.image Prod.fst} by omega)
  simp only [mem_filter, mem_image, not_exists, not_and] at ha hb
  exact two_free_rows (a := ⟨a, ha.1⟩) (b := ⟨b, hb.1⟩) (by simpa using ne) ha.2 hb.2

/-- Let the block consist of an antidiagonal `K` and a corner that precedes it. Then `K` gives each row the last column
that is still available. So if a matching in the block first differs from `K` by missing a cell, that row is free. -/
theorem row_free (hK : IsMatching K) (antidiagonal : ∀ e ∈ K, ∀ x ∈ K, ¬Precedes e x)
    (first : ∀ e ∈ K, Precedes corner e) (hσ : IsMatching σ) (inside : coveredBy σ ⊆ coveredBy (insert corner K))
    {e : Cell m n} (he : e ∈ K) (missing : e ∉ σ) (same : ∀ x, ReadBefore x e → (x ∈ σ ↔ x ∈ K)) :
    ∀ x ∈ σ, x.1 ≠ e.1 := by
  intro x hx sameRow
  have ne : x.2 ≠ e.2 := fun h => missing (Prod.ext sameRow h ▸ hx)
  have later : e.2 < x.2 :=
    ne.lt_or_gt.resolve_left fun h => ne ((hK x ((same x (.inr ⟨sameRow, h⟩)).1 hx) e he).1 sameRow)
  -- The column of `x` belongs to an earlier cell `y` of `K`, which is in `σ` as well.
  obtain ⟨y, hy, sameColumn⟩ := inside (column_mem_coveredBy hx)
  rw [mem_cellsAt_inr] at sameColumn
  rcases mem_insert.1 hy with rfl | hy
  · exact (first e he).2.not_gt (sameColumn ▸ later)
  have earlier : y.1 < e.1 := by
    have := antidiagonal e he y hy
    have := hK e he y hy
    omega
  have := (hσ y ((same y (.inl earlier)).2 hy) x hx).2 sameColumn
  omega

end SquareBlock

open SquareBlock in
/-- **A square block is a survivor for any number of degrees.** Its marks are the antidiagonal that remains when its
first row and column are skipped. -/
theorem survives_square (hK : IsMatching K) (antidiagonal : ∀ e ∈ K, ∀ x ∈ K, ¬Precedes e x)
    (first : ∀ e ∈ K, Precedes corner e) (D : ℕ) : Survives p (coveredBy (insert corner K)) K D := by
  have block : IsMatching (insert corner K) := by
    simp only [IsMatching, forall_mem_insert]
    exact ⟨⟨by simp, fun e he => iff_of_false (first e he).1.ne (first e he).2.ne⟩,
      fun e he => ⟨iff_of_false (first e he).1.ne' (first e he).2.ne', hK e he⟩⟩
  let β : Matching m n := ⟨insert corner K, block⟩
  let c : β.1 := ⟨corner, mem_insert_self corner K⟩
  refine ⟨signedSum p β, fun f g agree => ?_, ?_, fun σ small => absorbs ?_, ?_, fun σ _ v hv => ?_⟩
  · simp only [signedSum_apply, agree _ (coveredBy_filling (β := β)).subset]
  -- Only the identity contains the antidiagonal.
  · have identity (π : Perm β.1) (sub : K ⊆ (filling β π).1) : π = 1 := by
      have fixed (e : β.1) (ne : e ≠ c) : π e = e :=
        (mem_filling_iff_fixed e).1 (sub (mem_of_mem_insert_of_ne e.2 fun eq => ne (Subtype.ext eq)))
      refine Equiv.ext fun e => ?_
      obtain rfl | ne := eq_or_ne e c
      exacts [not_not.1 fun moved => moved (π.injective (fixed _ moved)), fixed e ne]
    have contains : K ⊆ (filling β 1).1 := fun e he => (mem_filling_iff_fixed (β := β) ⟨e, mem_insert_of_mem he⟩).2 rfl
    rw [signedSum_apply, Fintype.sum_eq_single 1 fun π ne => by simp [mt (identity π) ne]]
    simp [contains]
  · rw [card_insert_of_notMem fun h => lt_irrefl _ (first _ h).1]
    omega
  -- A lighter matching in the block leaves the row of the corner free, and also that of its first missing cell.
  · rintro σ ⟨e, he, missing, same⟩
    by_cases occurs : ∃ π, σ ⊆ (filling β π).1
    · obtain ⟨π, sub⟩ := occurs
      refine two_free_rows (a := c) (b := ⟨e, mem_insert_of_mem he⟩) (fun h => (first e he).1.ne (congrArg (·.1.1) h))
        (fun x hx sameRow => (first x ((same x (.inl (sameRow ▸ (first e he).1))).1 hx)).1.ne' sameRow) ?_
      exact row_free hK antidiagonal first ((filling β π).2.subset sub)
        ((coveredBy_mono sub).trans coveredBy_filling.subset) he missing same
    · exact signedSum_eq_zero fun π => by simp [not_exists.1 occurs π]
  -- Perfect matchings break no equation.
  · classical
    exact signedSum_eq_zero fun π => by simp [unmatched_eq_indicator, coveredBy_filling, β, hv]

end FregeModP
