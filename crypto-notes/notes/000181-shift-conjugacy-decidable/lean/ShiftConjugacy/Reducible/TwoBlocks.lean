import ShiftConjugacy.Reducible.Blocks
import ShiftConjugacy.Reducible.Triangular
/-!
# Joining two blocks

A block triangular shift equivalence is realizable if its two diagonal blocks are. This is the induction step of
Theorem 13.2. Steps on the diagonal blocks reduce it to Lemma 13.3.
-/
namespace ShiftConjugacy.Components
open Matrix
variable {ι κ ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] {l : ℕ}

section
variable {A₁ : Matrix ι₁ ι₁ ℤ} {A₂ : Matrix ι₂ ι₂ ℤ} {C : Matrix ι₁ ι₂ ℤ} {B₁ : Matrix κ₁ κ₁ ℤ} {B₂ : Matrix κ₂ κ₂ ℤ}
  {D : Matrix κ₁ κ₂ ℤ} {R₁ : Matrix ι₁ κ₁ ℤ} {R₂ : Matrix ι₂ κ₂ ℤ} {Y : Matrix ι₁ κ₂ ℤ} {S₁ : Matrix κ₁ ι₁ ℤ}
  {S₂ : Matrix κ₂ ι₂ ℤ} {Y' : Matrix κ₁ ι₂ ℤ}
  (h : NonnegEquivalence (fromBlocks A₁ C 0 A₂) (fromBlocks B₁ D 0 B₂) (fromBlocks R₁ Y 0 R₂) (fromBlocks S₁ Y' 0 S₂) l)
include h

/-- Suppose that the diagonal blocks of S are products of steps. Use them to undo the upper block before R and the lower
block after it. What is left is a map T_l, followed by a power of diag(B₁, I). -/
theorem realizable_of_inverse_blocks (s₁ : PositiveSteps B₁ A₁ S₁) (s₂ : PositiveSteps B₂ A₂ S₂) :
    RealizableBySteps (fromBlocks A₁ C 0 A₂) (fromBlocks B₁ D 0 B₂) (fromBlocks R₁ Y 0 R₂) := by
  obtain ⟨-, hC, -, hA₂⟩ := nonneg_fromBlocks.1 h.nonneg_A
  obtain ⟨hB₁, hD, -⟩ := nonneg_fromBlocks.1 h.nonneg_B
  obtain ⟨hR₁, hY, -⟩ := nonneg_fromBlocks.1 h.nonneg_R
  obtain ⟨hS₁, hY', -, hS₂⟩ := nonneg_fromBlocks.1 h.nonneg_S
  obtain ⟨AR, BS, RS, SR⟩ := h.toIsShiftEquivalence
  simp only [triangular_pow, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at AR BS RS SR
  -- The corners of AR = RB and RS = A^l give the two hypotheses of Lemma 13.3.
  have intertwines : Intertwines B₁ A₂ l (S₁ * C) (S₁ * (Y * S₂)) (B₁ ^ l * (D * S₂)) := by
    have : S₁ * (A₁ * Y + C * R₂ - Y * B₂) * S₂ = S₁ * (R₁ * D) * S₂ := by rw [AR.2.1, add_sub_cancel_right]
    rw [Intertwines, ← SR.1, ← RS.2.2.2, ← Matrix.mul_assoc B₁, BS.1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, BS.2.2.2] at this ⊢
    rw [← this]
    abel
  have le : Nonneg (corner B₁ A₂ l (S₁ * C) - S₁ * (Y * S₂)) := by
    rw [corner_mul_left BS.1, ← RS.2.1, Matrix.mul_add, add_sub_cancel_right]
    exact hS₁.mul (hR₁.mul hY')
  have middle := triangular hB₁ hA₂ intertwines (hS₁.mul hC) ((hB₁.pow l).mul (hD.mul hS₂)) (hS₁.mul (hY.mul hS₂)) le
  have power := extend_upper (.pow hB₁ l) (hD.mul hS₂) hA₂
  have before := extend_upper s₁ hC hA₂
  have after := extend_lower s₂ hD hB₁
  rw [← after.realizable.mul_iff_left after.isEquivalence h.AR, ← before.realizable.mul_iff_right before.isEquivalence]
  simpa [fromBlocks_multiply, SR.1, RS.2.2.2] using middle.trans intertwines.eq power.realizable

/-- If the diagonal blocks of R are realizable, those of S become products of steps after a long enough delay. -/
theorem realizable_of_diagonal_blocks (r₁ : RealizableBySteps A₁ B₁ R₁) (r₂ : RealizableBySteps A₂ B₂ R₂) :
    RealizableBySteps (fromBlocks A₁ C 0 A₂) (fromBlocks B₁ D 0 B₂) (fromBlocks R₁ Y 0 R₂) := by
  obtain ⟨AR, BS, RS, SR⟩ := h.toIsShiftEquivalence
  simp only [triangular_pow, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at AR BS RS SR
  obtain ⟨a, s₁⟩ := r₁.symm ⟨AR.1, BS.1, RS.1, SR.1⟩
  obtain ⟨b, s₂⟩ := r₂.symm ⟨AR.2.2.2, BS.2.2.2, RS.2.2.2, SR.2.2.2⟩
  have h' := h.delay 0 (b + a)
  rw [pow_zero, Matrix.one_mul] at h'
  simp only [triangular_pow, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h'
  refine realizable_of_inverse_blocks h' ?_ ?_
  · rw [pow_add, Matrix.mul_assoc]; exact (Steps.pow s₁.nonneg.1 b).trans s₁
  · rw [add_comm, pow_add, Matrix.mul_assoc]; exact (Steps.pow s₂.nonneg.1 a).trans s₂

end

/-- No edge leads from the second part to the first. -/
def Triangular (e : ι₁ ⊕ ι₂ ≃ ι) (e' : κ₁ ⊕ κ₂ ≃ κ) (M : Matrix ι κ ℤ) : Prop := ∀ i j, M (e (.inr i)) (e' (.inl j)) = 0

/-- The same, when `e` and `e'` divide the vertices of A and of B into the two parts. -/
theorem realizable_of_two_blocks {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ}
    (h : NonnegEquivalence A B R S l) (e : ι₁ ⊕ ι₂ ≃ ι) (e' : κ₁ ⊕ κ₂ ≃ κ) (hA : Triangular e e A)
    (hB : Triangular e' e' B) (hR : Triangular e e' R) (hS : Triangular e' e S)
    (r₁ : RealizableBySteps (A.submatrix e e).toBlocks₁₁ (B.submatrix e' e').toBlocks₁₁ (R.submatrix e e').toBlocks₁₁)
    (r₂ : RealizableBySteps (A.submatrix e e).toBlocks₂₂ (B.submatrix e' e').toBlocks₂₂ (R.submatrix e e').toBlocks₂₂) :
    RealizableBySteps A B R := by
  have form {α β γ δ : Type} (M : Matrix (α ⊕ β) (γ ⊕ δ) ℤ) (h : ∀ i j, M (.inr i) (.inl j) = 0) :
      fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ = M := by
    ext (i | i) (j | j) <;> first | rfl | exact (h i j).symm
  have := realizable_of_diagonal_blocks (l := l) (C := (A.submatrix e e).toBlocks₁₂)
    (D := (B.submatrix e' e').toBlocks₁₂) (Y := (R.submatrix e e').toBlocks₁₂) (S₁ := (S.submatrix e' e).toBlocks₁₁)
    (Y' := (S.submatrix e' e).toBlocks₁₂) (S₂ := (S.submatrix e' e).toBlocks₂₂) (r₁ := r₁) (r₂ := r₂)
  rw [form (A.submatrix e e) hA, form (B.submatrix e' e') hB, form (R.submatrix e e') hR,
    form (S.submatrix e' e) hS] at this
  exact (realizable_rename e e').1 (this (h.rename e e'))

end ShiftConjugacy.Components
