import QuantumEntropy.Systems.Operators

/-!
# Schmidt coefficients (Section 4.2)

The largest Schmidt coefficient across a cut, and the sum of them all. Their squares play the parts of the largest probability
and of the number of values. We state bounds on them in bits, so the paper's factors K and r become summands.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : Config d → A} {g : Config d → B}
  {J X : Finset α} {F : Op (Config d)} {φ : Ket (Config d)} {k l δ : ℝ}

/-- The paper's ‖φ‖_{∞,J}. -/
def maxSchmidt (φ : Ket (Config d)) (J : Finset α) : ℝ := ((isCut_restrict d J).matrix φ).opNorm

/-- The paper's ‖φ‖_{1,J}. -/
def sumSchmidt (φ : Ket (Config d)) (J : Finset α) : ℝ := ((isCut_restrict d J).matrix φ).traceNorm

theorem maxSchmidt_nonneg : 0 ≤ maxSchmidt φ J := opNorm_nonneg _

theorem sumSchmidt_nonneg : 0 ≤ sumSchmidt φ J := traceNorm_nonneg _

theorem IsCut.maxSchmidt_eq (h : IsCut J f g) (M : Matrix A B ℂ) : maxSchmidt (ofMatrix f g M) J = M.opNorm := by
  obtain ⟨e, e', eq⟩ := h.exists_submatrix (isCut_restrict d J) M
  rw [maxSchmidt, eq, opNorm_submatrix_equiv]

theorem IsCut.sumSchmidt_eq (h : IsCut J f g) (M : Matrix A B ℂ) : sumSchmidt (ofMatrix f g M) J = M.traceNorm := by
  obtain ⟨e, e', eq⟩ := h.exists_submatrix (isCut_restrict d J) M
  rw [sumSchmidt, eq, traceNorm_submatrix_equiv]

attribute [irreducible] maxSchmidt sumSchmidt

theorem maxSchmidt_compl (φ : Ket (Config d)) (J : Finset α) : maxSchmidt φ Jᶜ = maxSchmidt φ J := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  rw [h.maxSchmidt_eq, ← opNorm_transpose]
  exact h.symm.maxSchmidt_eq Mᵀ

theorem sumSchmidt_compl (φ : Ket (Config d)) (J : Finset α) : sumSchmidt φ Jᶜ = sumSchmidt φ J := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  rw [h.sumSchmidt_eq, ← traceNorm_transpose]
  exact h.symm.sumSchmidt_eq Mᵀ

theorem maxSchmidt_le_norm (φ : Ket (Config d)) (J : Finset α) : maxSchmidt φ J ≤ ‖φ‖₂ := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  rw [h.maxSchmidt_eq, h.norm_ofMatrix]
  exact opNorm_le_frobeniusNorm M

/-- A contraction on one side of the cut increases neither norm. -/
theorem ActsOn.schmidt_le (hF : ActsOn F X) (small : F.opNorm ≤ 1) (side : X ⊆ J ∨ Disjoint X J) (φ : Ket (Config d)) :
    maxSchmidt (F *ᵥ φ) J ≤ maxSchmidt φ J ∧ sumSchmidt (F *ᵥ φ) J ≤ sumSchmidt φ J := by
  have inside {J : Finset α} (hF : ActsOn F J) :
      maxSchmidt (F *ᵥ φ) J ≤ maxSchmidt φ J ∧ sumSchmidt (F *ᵥ φ) J ≤ sumSchmidt φ J := by
    have h := isCut_restrict d J
    obtain ⟨M, rfl⟩ := h.exists_matrix φ
    obtain ⟨N, rfl⟩ := hF
    rw [h.opNorm_lift] at small
    simp only [h.lift_mulVec, h.maxSchmidt_eq, h.sumSchmidt_eq]
    exact ⟨opNorm_mul_le_right small M,
      (traceNorm_mul_le_opNorm_mul N M).trans (mul_le_of_le_one_left (traceNorm_nonneg M) small)⟩
  rcases side with sub | apart
  · exact inside (hF.mono sub)
  · simpa only [maxSchmidt_compl, sumSchmidt_compl] using inside (hF.compl apart)

/-! ## The two norms are dual -/

theorem IsCut.braket_ofMatrix (h : IsCut J f g) (N M : Matrix A B ℂ) :
    braket (ofMatrix f g N) (ofMatrix f g M) = (Nᴴ * M).trace :=
  (h.sum_eq fun a b => star (N a b) * M a b).trans sum_comm

theorem re_braket_le_schmidt (χ φ : Ket (Config d)) (J : Finset α) : (braket χ φ).re ≤ maxSchmidt φ J * sumSchmidt χ J := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  obtain ⟨N, rfl⟩ := h.exists_matrix χ
  rw [re_braket_comm, h.braket_ofMatrix, h.maxSchmidt_eq, h.sumSchmidt_eq, ← opNorm_conjTranspose]
  exact (Complex.re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm _ _)

theorem maxSchmidt_le_of_forall {c : ℝ} (hc : 0 ≤ c) (bound : ∀ χ, (braket χ φ).re ≤ c * sumSchmidt χ J) :
    maxSchmidt φ J ≤ c := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  rw [h.maxSchmidt_eq]
  refine opNorm_le_of_forall_re_le hc fun u v => ?_
  have := bound (ofMatrix J.restrict Jᶜ.restrict (vecMulVec u (star v)))
  rw [h.sumSchmidt_eq, traceNorm_vecMulVec, l2Norm_star, ← mul_assoc, h.braket_ofMatrix] at this
  rwa [show vecMulVec u (star v) = ketbra u v from rfl, conjTranspose_ketbra, trace_mul_comm, mul_ketbra,
    trace_ketbra] at this

/-! ## Flatness -/

/-- No squared Schmidt coefficient of `φ` across `J` exceeds 2⁻ᵏ. The vector need not be normalized. -/
def MinEntropyGE (φ : Ket (Config d)) (J : Finset α) (k : ℝ) : Prop := maxSchmidt φ J ^ 2 ≤ 2 ^ (-k)

/-- The squared sum of the Schmidt coefficients of `φ` across `J` is at most 2ᵏ. The vector need not be normalized. -/
def MaxEntropyLE (φ : Ket (Config d)) (J : Finset α) (k : ℝ) : Prop := sumSchmidt φ J ^ 2 ≤ 2 ^ k

/-- `φ` is flat on `J`, of size 2ᵏ, to within `δ` bits. -/
structure Flat (φ : Ket (Config d)) (J : Finset α) (k δ : ℝ) : Prop where
  min : MinEntropyGE φ J (k - δ)
  max : MaxEntropyLE φ J (k + δ)

theorem MinEntropyGE.mono (h : MinEntropyGE φ J k) (le : l ≤ k) : MinEntropyGE φ J l :=
  le_trans h (two_rpow_le (neg_le_neg le))

theorem MaxEntropyLE.mono (h : MaxEntropyLE φ J k) (le : k ≤ l) : MaxEntropyLE φ J l := le_trans h (two_rpow_le le)

theorem MinEntropyGE.of_le {ψ : Ket (Config d)} (h : MinEntropyGE φ J k) (le : maxSchmidt ψ X ≤ maxSchmidt φ J) :
    MinEntropyGE ψ X k := le_trans (pow_le_pow_left₀ maxSchmidt_nonneg le 2) h

theorem MaxEntropyLE.of_le {ψ : Ket (Config d)} (h : MaxEntropyLE φ J k) (le : sumSchmidt ψ X ≤ sumSchmidt φ J) :
    MaxEntropyLE ψ X k := le_trans (pow_le_pow_left₀ sumSchmidt_nonneg le 2) h

theorem MinEntropyGE.compl (h : MinEntropyGE φ J k) : MinEntropyGE φ Jᶜ k := h.of_le (maxSchmidt_compl φ J).le

theorem MaxEntropyLE.compl (h : MaxEntropyLE φ J k) : MaxEntropyLE φ Jᶜ k := h.of_le (sumSchmidt_compl φ J).le

theorem MinEntropyGE.mulVec (h : MinEntropyGE φ J k) (hF : ActsOn F X) (small : F.opNorm ≤ 1) (side : X ⊆ J ∨ Disjoint X J) :
    MinEntropyGE (F *ᵥ φ) J k := h.of_le (hF.schmidt_le small side φ).1

theorem Flat.mulVec (h : Flat φ J k δ) (hF : ActsOn F X) (small : F.opNorm ≤ 1) (side : X ⊆ J ∨ Disjoint X J) :
    Flat (F *ᵥ φ) J k δ := ⟨h.min.mulVec hF small side, h.max.of_le (hF.schmidt_le small side φ).2⟩

theorem IsCut.minEntropyGE_iff (h : IsCut J f g) (M : Matrix A B ℂ) :
    MinEntropyGE (ofMatrix f g M) J k ↔ M.opNorm ^ 2 ≤ 2 ^ (-k) := by
  rw [MinEntropyGE, h.maxSchmidt_eq]

theorem minEntropyGE_iff_reduced_le : MinEntropyGE φ J k ↔ reduced φ J ≤ (2 ^ (-k) : ℝ) • 1 := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  rw [h.minEntropyGE_iff, h.reduced_eq, h.lift_gram_le_iff (two_rpow_pos _).le]

end QuantumEntropy
