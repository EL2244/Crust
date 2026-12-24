import Shared.Quantum.Programs.Classical

/-! # A program as a measurement

A program with a classical answer can be run, its answer used, and the program run backwards. The effect is that of a projective
measurement of its input and some ancillas. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable {α K O T T' X : Type} [Register α] [Register K] [Register O] [Register T] [Register T'] [Register X]

/-- Orthogonal projectors that sum to the identity. -/
structure IsResolution (N : O → Op K) : Prop where
  isProjection : ∀ o, IsStarProjection (N o)
  orthogonal : ∀ o o', o ≠ o' → N o * N o' = 0
  total : ∑ o, N o = 1

theorem isResolution_iff {N : O → Op K} : IsResolution N ↔ CompleteOrthogonalIdempotents N ∧ ∀ o, IsSelfAdjoint (N o) :=
  ⟨fun h => ⟨⟨⟨fun o => (h.isProjection o).1, h.orthogonal⟩, h.total⟩, fun o => (h.isProjection o).2⟩,
    fun ⟨h, adjoint⟩ => ⟨fun o => ⟨h.idem o, adjoint o⟩, h.ortho, h.complete⟩⟩

namespace IsResolution
variable {N : O → Op K} (h : IsResolution N)
include h

theorem braket_eq_zero {o o' : O} (ne : o ≠ o') (χ : Ket K) : braket (N o *ᵥ χ) (N o' *ᵥ χ) = 0 := by
  rw [braket_mulVec_left, (h.isProjection o).isHermitian.eq, mulVec_mulVec, h.orthogonal o o' ne, zero_mulVec, braket_zero_right]

theorem normSq_sum (s : Finset O) (χ : Ket K) : normSq ((∑ o ∈ s, N o) *ᵥ χ) = ∑ o ∈ s, normSq (N o *ᵥ χ) := by
  rw [sum_mulVec]
  exact normSq_sum_of_orthogonal _ _ fun _ _ _ _ ne => h.braket_eq_zero ne χ

theorem isProjection_sum (s : Finset O) : IsStarProjection (∑ o ∈ s, N o) :=
  ⟨(isResolution_iff.1 h).1.isIdempotentElem_sum, isSelfAdjoint_sum s fun o _ => (h.isProjection o).isSelfAdjoint⟩

/-- An error that is small for each outcome is small in superposition. -/
theorem norm_sum_tensor_le (χ : Ket K) {v : O → Ket T} {η : ℝ} (hv : ∀ o, ‖v o‖₂ ≤ η) :
    ‖∑ o, tensor (N o *ᵥ χ) (v o)‖₂ ≤ η * ‖χ‖₂ := by
  rw [← Real.sqrt_sq ((norm₂_nonneg _).trans (hv (Classical.arbitrary O)))]
  refine norm₂_le_sqrt_mul ?_
  have total := h.normSq_sum .univ χ
  rw [h.total, one_mulVec] at total
  rw [normSq_sum_of_orthogonal _ _ fun _ _ _ _ ne => by rw [braket_tensor, h.braket_eq_zero ne, zero_mul], total, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [normSq_tensor, mul_comm, ← norm₂_sq (v o)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm₂_nonneg _) (hv o) 2) (normSq_nonneg _)

end IsResolution

variable [Model] {c c' : ℝ}

namespace Measurement
variable (M : Measurement c X K O)

/-- The measurement together with that of the register which it reads. -/
def joint (H : Oracle) (y : X × O) : Op (X × K) := (value y.1).op ⊗ₖ M.part H y.1 y.2

theorem isResolution_joint (H : Oracle) : IsResolution (M.joint H) where
  isProjection y := (value y.1 ⊠ ⟨_, M.isProjection H y.1 y.2⟩).isProjection
  orthogonal := by
    rintro ⟨x, o⟩ ⟨x', o'⟩ ne
    rw [joint, joint, ← mul_kronecker_mul]
    by_cases e : x = x'
    · subst e; rw [M.orthogonal H x o o' (by simpa using ne), kronecker_zero]
    · have : (value x).op * (value x').op = 0 := by
        rw [value, value, among, among, proj_mul_proj]
        have never (a : X) : ¬(a = x ∧ a = x') := fun h => e (h.1.symm.trans h.2)
        simp [proj, never]
      rw [this, zero_kronecker]
  total := by
    rw [← controlled_one, ← funext (M.total H)]
    ext y z
    by_cases e : y.1 = z.1 <;> simp [joint, value, among_apply, Matrix.sum_apply, Fintype.sum_prod_type, controlled_apply, e]

theorem runs_joint {S : Oracle → X × O → Matrix T' T ℂ} (h : Reads c' S) :
    Runs (2 * c + c') fun H => ∑ y, M.joint H y ⊗ₖ S H y :=
  (Runs.rewire (M.use h) .assoc .assoc).congr fun H => by
    ext y z
    by_cases e : y.1.1 = z.1.1 <;> simp [joint, value, among_apply, Matrix.sum_apply, Fintype.sum_prod_type, controlled_apply, e]

/-- Changes the sign of the part that a test accepts. -/
theorem reads_reflection (M : Measurement c X K Bool) : Reads (2 * c + 2 ^ 8) fun H x => 1 - (2 : ℂ) • M.part H x true := by
  refine (((M.use (reads_sign.comap (IsProj.id.snd.hasCirc (s := 0)))).rewire .withUnit .withUnit).mono (by norm_num [len_bool])).congr fun H x => ?_
  rw [← M.total H x]
  ext a b
  simp
  ring

end Measurement

/-- A program as a measurement. Where the program is reliable, the measurement hardly disturbs the state. -/
theorem Program.measurement (p : Program (X × α) O) :
    ∃ (A : Type) (_ : Register A) (a₀ : A) (M : Measurement (p.cost + 2 ^ 8 * len X) X (α × A) O), Creates 0 (ket a₀) ∧
      ∀ {H x o φ ε}, IsState φ → p.Sends H ε (value x ⊠ state φ) (value o) →
        normSq (tensor φ (ket a₀) - M.part H x o *ᵥ tensor φ (ket a₀)) ≤ ε ^ 2 := by
  obtain ⟨A, _, a₀, M, zero, hM⟩ := p.runs.measurement
  refine ⟨A, _, a₀, M, zero, fun {H x o φ ε} unit h => ?_⟩
  rw [← state_ket x, ← state_tensor] at h
  have input := (isState_ket x).tensor unit
  have failure := h.outcomeProb_le input
  rw [((p.runs.isIsometry H).isState_mulVec input).outcomeProb_not, ← hM] at failure
  linarith [normSq_projection_add (M.isProjection H x o) (tensor φ (ket a₀)), (unit.tensor (isState_ket a₀)).normSq_eq]

end Shared.Quantum
