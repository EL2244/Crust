import QuantumEntropy.Moves
import QuantumEntropy.Systems.Doubling

/-!
# Gluing a vector to its mirror image (Sections 3.2, 6.1 and 6.2)

Put ψ next to its complex conjugate, and condition on finding the systems Γ maximally entangled with their duplicates. On the
other systems U and their duplicates, the result is the marginal ψ_U read as a vector. The glued systems are used up. The paper
discards them, and we leave them in their maximally entangled state, which changes the entropy of no set that we use.

This file has the estimates that hold for every ψ. They are applied in `Construction`.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {u : Config d → A} {g : Config d → B}
  {Γ J : Finset α} {ψ : Ket (Config d)} {k l m : ℝ}

/-- The maximally entangled state of a register and its duplicate. -/
def bell (B : Type) [Fintype B] [DecidableEq B] : Ket (B × B) := fun p => if p.1 = p.2 then uniformKet B p.1 else 0

theorem isState_bell [Nonempty B] : IsState (bell B) := by
  refine Eq.trans ?_ (isState_uniformKet (ι := B))
  simp [Shared.Quantum.normSq, bell, Fintype.sum_prod_type, apply_ite]

/-- `ψ` glued to its mirror image along `Γ`. The scalar normalizes the state of the glued systems. -/
def glue (ψ : Ket (Config d)) (Γ : Finset α) : Ket (Config (Double d)) :=
  vec ((√(Fintype.card (ConfigOn d Γ)))⁻¹ • reduced ψ Γᶜ)

/-- The coordinates of the glued vector are ∑ₖ ψ(j, k) conj ψ(j′, k), times the state of the glued systems. -/
theorem IsCut.glue_apply (h : IsCut Γ g u) (Ψ : Matrix A B ℂ) (z : Config (Double d)) :
    glue (ofMatrix u g Ψ) Γ z =
      (Ψ * Ψᴴ) (u (half false z)) (u (half true z)) * bell _ (Γ.restrict (half false z), Γ.restrict (half true z)) := by
  simp only [glue, vec, h.symm.reduced_eq, Matrix.smul_apply, lift_apply, bell, uniformKet, Complex.real_smul,
    h.left.eq_iff, (reads_restrict Γ).eq_iff]
  split_ifs <;> ring

theorem schmidt_glue_mirror (ψ : Ket (Config d)) (Γ J : Finset α) :
    maxSchmidt (glue ψ Γ) (sides ∅ J) = maxSchmidt (glue ψ Γ) (sides J ∅) ∧
      sumSchmidt (glue ψ Γ) (sides ∅ J) = sumSchmidt (glue ψ Γ) (sides J ∅) :=
  schmidt_vec_mirror ((posSemidef_reduced ψ Γᶜ).smul (inv_nonneg.2 (Real.sqrt_nonneg _))).1

/-! ## Cuts that leave the glued systems in one piece -/

/-- Equation (6.4): gluing is a linear map from `Γ` to the mirror half, whose norm is the largest Schmidt coefficient on `Γ`. -/
theorem schmidt_glue_le (apart : Disjoint J Γ) (ψ : Ket (Config d)) :
    maxSchmidt (glue ψ Γ) (sides J ∅) ≤ maxSchmidt ψ J * maxSchmidt ψ Γ ∧
      sumSchmidt (glue ψ Γ) (sides J ∅) ≤ sumSchmidt ψ J * maxSchmidt ψ Γ := by
  obtain ⟨A, _, _, j, hj⟩ := exists_reads d J
  obtain ⟨B, _, _, g, hg⟩ := exists_reads d Γ
  obtain ⟨R, _, _, r, hr⟩ := exists_reads d (J ∪ Γ)ᶜ
  have cutΓ := isCut Γ hg (hj.pair hr)
  have cutJ := isCut J hj (hr.pair hg)
  have cut := isCut (sides J ∅) hj.first ((hr.first.pair cutΓ.right.second).pair (reads_restrict Γ).both)
  obtain ⟨Ψ, rfl⟩ := cutΓ.symm.exists_matrix ψ
  let M : Matrix A (R × B) ℂ := of fun a p => Ψ (a, p.1) p.2
  have eq : glue (ofMatrix (fun x => (j x, r x)) g Ψ) Γ = cut.vector (pad (M * (1 : Op R) ⊗ₖ Ψᴴ) (bell _)) := by
    ext z
    rw [cutΓ.glue_apply, IsCut.vector, ofMatrix, pad, of_apply, mul_one_kronecker_apply]
    rfl
  have norm := (opNorm_one_kronecker_le (l := R) Ψᴴ).trans_eq (opNorm_conjTranspose Ψ)
  rw [eq, cut.maxSchmidt_eq, cut.sumSchmidt_eq, opNorm_pad _ isState_bell, traceNorm_pad _ isState_bell,
    ← maxSchmidt_compl _ Γ, cutΓ.symm.maxSchmidt_eq, show ofMatrix _ g Ψ = cutJ.vector M from rfl, cutJ.maxSchmidt_eq,
    cutJ.sumSchmidt_eq]
  exact ⟨opNorm_mul_le_of_le le_rfl norm,
    (traceNorm_mul_le_mul_opNorm _ _).trans (mul_le_mul_of_nonneg_left norm (traceNorm_nonneg M))⟩

theorem MinEntropyGE.glue (flat : MinEntropyGE ψ J k) (spread : MinEntropyGE ψ Γ l) (apart : Disjoint J Γ) :
    MinEntropyGE (glue ψ Γ) (sides J ∅) (k + l) :=
  sq_le_two_rpow_of_le_mul maxSchmidt_nonneg (schmidt_glue_le apart ψ).1 flat spread (by linarith)

theorem MaxEntropyLE.glue (flat : MaxEntropyLE ψ J k) (spread : MinEntropyGE ψ Γ l) (apart : Disjoint J Γ) :
    MaxEntropyLE (glue ψ Γ) (sides J ∅) (k - l) :=
  sq_le_two_rpow_of_le_mul sumSchmidt_nonneg (schmidt_glue_le apart ψ).2 flat spread (by linarith)

/-! ## The cut between the two halves -/

/-- Across this cut the glued vector is the matrix ψ_U. -/
private theorem glue_halves (h : IsCut Γ g u) (Ψ : Matrix A B ℂ) :
    ‖glue (ofMatrix u g Ψ) Γ‖₂ = (Ψ * Ψᴴ).frobeniusNorm ∧
      sumSchmidt (glue (ofMatrix u g Ψ) Γ) (sides Γᶜ ∅) = (Ψ * Ψᴴ).traceNorm := by
  have cut := isCut (sides Γᶜ ∅) h.right.first (h.right.second.pair (reads_restrict Γ).both)
  rw [show glue (ofMatrix u g Ψ) Γ = cut.vector (pad (Ψ * Ψᴴ) (bell _)) from funext (h.glue_apply Ψ), cut.norm_ofMatrix,
    cut.sumSchmidt_eq]
  exact ⟨frobeniusNorm_pad _ isState_bell, traceNorm_pad _ isState_bell⟩

theorem maxEntropyLE_glue_half (short : ‖ψ‖₂ ≤ 1) : MaxEntropyLE (glue ψ Γ) (sides Γᶜ ∅) 0 := by
  have h := isCut_restrict d Γ
  obtain ⟨Ψ, rfl⟩ := h.symm.exists_matrix ψ
  rw [h.symm.norm_ofMatrix] at short
  rw [MaxEntropyLE, (glue_halves h Ψ).2, Real.rpow_zero]
  exact pow_le_one₀ (traceNorm_nonneg _) ((traceNorm_mul_le_frobeniusNorm Ψ Ψᴴ).trans
    (mul_le_one₀ short (frobeniusNorm_nonneg _) ((frobeniusNorm_conjTranspose Ψ).trans_le short)))

/-- The glued vector is not too short (Lemma 6.2). Classically: if a variable is often among 2ᵏ values, two independent draws
agree with probability about 2⁻ᵏ or more. -/
theorem Allows.le_norm_glue {P : Op (Config d)} (allows : Allows P Γ k) (hP : ActsOn P Γ) (projection : IsStarProjection P)
    (ψ : Ket (Config d)) : (‖P *ᵥ ψ‖₂ ^ 2) ^ 2 ≤ 2 ^ k * ‖glue ψ Γ‖₂ ^ 2 := by
  obtain ⟨A, _, _, u, hu⟩ := exists_reads d Γᶜ
  obtain ⟨B, _, _, g, hg⟩ := exists_reads d Γ
  have h := IsCut.mk hg hu
  obtain ⟨M, rfl⟩ := h.exists_matrix ψ
  obtain ⟨U, rfl⟩ := h.actsOn_iff.1 hP
  have weight : ‖lift g u U *ᵥ ofMatrix g u M‖₂ ^ 2 ≤ U.frobeniusNorm * (M * Mᴴ).frobeniusNorm := by
    rw [norm₂_sq, normSq_projection_mulVec projection, h.lift_mulVec, h.braket_ofMatrix, trace_mul_comm, Matrix.mul_assoc]
    exact (Complex.re_le_norm _).trans (norm_trace_mul_le_frobeniusNorm _ _)
  have length : ‖glue (ofMatrix g u M) Γ‖₂ ^ 2 = (M * Mᴴ).frobeniusNorm ^ 2 := by
    rw [show ofMatrix g u M = ofMatrix u g Mᵀ from rfl, (glue_halves h Mᵀ).1, show Mᵀᴴ = Mᴴᵀ from rfl, ← transpose_mul,
      frobeniusNorm_transpose]
    simp only [frobeniusNorm_sq_eq_re_trace, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [length]
  exact ((pow_le_pow_left₀ (sq_nonneg _) weight 2).trans_eq (mul_pow _ _ 2)).trans
    (mul_le_mul_of_nonneg_right (allows.frobeniusNorm_le h) (sq_nonneg _))

/-! ## Cuts that pass through both halves -/

private theorem gram_contract {C R I : Type} [Fintype C] [Fintype I] (U : Matrix (A × B) I ℂ) (w : Matrix (R × I) C ℂ)
    (a a' : A) (r r' : R) :
    ∑ q : B × C, (∑ i, U (a, q.1) i * w (r, i) q.2) * star (∑ i, U (a', q.1) i * w (r', i) q.2) =
      ∑ i : I × I, (∑ b, U (a, b) i.1 * star (U (a', b) i.2)) * ∑ c, w (r, i.1) c * star (w (r', i.2) c) := by
  simp only [star_sum, star_mul', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => mul_mul_mul_comm _ _ _ _

/-- **Why the two halves agree** (Lemma 6.1(iii), Figure 3). Let `F` tie `X` to glued systems `Y`, and let `Z` be the other glued
systems. Across the cut around `X` and its duplicate, the glued vector is a product of two matrices: `F` glued to its mirror image
along `Y`, and `φ` glued to its mirror image along `Z`. -/
theorem maxEntropyLE_glue_tie {X Y Z : Finset α} {F : Op (Config d)} {φ : Ket (Config d)} (apart : Disjoint X Y)
    (outside : Disjoint (X ∪ Y) Z) (hF : ActsOn F (X ∪ Y)) (few : Allows F X k) (pairs : Allows F (X ∪ Y) l)
    (spread : MinEntropyGE φ Z m) (short : ‖φ‖₂ ≤ 1) : MaxEntropyLE (glue (F *ᵥ φ) (Y ∪ Z)) (sides X X) (k + l - m) := by
  obtain ⟨A, _, _, x, hx⟩ := exists_reads d X
  obtain ⟨B, _, _, y, hy⟩ := exists_reads d Y
  obtain ⟨C, _, _, z, hz⟩ := exists_reads d Z
  obtain ⟨R, _, _, r, hr⟩ := exists_reads d (X ∪ Y ∪ Z)ᶜ
  have cutF := isCut (X ∪ Y) (hx.pair hy) (hr.pair hz)
  have cutZ := isCut Z hz (hr.pair cutF.left)
  have cutΓ := isCut (Y ∪ Z) (hy.pair hz) (hx.pair hr)
  have cut := isCut (sides X X) hx.both (hr.both.pair (reads_restrict (Y ∪ Z)).both)
  obtain ⟨U, rfl⟩ := cutF.actsOn_iff.1 hF
  obtain ⟨w, rfl⟩ := cutZ.symm.exists_matrix φ
  let Θ : Matrix (A × R) (B × C) ℂ := of fun p q => ∑ i, U (p.1, q.1) i * w (p.2, i) q.2
  have tied : lift (fun c => (x c, y c)) (fun c => (r c, z c)) U *ᵥ cutZ.symm.vector w = cutΓ.symm.vector Θ :=
    cutF.lift_mulVec U (of fun i p => w (p.1, i) p.2)
  have product : glue (cutΓ.symm.vector Θ) (Y ∪ Z) =
      cut.vector (pad (regroup (stack U * (stack U)ᴴ) * (regroup (w * wᴴ))ᵀ) (bell _)) :=
    funext fun c => (cutΓ.glue_apply Θ c).trans (congrArg (· * _) (gram_contract U w _ _ _ _))
  rw [cutZ.symm.norm_ofMatrix] at short
  rw [MaxEntropyLE, tied, product, cut.sumSchmidt_eq, traceNorm_pad _ isState_bell]
  refine sq_le_two_rpow_of_le_mul (k := k + l) (l := -m) (traceNorm_nonneg _) (traceNorm_mul_le_frobeniusNorm _ _) ?_ ?_
    (by linarith)
  · rw [frobeniusNorm_regroup]
    refine sq_le_two_rpow_of_le_mul (frobeniusNorm_nonneg _) (frobeniusNorm_mul_le_opNorm_mul _ _)
      (few.opNorm_stack_le hx hy cutF.right apart) ?_ le_rfl
    rw [frobeniusNorm_conjTranspose, frobeniusNorm_stack]
    exact pairs.frobeniusNorm_le cutF
  · rw [frobeniusNorm_transpose, frobeniusNorm_regroup]
    refine le_trans (pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2) ((cutZ.symm.minEntropyGE_iff w).1 spread.compl)
    exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (opNorm_nonneg w) ((frobeniusNorm_conjTranspose w).trans_le short))

/-- Equation (6.2): an operator that is applied before gluing, away from `Γ`, acts on both halves, and moves the cut in both. -/
theorem Moves.sumSchmidt_glue_le {C : Op (Config d)} {S T : Finset α} (moves : Moves C S T) (hC : ActsOn C Γᶜ)
    (ψ : Ket (Config d)) : sumSchmidt (glue (C *ᵥ ψ) Γ) (sides T T) ≤ sumSchmidt (glue ψ Γ) (sides S S) := by
  rw [glue, hC.reduced_mulVec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← withMirror_mulVec]
  refine Moves.sumSchmidt_le ((moves_iff (isCut_restrict d S).both (isCut_restrict d T).both).2 ?_) _
  obtain ⟨K, _, L, R, small, eq⟩ := moves
  have doubled {A A' : Type} [Fintype A] [Fintype A'] (L : Matrix (K × A') A ℂ) :
      ((L ⊗ₖ Lᴴᵀ).submatrix (fun k : (K × K) × A' × A' => ((k.1.1, k.2.1), k.1.2, k.2.2)) id).opNorm ≤ L.opNorm ^ 2 :=
    (opNorm_submatrix_le _ (by rearranges) Function.injective_id).trans_eq
      (by rw [opNorm_kronecker, opNorm_transpose, opNorm_conjTranspose, sq])
  refine ⟨K × K, inferInstance, _, _, (mul_le_mul (doubled L) (doubled R) (opNorm_nonneg _) (sq_nonneg _)).trans
    ((mul_pow _ _ 2).ge.trans (pow_le_one₀ (by positivity) small)), fun x y => ?_⟩
  rw [withMirror, of_apply, eq, eq, star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [star_mul']; exact mul_mul_mul_comm _ _ _ _

end QuantumEntropy
