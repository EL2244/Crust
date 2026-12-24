import QuantumEntropy.Systems.Coordinates

/-!
# Operators on some of the systems, and partial traces

As in the paper, an operator F on some of the systems is identified with F ⊗ 1. In particular partial traces and marginals are
operators on the whole space, so that they can be multiplied and compared freely.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : Config d → A} {g : Config d → B}
  {J X Y : Finset α} {F G : Op (Config d)}

/-! ## Local operators -/

/-- The operator M ⊗ 1. -/
def lift (f : Config d → A) (g : Config d → B) (M : Op A) : Op (Config d) := ofBlocks f g (M ⊗ₖ 1)

theorem lift_apply (M : Op A) (x y : Config d) : lift f g M x y = if g x = g y then M (f x) (f y) else 0 := by
  simp [lift, ofBlocks, Matrix.one_apply]

theorem lift_swap (N : Op B) : lift g f N = ofBlocks f g (1 ⊗ₖ N) := Matrix.ext fun _ _ => mul_comm _ _

theorem conjTranspose_lift (M : Op A) : (lift f g M)ᴴ = lift f g Mᴴ := by
  rw [lift, conjTranspose_ofBlocks, conjTranspose_kronecker, conjTranspose_one, lift]

theorem lift_smul (c : ℝ) (M : Op A) : lift f g (c • M) = c • lift f g M := by
  ext x y
  simp [lift_apply]

theorem lift_mono {M M' : Op A} (le : M ≤ M') : lift f g M ≤ lift f g M' :=
  submatrix_le_submatrix (kronecker_le_kronecker_right le PosSemidef.one) _

/-- `F` acts within the set `J` of systems. -/
def ActsOn (F : Op (Config d)) (J : Finset α) : Prop := ∃ M, F = lift J.restrict Jᶜ.restrict M

namespace IsCut
variable (h : IsCut J f g)
include h

theorem lift_mul (M M' : Op A) : lift f g M * lift f g M' = lift f g (M * M') := by
  rw [lift, lift, h.ofBlocks_mul, ← mul_kronecker_mul, Matrix.one_mul, lift]

theorem lift_one : lift f g 1 = 1 := by
  rw [lift, one_kronecker_one]
  exact submatrix_one_equiv h.equiv

theorem lift_mulVec (M : Op A) (Φ : Matrix A B ℂ) : lift f g M *ᵥ ofMatrix f g Φ = ofMatrix f g (M * Φ) := by
  ext x
  simp only [mulVec, dotProduct, lift_apply, ofMatrix]
  rw [h.sum_eq fun a b => (if g x = b then M (f x) a else 0) * Φ a b]
  simp [Matrix.mul_apply]

theorem opNorm_lift (M : Op A) : (lift f g M).opNorm = M.opNorm := by
  have := h.symm.nonempty
  rw [lift, h.opNorm_ofBlocks, opNorm_kronecker, opNorm_one, mul_one]

theorem isProjection_lift {M : Op A} (hM : IsStarProjection M) : IsStarProjection (lift f g M) :=
  .of_isHermitian ((conjTranspose_lift M).trans (congrArg _ hM.isHermitian)) (by rw [h.lift_mul, hM.mul_self])

theorem lift_le_lift {M M' : Op A} : lift f g M ≤ lift f g M' ↔ M ≤ M' := by
  obtain ⟨b⟩ := h.symm.nonempty
  have block (M : Op A) : (lift f g M).submatrix (fun a => h.equiv.symm (a, b)) (fun a => h.equiv.symm (a, b)) = M := by
    ext a a'
    simp only [submatrix_apply, lift_apply, h.left_symm, h.right_symm, ite_true]
  exact ⟨fun le => by simpa only [block] using submatrix_le_submatrix le fun a => h.equiv.symm (a, b), lift_mono⟩

/-- The norm of a matrix, in terms of its Gram matrix on the whole space. -/
theorem lift_gram_le_iff {I : Type} [Fintype I] {M : Matrix A I ℂ} {c : ℝ} (hc : 0 ≤ c) :
    lift f g (M * Mᴴ) ≤ c • 1 ↔ M.opNorm ^ 2 ≤ c := by
  rw [← h.lift_one, ← lift_smul, h.lift_le_lift, ← opNorm_self_mul_conjTranspose,
    (posSemidef_self_mul_conjTranspose M).opNorm_le_iff_le_smul_one hc]

theorem actsOn_iff : ActsOn F J ↔ ∃ M, F = lift f g M := by
  obtain ⟨e, rfl⟩ := (reads_restrict J).exists_equiv h.left
  obtain ⟨e', rfl⟩ := (reads_restrict Jᶜ).exists_equiv h.right
  constructor <;> rintro ⟨M, rfl⟩
  · exact ⟨M.submatrix e.symm e.symm, by ext; simp [lift_apply]⟩
  · exact ⟨M.submatrix e e, by ext; simp [lift_apply]⟩

theorem actsOn_lift (M : Op A) : ActsOn (lift f g M) J := h.actsOn_iff.2 ⟨M, rfl⟩

end IsCut

theorem actsOn_one (J : Finset α) : ActsOn (1 : Op (Config d)) J := ⟨1, (isCut_restrict d J).lift_one.symm⟩

namespace ActsOn

theorem mul (hF : ActsOn F J) (hG : ActsOn G J) : ActsOn (F * G) J := by
  obtain ⟨⟨M, rfl⟩, ⟨N, rfl⟩⟩ := And.intro hF hG
  exact ⟨_, (isCut_restrict d J).lift_mul M N⟩

theorem smul (hF : ActsOn F J) (c : ℝ) : ActsOn (c • F) J := by
  obtain ⟨M, rfl⟩ := hF
  exact ⟨_, (lift_smul c M).symm⟩

theorem mono (hF : ActsOn F X) (sub : X ⊆ Y) : ActsOn F Y := by
  have x := reads_restrict (d := d) X
  have y := reads_restrict (d := d) (Y \ X)
  have r := reads_restrict (d := d) Yᶜ
  obtain ⟨M, rfl⟩ := (isCut X x (y.pair r)).actsOn_iff.1 hF
  refine (isCut Y (x.pair y) r).actsOn_iff.2 ⟨M ⊗ₖ 1, ?_⟩
  ext z z'
  by_cases e : Yᶜ.restrict z = Yᶜ.restrict z' <;> simp [lift_apply, Matrix.one_apply, e]

theorem compl (hF : ActsOn F X) (apart : Disjoint X Y) : ActsOn F Yᶜ :=
  hF.mono apart.le_compl_right

theorem commute (hF : ActsOn F X) (hG : ActsOn G Y) (apart : Disjoint X Y) : F * G = G * F := by
  have h := isCut_restrict d X
  obtain ⟨M, rfl⟩ := hF
  obtain ⟨N, rfl⟩ := h.symm.actsOn_iff.1 (hG.compl apart.symm)
  rw [lift_swap N, lift, h.ofBlocks_mul, h.ofBlocks_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

theorem mulVec_comm (hF : ActsOn F X) (hG : ActsOn G Y) (apart : Disjoint X Y) (φ : Ket (Config d)) :
    F *ᵥ G *ᵥ φ = G *ᵥ F *ᵥ φ := by
  rw [mulVec_mulVec, mulVec_mulVec, hF.commute hG apart]

end ActsOn

/-! ## Partial traces -/

/-- The partial trace tr_J F, tensored with the identity on `J`. -/
def traceOut (J : Finset α) (F : Op (Config d)) : Op (Config d) :=
  lift Jᶜ.restrict J.restrict (traceLeft ((isCut_restrict d J).blocks F))

theorem IsCut.traceOut_eq (h : IsCut J f g) (N : Op (A × B)) : traceOut J (ofBlocks f g N) = lift g f (traceLeft N) := by
  have h' := isCut_restrict d J
  obtain ⟨e, rfl⟩ := h'.left.exists_equiv h.left
  obtain ⟨e', rfl⟩ := h'.right.exists_equiv h.right
  ext x y
  simp only [traceOut, lift_apply, traceLeft_apply, blocks, ofBlocks, submatrix_apply, h'.left_symm, h'.right_symm,
    e.injective.eq_iff]
  rw [← e.sum_comp]

theorem traceOut_empty (F : Op (Config d)) : traceOut ∅ F = F := by
  have h : IsCut (d := d) ∅ (fun _ => ()) id :=
    ⟨⟨by simp, fun _ => ⟨fun _ => Classical.arbitrary _, rfl⟩⟩, ⟨by simp [funext_iff], Function.surjective_id⟩⟩
  obtain ⟨N, rfl⟩ := h.exists_blocks F
  rw [h.traceOut_eq]
  ext x y
  simp [lift_apply, traceLeft_apply, ofBlocks]

theorem traceOut_smul (c : ℝ) (F : Op (Config d)) : traceOut J (c • F) = c • traceOut J F :=
  (congrArg _ (traceLeft_smul c ((isCut_restrict d J).blocks F))).trans (lift_smul c _)

theorem traceOut_mono (le : F ≤ G) : traceOut J F ≤ traceOut J G := by
  refine lift_mono (Matrix.le_iff.2 ?_)
  rw [← traceLeft_sub]
  exact posSemidef_traceLeft (submatrix_le_submatrix le _)

theorem traceOut_union (apart : Disjoint X Y) (F : Op (Config d)) : traceOut (X ∪ Y) F = traceOut X (traceOut Y F) := by
  obtain ⟨A, _, _, x, hx⟩ := exists_reads d X
  obtain ⟨B, _, _, y, hy⟩ := exists_reads d Y
  obtain ⟨R, _, _, r, hr⟩ := exists_reads d (X ∪ Y)ᶜ
  have cutX := isCut X hx (hy.pair hr)
  have cutY := isCut Y hy (hx.pair hr)
  have cutXY := isCut (X ∪ Y) (hx.pair hy) hr
  obtain ⟨N, rfl⟩ := cutY.exists_blocks F
  rw [cutY.traceOut_eq]
  refine (cutXY.traceOut_eq (of fun p q => N (p.1.2, p.1.1, p.2) (q.1.2, q.1.1, q.2))).trans (Eq.trans ?_
    (cutX.traceOut_eq (of fun p q => traceLeft N (p.1, p.2.2) (q.1, q.2.2) * (1 : Op B) p.2.1 q.2.1)).symm)
  ext z z'
  by_cases e : y z = y z' <;> simp [lift_apply, traceLeft_apply, Fintype.sum_prod_type, Matrix.one_apply, e]

/-- An operator on the other systems passes through a partial trace. -/
theorem ActsOn.traceOut_conj (hF : ActsOn F Jᶜ) (G : Op (Config d)) : traceOut J (F * G * Fᴴ) = F * traceOut J G * Fᴴ := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.symm.actsOn_iff.1 hF
  obtain ⟨N, rfl⟩ := h.exists_blocks G
  conv_rhs => rw [h.traceOut_eq, conjTranspose_lift, h.symm.lift_mul, h.symm.lift_mul]
  rw [lift_swap M, conjTranspose_ofBlocks, h.ofBlocks_mul, h.ofBlocks_mul, h.traceOut_eq, traceLeft_conj_one_kronecker]

/-- A contraction on the systems that are traced out can only decrease the result. -/
theorem ActsOn.traceOut_conj_le (hF : ActsOn F J) (small : F.opNorm ≤ 1) (hG : G.PosSemidef) :
    traceOut J (F * G * Fᴴ) ≤ traceOut J G := by
  obtain ⟨A, _, _, f, hf⟩ := exists_reads d J
  obtain ⟨B, _, _, g, hg⟩ := exists_reads d Jᶜ
  have h := IsCut.mk hf hg
  obtain ⟨M, rfl⟩ := h.actsOn_iff.1 hF
  obtain ⟨G, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hG
  obtain ⟨N, rfl⟩ := h.exists_blocks G
  rw [h.opNorm_lift, opNorm_le_iff_conjTranspose_mul_self_le zero_le_one, one_pow, one_smul] at small
  -- Complete `M` to a measurement `M`, `M'`. The difference of the two sides is the part that `M'` contributes.
  obtain ⟨M', hM'⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 small
  have cycle (M : Op A) : traceLeft (M ⊗ₖ (1 : Op B) * (Nᴴ * N) * (M ⊗ₖ (1 : Op B))ᴴ)
      = traceLeft ((Mᴴ * M) ⊗ₖ (1 : Op B) * (Nᴴ * N)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← traceLeft_kronecker_one_mul_comm, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]
  have total : traceLeft (Nᴴ * N) = traceLeft ((M'ᴴ * M' + Mᴴ * M) ⊗ₖ (1 : Op B) * (Nᴴ * N)) := by
    rw [← hM', sub_add_cancel, one_kronecker_one, Matrix.one_mul]
  rw [add_kronecker, Matrix.add_mul, traceLeft_add, ← cycle, ← cycle] at total
  rw [lift]
  simp only [conjTranspose_ofBlocks, h.ofBlocks_mul, h.traceOut_eq]
  exact lift_mono ((le_add_of_nonneg_left (posSemidef_traceLeft
    ((posSemidef_conjTranspose_mul_self N).mul_mul_conjTranspose_same _)).nonneg).trans total.ge)

/-! ## Marginals of a vector -/

/-- The marginal φ_J, tensored with the identity on the other systems. -/
def reduced (φ : Ket (Config d)) (J : Finset α) : Op (Config d) := traceOut Jᶜ (ketbra φ φ)

theorem IsCut.traceOut_ketbra (h : IsCut J f g) (M N : Matrix A B ℂ) :
    traceOut Jᶜ (ketbra (ofMatrix f g M) (ofMatrix f g N)) = lift f g (M * Nᴴ) :=
  h.symm.traceOut_eq (of fun p q => M p.2 p.1 * star (N q.2 q.1))

theorem IsCut.reduced_eq (h : IsCut J f g) (M : Matrix A B ℂ) : reduced (ofMatrix f g M) J = lift f g (M * Mᴴ) :=
  h.traceOut_ketbra M M

theorem actsOn_reduced (φ : Ket (Config d)) (J : Finset α) : ActsOn (reduced φ J) J := by
  obtain ⟨M, rfl⟩ := (isCut_restrict d J).exists_matrix φ
  exact ⟨_, (isCut_restrict d J).reduced_eq M⟩

theorem posSemidef_reduced (φ : Ket (Config d)) (J : Finset α) : (reduced φ J).PosSemidef :=
  ((posSemidef_traceLeft ((posSemidef_ketbra φ).submatrix _)).kronecker .one).submatrix _

theorem reduced_eq_traceOut (sub : X ⊆ Y) (φ : Ket (Config d)) : reduced φ X = traceOut (Y \ X) (reduced φ Y) := by
  rw [reduced, reduced, ← traceOut_union (by sets), show Y \ X ∪ Yᶜ = Xᶜ by sets]

theorem reduced_le_of_subset {φ ψ : Ket (Config d)} (le : reduced φ Y ≤ reduced ψ Y) (sub : X ⊆ Y) :
    reduced φ X ≤ reduced ψ X := by
  rw [reduced_eq_traceOut sub, reduced_eq_traceOut sub]
  exact traceOut_mono le

theorem ActsOn.reduced_mulVec (hF : ActsOn F J) (φ : Ket (Config d)) : reduced (F *ᵥ φ) J = F * reduced φ J * Fᴴ := by
  rw [reduced, ← conj_ketbra, (hF.compl disjoint_compl_right).traceOut_conj, reduced]

theorem ActsOn.reduced_mulVec_le (hF : ActsOn F X) (small : F.opNorm ≤ 1) (apart : Disjoint X J) (φ : Ket (Config d)) :
    reduced (F *ᵥ φ) J ≤ reduced φ J := by
  rw [reduced, ← conj_ketbra]
  exact (hF.compl apart).traceOut_conj_le small (posSemidef_ketbra φ)

end QuantumEntropy
