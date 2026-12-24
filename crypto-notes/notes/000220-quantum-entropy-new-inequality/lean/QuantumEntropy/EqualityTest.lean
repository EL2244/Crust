import QuantumEntropy.Moves
import QuantumEntropy.Typical
import Shared.LinearAlgebra.Projections

/-!
# The state supplies its own equality test (Section 5)

Tie each system of a set D to a partner, and rescale the marginal on D. If the systems share one uniform classical value, the
result τ is a multiple of the projector on the event that they are all equal. In general it need not resemble a projector, but τ²
does the two things that we ask of an equality test: it makes the systems of D interchangeable in bounds on Schmidt coefficients,
and it lets enough of the state through.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {Ω : Ket (Config d)} {D S T : Finset α} {k η e : ℝ}

/-- If the systems of `D` were equal, the sets `S` and `T` would learn the same from them: either both miss `D`, or both meet it.
In the second case some system of `D` has to lie outside both. -/
def Interchangeable (D S T : Finset α) : Prop :=
  (∀ x ∈ D, x ∉ S ∧ x ∉ T) ∨ (∃ x ∈ D, x ∈ S) ∧ (∃ x ∈ D, x ∈ T) ∧ ∃ x ∈ D, x ∉ S ∧ x ∉ T

theorem Interchangeable.symm (h : Interchangeable D S T) : Interchangeable D T S := by
  unfold Interchangeable at *
  grind only

theorem Interchangeable.congr {S' T' : Finset α} (h : Interchangeable D S T)
    (same : ∀ x ∈ D, (x ∈ S ↔ x ∈ S') ∧ (x ∈ T ↔ x ∈ T')) : Interchangeable D S' T' := by
  unfold Interchangeable at *
  grind only

/-- `C` lets `Ω` through with a loss of at most `k` bits: an operator on `D` of squared norm at most 2ᵏ undoes it, up to
the error `e`. -/
def LetsThrough (Ω : Ket (Config d)) (D : Finset α) (C : Op (Config d)) (k e : ℝ) : Prop :=
  ∃ R, ActsOn R D ∧ R.opNorm ^ 2 ≤ 2 ^ k ∧ Gentle Ω (R * C) e

/-- `C` tests, for each `v` in `W`, that the systems of `D v` are equal. It lets `Ω` through with loss `k` and error `e`. -/
structure IsEqualityTest {V : Type} (Ω : Ket (Config d)) (W : Finset V) (D : V → Finset α) (C : Op (Config d)) (k e : ℝ) :
    Prop where
  actsOn : ActsOn C (W.biUnion D)
  hermitian : Cᴴ = C
  small : C.opNorm ≤ 1
  moves : ∀ S T, (∀ x ∉ W.biUnion D, x ∈ S ↔ x ∈ T) → (∀ v ∈ W, Interchangeable (D v) S T) → Moves C S T
  letsThrough : LetsThrough Ω (W.biUnion D) C k e

/-! ## The rescaled marginal moves cuts -/

/-- The paper's τ. -/
def rescaledMarginal (Ω : Ket (Config d)) (D : Finset α) (F : α → Op (Config d)) (k η : ℝ) : Op (Config d) :=
  (2 ^ (k - (D.card + 1) * η) : ℝ) • reduced (tensorOver D F *ᵥ Ω) D

variable {partner : α → α} {F : α → Op (Config d)}

local notation "τ" => rescaledMarginal Ω D F k η

theorem actsOn_rescaledMarginal : ActsOn τ D := (actsOn_reduced _ D).smul _

theorem posSemidef_rescaledMarginal : (τ).PosSemidef :=
  (posSemidef_reduced _ D).smul (two_rpow_pos _).le

namespace Ties
variable (h : Ties Ω D id partner F (fun _ => k) η e)
include h

theorem opNorm_rescaledMarginal_le (some : D.Nonempty) : (τ).opNorm ≤ 1 := by
  have flat := minEntropyGE_iff_reduced_le.1 (h.minEntropyGE subset_rfl some)
  rw [image_id] at flat
  refine (posSemidef_rescaledMarginal.opNorm_le_iff_le_smul_one zero_le_one).2
    ((smul_le_smul_of_nonneg_left flat (two_rpow_pos _).le).trans_eq ?_)
  rw [smul_smul, two_rpow_mul, add_neg_cancel, Real.rpow_zero]

/-- Equation (5.5): τ moves systems of `D` across a cut, provided that one of them stays behind on each side. -/
theorem moves_of_subset (hη : 0 ≤ η) (sub : S ⊆ T) (within : T \ S ⊆ D) (left : ∃ x ∈ D, x ∈ S) (right : ∃ x ∈ D, x ∉ T) :
    Moves τ S T := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := And.intro left right
  have outside := h.disjoint (R := D ∩ S ∪ D \ T) subset_rfl (by sets)
  rw [image_id, image_union] at outside
  have apart := h.symm.disjoint_of_disjoint (Q := D ∩ S) (R := D \ T) inter_subset_left sdiff_subset (by sets)
  have hP := (h.subset (inter_subset_left (s₂ := S))).symm
  have hQ := h.subset (sdiff_subset (t := T))
  have flat₁ := (h.subset (sdiff_subset (t := D \ T))).symm.minEntropyGE (Q := D ∩ S) (by sets) ⟨p, by sets⟩
  have flat₂ := (h.subset (sdiff_subset (t := D ∩ S))).minEntropyGE (Q := D \ S) (by sets) ⟨q, by sets⟩
  have sizes : ((D \ S).card + (D ∩ S).card : ℝ) = D.card := by exact_mod_cast card_sdiff_add_card_inter D S
  have fewer : ((D \ T).card : ℝ) * η ≤ (D \ S).card * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (by sets))) hη
  refine moves_reduced (k₁ := (D \ T).card * η) sub within outside (disjoint_union_left.1 apart).1
    (ket := by rw [h.onDisjoint.split (sdiff_subset (t := T)), ← mulVec_mulVec])
    (by simpa only [image_id] using hQ.actsOn) (by simpa only [image_id] using hQ.allows) flat₁
    (bra := by rw [h.onDisjoint.split (inter_subset_left (s₂ := S)), ← mulVec_mulVec])
    (by simpa only [image_id] using hP.actsOn) hP.allows (image_id (s := D \ S) ▸ flat₂) ?_
  rw [← sizes]
  linarith

/-- Proposition 5.1(i): τ² goes from `S` to `S ∪ T`, and from there to `T`. -/
theorem moves (hη : 0 ≤ η) (some : D.Nonempty) (same : ∀ x ∉ D, x ∈ S ↔ x ∈ T) (swap : Interchangeable D S T) :
    Moves (τ * τ) S T := by
  rcases swap with miss | ⟨meetS, ⟨y, hy⟩, z, hz⟩
  · obtain rfl : S = T := by sets
    have stay : Moves τ Sᶜ Sᶜ := (actsOn_rescaledMarginal.compl (by sets)).moves (h.opNorm_rescaledMarginal_le some)
    simpa only [compl_compl] using (stay.mul stay).compl
  · have grow : Moves τ S (S ∪ T) := h.moves_of_subset hη subset_union_left (by sets) meetS ⟨z, by sets⟩
    have shrink : Moves τ (S ∪ T)ᶜ Tᶜ := h.moves_of_subset hη (by sets) (by sets) ⟨z, by sets⟩ ⟨y, by sets⟩
    exact Moves.mul (by simpa only [compl_compl] using shrink.compl) grow

end Ties

/-! ## It lets the state through -/

/-- The square of a marginal can be inverted on its eigenvalues above 2⁻ᵏ. The product is the projector `E` on those eigenvalues,
and what `E` removes has min-entropy at least `k`. -/
theorem exists_inverse_above (γ : Ket (Config d)) (D : Finset α) (k : ℝ) : ∃ R E : Op (Config d),
    ActsOn R D ∧ R.opNorm ≤ 2 ^ (k + k) ∧ R * (reduced γ D * reduced γ D) = E ∧ IsStarProjection E ∧
      MinEntropyGE (γ - E *ᵥ γ) D k := by
  obtain ⟨A, _, _, f, hf⟩ := exists_reads d D
  obtain ⟨B, _, _, g, hg⟩ := exists_reads d Dᶜ
  have h := IsCut.mk hf hg
  obtain ⟨M, rfl⟩ := h.exists_matrix γ
  have pos := posSemidef_self_mul_conjTranspose M
  have diag := pos.1.isDiagonalization
  let keep (x : ℝ) : ℝ := if 2 ^ (-k) ≤ x then 1 else 0
  let invert (x : ℝ) : ℝ := if 2 ^ (-k) ≤ x then x⁻¹ * x⁻¹ else 0
  refine ⟨lift f g (cfc invert (M * Mᴴ)), lift f g (cfc keep (M * Mᴴ)), h.actsOn_lift _, ?_, ?_, h.isProjection_lift ?_, ?_⟩
  · rw [h.opNorm_lift, (diag.cfc invert).opNorm_le_iff (two_rpow_pos _).le]
    intro i
    simp only [invert]
    split_ifs with large
    · have : (pos.1.eigenvalues i)⁻¹ ≤ 2 ^ k := by
        simpa only [Real.rpow_neg two_pos.le, inv_inv] using inv_anti₀ (two_rpow_pos _) large
      rw [abs_mul_self, ← two_rpow_mul]
      exact mul_self_le_mul_self (inv_nonneg.2 (pos.eigenvalues_nonneg i)) this
    · simpa using (two_rpow_pos _).le
  · rw [h.reduced_eq, h.lift_mul, h.lift_mul]
    refine congrArg _ (((diag.cfc invert).mul (diag.mul diag)).unique (diag.cfc keep) fun i => ?_)
    simp only [invert, keep]
    split_ifs with large
    · have := ((two_rpow_pos _).trans_le large).ne'
      field_simp
    · exact zero_mul _
  · exact pos.1.isProjection_cfc _
  · have rest : ofMatrix f g M - ofMatrix f g (cfc keep (M * Mᴴ) * M) = ofMatrix f g (cfc (1 - keep ·) (M * Mᴴ) * M) := by
      rw [pos.1.cfc_sub (fun _ => 1), pos.1.cfc_one, Matrix.sub_mul, Matrix.one_mul]
      rfl
    rw [h.lift_mulVec, rest, h.minEntropyGE_iff, ← opNorm_self_mul_conjTranspose, conjTranspose_mul, (isHermitian_cfc _ _).eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc M, ((diag.cfc _).mul (diag.mul (diag.cfc _))).opNorm_le_iff (two_rpow_pos _).le]
    intro i
    simp only [keep]
    split_ifs with large
    · simpa using (two_rpow_pos (-k)).le
    · simpa [abs_of_nonneg (pos.eigenvalues_nonneg i)] using (not_le.1 large).le

/-- A component `χ` of `γ` is short if its min-entropy is well above the max-entropy of a vector `φ` near `γ`. -/
theorem norm_le_of_entropy_gap {γ χ φ : Ket (Config d)} (component : ‖χ‖₂ ^ 2 = (braket χ γ).re)
    (thin : MinEntropyGE χ D (k + η)) (few : MaxEntropyLE φ D k) (he : 0 ≤ e) (gap : 2 ^ (-η) ≤ e ^ 4) :
    ‖χ‖₂ ≤ e + ‖γ - φ‖₂ := by
  have overlap : maxSchmidt χ D * sumSchmidt φ D ≤ e ^ 2 :=
    le_of_sq_le_sq (((sq_le_two_rpow_of_le_mul (mul_nonneg maxSchmidt_nonneg sumSchmidt_nonneg) le_rfl thin few
      (by linarith)).trans gap).trans_eq (by ring)) (sq_nonneg e)
  have near := re_braket_le χ (γ - φ)
  rw [braket_sub_right, Complex.sub_re, ← component, re_braket_comm] at near
  have far := (re_braket_le_schmidt φ χ D).trans overlap
  by_contra! long
  have hb := norm₂_nonneg (γ - φ)
  have : e * e < ‖χ‖₂ * (‖χ‖₂ - ‖γ - φ‖₂) := mul_lt_mul'' (by linarith) (by linarith) he he
  linarith

/-- Proposition 5.1(ii). Nearly all the weight on `D` lies on about 2ᵏ values, so it lies where τ is not small. -/
theorem Ties.letsThrough (h : Ties Ω D id partner F (fun _ => k) η e) {P : Op (Config d)} (typical : Gentle Ω P e)
    (few : MaxEntropyLE (P *ᵥ Ω) D (k + D.card * η)) (gap : 2 ^ (-η) ≤ e ^ 4) :
    LetsThrough Ω D (τ * τ) ((8 * D.card + 8) * η) ((9 * D.card + 2) * e) := by
  have near := h.gentle.near
  unfold rescaledMarginal
  generalize tensorOver D F *ᵥ Ω = γ at near
  obtain ⟨R, E, hR, norm, product, projection, thin⟩ := exists_inverse_above γ D (k + D.card * η + η)
  have removed : ‖γ - E *ᵥ γ‖₂ ≤ e + ‖γ - P *ᵥ Ω‖₂ := by
    refine norm_le_of_entropy_gap ?_ thin few typical.nonneg gap
    rw [norm₂_sq, re_braket_comm, braket_sub_right, Complex.sub_re, ← normSq_projection_mulVec projection, ← normSq_eq_re]
    linarith [normSq_projection_add projection γ]
  refine ⟨(2 ^ (-2 * (k - (D.card + 1) * η)) : ℝ) • R, hR.smul _, ?_, ?_⟩
  · rw [opNorm_real_smul, abs_of_pos (two_rpow_pos _)]
    exact sq_le_two_rpow_of_le_mul (by positivity) (mul_le_mul_of_nonneg_left norm (two_rpow_pos _).le)
      ((sq _).trans (two_rpow_mul _ _)).le ((sq _).trans (two_rpow_mul _ _)).le (by linarith)
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, two_rpow_mul, product]
    rw [show ∀ c : ℝ, c + c + -2 * c = 0 from fun c => by ring, Real.rpow_zero, one_smul]
    have shrinks := norm₂_projection_mulVec_le projection (Ω - γ)
    rw [mulVec_sub] at shrinks
    refine ⟨projection.opNorm_le_one, ?_⟩
    linarith [norm₂_triangle (E *ᵥ Ω) (E *ᵥ γ) Ω, norm₂_triangle (E *ᵥ γ) γ Ω, norm₂_triangle γ Ω (P *ᵥ Ω), typical.near,
      norm₂_sub_comm Ω γ, norm₂_sub_comm (E *ᵥ γ) γ, norm₂_sub_comm Ω (P *ᵥ Ω)]

/-! ## The test -/

variable {V : Type} [DecidableEq V]

/-- **Proposition 5.1.** The square of the rescaled marginal is an equality test. -/
theorem Ties.isEqualityTest {D : V → Finset α} {v : V} (h : Ties Ω (D v) id partner F (fun _ => k) η e) (some : (D v).Nonempty)
    (hη : 0 ≤ η) {P : Op (Config d)} (typical : Gentle Ω P e) (few : MaxEntropyLE (P *ᵥ Ω) (D v) (k + (D v).card * η))
    (gap : 2 ^ (-η) ≤ e ^ 4) :
    IsEqualityTest Ω {v} D (rescaledMarginal Ω (D v) F k η * rescaledMarginal Ω (D v) F k η)
      ((8 * (D v).card + 8) * η) ((9 * (D v).card + 2) * e) where
  actsOn := by rw [singleton_biUnion]; exact actsOn_rescaledMarginal.mul actsOn_rescaledMarginal
  hermitian := by rw [conjTranspose_mul, posSemidef_rescaledMarginal.1.eq]
  small := opNorm_mul_le_one (h.opNorm_rescaledMarginal_le some) (h.opNorm_rescaledMarginal_le some)
  moves S T same swap := h.moves hη some (by rwa [singleton_biUnion] at same) (swap v (mem_singleton_self v))
  letsThrough := by rw [singleton_biUnion]; exact h.letsThrough typical few gap

namespace IsEqualityTest
variable {W W' : Finset V} {D : V → Finset α} {C C' : Op (Config d)} {k' e' : ℝ}

theorem mono (h : IsEqualityTest Ω W D C k e) (hk : k ≤ k') (he : e ≤ e') : IsEqualityTest Ω W D C k' e' :=
  { h with letsThrough := h.letsThrough.imp fun _ r => ⟨r.1, r.2.1.trans (two_rpow_le hk), r.2.2.mono he⟩ }

theorem one : IsEqualityTest Ω ∅ D 1 0 0 where
  actsOn := actsOn_one _
  hermitian := conjTranspose_one
  small := opNorm_one_le
  moves S T same _ := by
    obtain rfl : S = T := Finset.ext fun x => same x (by simp)
    exact (actsOn_one S).moves opNorm_one_le
  letsThrough := ⟨1, actsOn_one _, by simp [opNorm_one], by simpa using gentle_one⟩

/-- Tests on disjoint sets of systems combine. Each moves its own part of the cut. -/
theorem mul (h : IsEqualityTest Ω W D C k e) (h' : IsEqualityTest Ω W' D C' k' e')
    (apart : Disjoint (W.biUnion D) (W'.biUnion D)) : IsEqualityTest Ω (W ∪ W') D (C * C') (k + k') (e' + e) := by
  have both {F F' : Op (Config d)} (hF : ActsOn F (W.biUnion D)) (hF' : ActsOn F' (W'.biUnion D)) :
      ActsOn (F * F') ((W ∪ W').biUnion D) := (hF.mono (by sets)).mul (hF'.mono (by sets))
  refine ⟨both h.actsOn h'.actsOn, ?_, opNorm_mul_le_one h.small h'.small, fun S T same swap => ?_, ?_⟩
  · rw [conjTranspose_mul, h.hermitian, h'.hermitian, h.actsOn.commute h'.actsOn apart]
  · -- Halfway, the cut agrees with `S` on the systems of `C` and with `T` elsewhere.
    refine Moves.mul (T := S ∩ W.biUnion D ∪ T \ W.biUnion D) (h.moves _ _ (by sets) fun v hv => ?_)
      (h'.moves _ _ (by rw [union_biUnion] at same; sets) fun v hv => ?_)
    · have := subset_biUnion_of_mem D hv
      exact (swap v (mem_union_left _ hv)).congr (by sets)
    · have := subset_biUnion_of_mem D hv
      exact (swap v (mem_union_right _ hv)).congr (by sets)
  · obtain ⟨R, hR, norm, gentle⟩ := h.letsThrough
    obtain ⟨R', hR', norm', gentle'⟩ := h'.letsThrough
    refine ⟨R * R', both hR hR', sq_le_two_rpow_of_le_mul (opNorm_nonneg _) (opNorm_mul_le R R') norm norm' le_rfl, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', ← h.actsOn.commute hR' apart]
    simpa only [Matrix.mul_assoc] using gentle.mul gentle'

/-- The test passes both bounds from one cut to an interchangeable one. -/
theorem schmidt_le (h : IsEqualityTest Ω W D C k e) (same : ∀ x ∉ W.biUnion D, x ∈ S ↔ x ∈ T)
    (swap : ∀ v ∈ W, Interchangeable (D v) S T) (φ : Ket (Config d)) :
    maxSchmidt (C *ᵥ φ) T ≤ maxSchmidt φ S ∧ sumSchmidt (C *ᵥ φ) T ≤ sumSchmidt φ S :=
  ⟨Moves.maxSchmidt_le (h.hermitian.symm ▸ h.moves T S (fun x hx => (same x hx).symm) fun v hv => (swap v hv).symm) φ,
    (h.moves S T same swap).sumSchmidt_le φ⟩

end IsEqualityTest

/-- Tests for the single labels give a test for all of them. -/
theorem exists_equalityTest_of_each {D : V → Finset α} (apart : ∀ v w, v ≠ w → Disjoint (D v) (D w))
    (each : ∀ v, ∃ C, IsEqualityTest Ω {v} D C k e) (W : Finset V) : ∃ C, IsEqualityTest Ω W D C (W.card * k) (W.card * e) := by
  induction W using Finset.induction_on with
  | empty => exact ⟨1, IsEqualityTest.one.mono (by simp) (by simp)⟩
  | insert v W new ih =>
    obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro (each v) ih
    rw [card_insert_of_notMem new, insert_eq]
    refine ⟨_, (hC.mul hC' ?_).mono (by push_cast; linarith) (by push_cast; linarith)⟩
    rw [singleton_biUnion, disjoint_biUnion_right]
    exact fun w hw => apart v w fun e => new (e ▸ hw)

end QuantumEntropy
