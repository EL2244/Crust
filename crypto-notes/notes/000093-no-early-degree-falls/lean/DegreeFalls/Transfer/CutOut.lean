import DegreeFalls.Transfer.Moore
import Shared.Algebra.MvPolynomial.Determinant
import Shared.LinearAlgebra.Rank

/-!
# Spaces that are cut out by the conjugates of one vector

`W(h)` is the space orthogonal to the first `c` conjugates of `h`. The span of a binary list is of this kind, and so is
the span of a Frobenius sequence. By Cramer's rule, a polynomial condition of degree `d` on a basis of `W(h)` becomes a
polynomial condition of degree about `d 2ᶜ` on `h`. These are the first two steps in the proof of Lemma 5.2.
-/

namespace DegreeFalls
noncomputable section
open Finset Module Submodule Matrix

variable {K ν ι : Type} [Field K] [Fintype ν] {c : ℕ}

/-- The matrix whose rows are the first `c` conjugates of `h`. -/
def conjugates (c : ℕ) (h : ν → K) : Matrix (Fin c) ν K := .of fun e => conjugate e h

/-- The space `W(h)`. -/
def cutOut (c : ℕ) (h : ν → K) : Submodule K (ν → K) := LinearMap.ker (conjugates c h).mulVecLin

theorem mem_cutOut {h x : ν → K} : x ∈ cutOut c h ↔ ∀ e : Fin c, conjugate e h ⬝ᵥ x = 0 := funext_iff

/-- The span of the list is cut out by `c` independent conjugates of one vector. -/
def IsCutOut (c : ℕ) (g : ι → ν → K) : Prop :=
  ∃ h, (LinearIndependent K fun e : Fin c => conjugate e h) ∧ span K (Set.range g) = cutOut c h

private theorem IsCutOut.of_orthogonal [Fintype ι] {g : ι → ν → K} (hg : LinearIndependent K g) {h : ν → K}
    (hh : LinearIndependent K fun e : Fin c => conjugate e h) (card : Fintype.card ι + c = Fintype.card ν)
    (orthogonal : ∀ i, g i ∈ cutOut c h) : IsCutOut c g := by
  refine ⟨h, hh, eq_of_le_of_finrank_eq (span_le.2 (Set.range_subset_iff.2 orthogonal)) ?_⟩
  have := (conjugates c h).rank_add_finrank_ker
  rw [LinearIndependent.rank_matrix (M := conjugates c h) hh, Fintype.card_fin] at this
  rw [finrank_span_eq_card hg, cutOut]
  omega

/-! ## The two kinds of example -/

section
variable [CharP K 2] [Algebra 𝔽₂ K]

/-- A binary vector that is orthogonal to `h` is orthogonal to all its conjugates. -/
theorem ofBinary_mem_cutOut [DecidableEq ν] (h : (ν → 𝔽₂) →ₗ[𝔽₂] K) {u : ν → 𝔽₂} (hu : h u = 0) (c : ℕ) :
    ofBinary K u ∈ cutOut c fun j => h (Pi.single j 1) := by
  have : (fun j => h (Pi.single j 1)) ⬝ᵥ ofBinary K u = h u := by
    conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, Algebra.smul_def]; exact mul_comm _ _
  refine mem_cutOut.2 fun e => ?_
  rw [← conjugate_ofBinary e, conjugate_dotProduct, this, hu, zero_pow (by positivity)]

/-- **Case (a).** Pack the binary constraints on a binary list into one vector over the large field. -/
theorem isCutOut_ofBinary [Fintype ι] {f : ι → ν → 𝔽₂} (hf : LinearIndependent 𝔽₂ f)
    (card : Fintype.card ι + c = Fintype.card ν) {β : Fin c → K} (hβ : LinearIndependent 𝔽₂ β) :
    IsCutOut c fun i => ofBinary K (f i) := by
  classical
  let N := span 𝔽₂ (Set.range f)
  have constraints : ((ν → 𝔽₂) ⧸ N) ≃ₗ[𝔽₂] Fin c → 𝔽₂ :=
    .ofFinrankEq _ _ (by rw [N.finrank_quotient, finrank_span_eq_card hf]; simp [← card])
  let h := Fintype.linearCombination 𝔽₂ β ∘ₗ constraints.toLinearMap ∘ₗ N.mkQ
  have zero (i) : N.mkQ (f i) = 0 := (Submodule.Quotient.mk_eq_zero N).2 (subset_span ⟨i, rfl⟩)
  have coordinates : LinearMap.range h = span 𝔽₂ (Set.range β) := by simp [h, LinearMap.range_comp]
  rw [← Submodule.map_top, ← (Pi.basisFun 𝔽₂ ν).span_eq, map_span, ← Set.range_comp'] at coordinates
  simp only [Pi.basisFun_apply] at coordinates
  refine .of_orthogonal (linearIndependent_algebraMap_comp_iff.2 hf) (linearIndependent_conjugates ?_) card fun i =>
    ofBinary_mem_cutOut h (by simp only [h, LinearMap.comp_apply, zero, map_zero]) c
  rw [coordinates, finrank_span_eq_card hβ, Fintype.card_fin]

/-- **Case (b).** A vector that is orthogonal to all but one of a full run of conjugates of `g` cuts out the Frobenius
sequence. -/
theorem isCutOut_frobeniusSequence [IsAlgClosed K] {g : ν → K} (hg : LinearIndependent 𝔽₂ g) {M : ℕ}
    (card : M + (c + 1) = Fintype.card ν) : IsCutOut (c + 1) fun i : Fin M => conjugate i g := by
  choose γ hγ using fun j => IsAlgClosed.exists_pow_nat_eq (g j) (Nat.two_pow_pos c)
  obtain rfl : conjugate c γ = g := funext hγ
  have independent : LinearIndependent 𝔽₂ γ := .of_comp ((iterateFrobenius K 2 c : K →+ K).toZModLinearMap 2) hg
  obtain ⟨h, nonzero, hh⟩ := (conjugates (M + c) γ).exists_ne_zero_mulVec_eq_zero_of_card_lt (by simp [← card])
  have orthogonal {e : ℕ} (lt : e < M + c) : conjugate e γ ⬝ᵥ h = 0 := congrFun hh ⟨e, lt⟩
  have last : conjugate (M + c) γ ⬝ᵥ h ≠ 0 := fun last => nonzero <| by
    have : h ∈ (span K (Set.range fun e : Fin (Fintype.card ν) => conjugate e γ)).perp := by
      refine mem_perp_span.2 ?_
      rintro _ ⟨e, rfl⟩
      obtain lt | eq : e.val < M + c ∨ e.val = M + c := by omega
      exacts [orthogonal lt, by simpa only [eq] using last]
    simpa [span_conjugates independent] using this
  have product (e t : ℕ) : conjugate e h ⬝ᵥ conjugate (t + e) γ = (conjugate t γ ⬝ᵥ h) ^ 2 ^ e := by
    rw [← conjugate_conjugate, conjugate_dotProduct, dotProduct_comm]
  have zero {e t : ℕ} (le : e ≤ t) (lt : t < M + c + e) : conjugate e h ⬝ᵥ conjugate t γ = 0 := by
    rw [← Nat.sub_add_cancel le, product, orthogonal (by omega), zero_pow (by positivity)]
  refine .of_orthogonal (h := h) (linearIndependent_conjugates (by rw [finrank_span_eq_card hg]; omega)) ?_
    (by simpa using card) fun i => mem_cutOut.2 fun e => by rw [conjugate_conjugate, zero (by omega) (by omega)]
  -- The conjugates of `h` are independent, because they pair triangularly with the next conjugates of `γ`.
  refine Fintype.linearIndependent_iff.2 fun a ha e => ?_
  induction e using WellFoundedLT.induction with | _ e earlier
  have := congrArg (· ⬝ᵥ conjugate (M + c + e) γ) ha
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at this
  rw [sum_eq_single_of_mem e (mem_univ e) fun e' _ ne => ?_, product] at this
  · exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ last)
  · rcases lt_or_gt_of_ne ne with lt | gt
    · rw [earlier e' lt, zero_mul]
    · rw [zero (by omega) (by have : e.val < e'.val := gt; omega), mul_zero]

end

/-! ## Cramer's rule -/

private theorem hasDegreeLE_conjugates_mulVec (x : ν → K) (e : Fin c) :
    HasDegreeLE (fun h : ν → K => (conjugates c h *ᵥ x) e) (2 ^ e.val) :=
  HasDegreeLEIn.sum fun j _ => .mul_const (((HasDegreeLEIn.coord j).pow (2 ^ e.val)).mono (mul_one _).le) (x j)

omit [Fintype ν] in
private theorem hasDegreeLE_det {A : (ν → K) → Matrix (Fin c) (Fin c) K}
    (h : ∀ e l, HasDegreeLE (A · e l) (2 ^ e.val)) : HasDegreeLE (fun h => (A h).det) (2 ^ c) := by
  refine ((HasDegreeLEIn.det (A := fun h => (A h)ᵀ) fun l e => h e l).congr fun _ => det_transpose _).mono ?_
  rw [Fin.sum_univ_eq_sum_range (2 ^ ·)]
  exact (Nat.geomSum_lt le_rfl fun _ => mem_range.1).le

/-- A polynomial `P` in the coordinates of a list, which is nonzero at an example, gives a nonzero polynomial in `h`.
Wherever that is nonzero, `W(h)` lies in the span of a list at which `P` is nonzero. -/
theorem IsCutOut.exists_polynomial {g₀ : ι → ν → K} (cut : IsCutOut c g₀) {P : (ι → ν → K) → K} {d : ℕ}
    (deg : HasDegreeLEIn Function.uncurry P d) (nonzero : P g₀ ≠ 0) :
    ∃ Q : (ν → K) → K, HasDegreeLE Q ((d + 1) * 2 ^ c) ∧ Q ≠ 0 ∧
      ∀ h, Q h ≠ 0 → ∃ g, P g ≠ 0 ∧ cutOut c h ≤ span K (Set.range g) := by
  obtain ⟨h₀, independent, spans⟩ := cut
  obtain ⟨B, hB⟩ := (rank_eq_card_height_iff_exists_right_inverse (A := conjugates c h₀)).1 independent.rank_matrix
  let minor (h : ν → K) : K := (conjugates c h * B).det
  -- Up to the factor `minor h`, this is the projection onto `W(h)` along the columns of `B`.
  let solve (h : ν → K) : (ν → K) →ₗ[K] ν → K :=
    minor h • LinearMap.id - B.mulVecLin ∘ₗ cramer (conjugates c h * B) ∘ₗ (conjugates c h).mulVecLin
  have solve_apply (h x) : solve h x = minor h • x - B *ᵥ cramer (conjugates c h * B) (conjugates c h *ᵥ x) := rfl
  have fixes {h x} (hx : x ∈ cutOut c h) : solve h x = minor h • x := by
    rw [solve_apply, show conjugates c h *ᵥ x = 0 from hx, map_zero, mulVec_zero, sub_zero]
  have kills (h y) : solve h (B *ᵥ y) = 0 := by
    rw [solve_apply, mulVec_mulVec, cramer_eq_adjugate_mulVec, mulVec_mulVec y, adjugate_mul, smul_mulVec, one_mulVec,
      mulVec_smul, sub_self]
  have deg_minor : HasDegreeLE minor (2 ^ c) := hasDegreeLE_det fun e l => hasDegreeLE_conjugates_mulVec (B · l) e
  have deg_solve (x j) : HasDegreeLE (fun h => solve h x j) (2 ^ c) := by
    change HasDegreeLE
      (fun h => minor h * x j - ∑ l, B j l * ((conjugates c h * B).updateCol l (conjugates c h *ᵥ x)).det) _
    refine HasDegreeLEIn.sub (deg_minor.mul_const (x j)) (HasDegreeLEIn.sum fun l _ => .const_mul (B j l) ?_)
    refine hasDegreeLE_det fun e l' => ?_
    simp only [updateCol_apply]
    split_ifs
    exacts [hasDegreeLE_conjugates_mulVec x e, hasDegreeLE_conjugates_mulVec (B · l') e]
  refine ⟨fun h => P (fun i => solve h (g₀ i)) * minor h, ?_, fun zero => nonzero ?_, fun h hh => ?_⟩
  · rw [add_one_mul]
    exact .mul (deg.comp (g := fun h i => solve h (g₀ i)) fun p => deg_solve (g₀ p.1) p.2) deg_minor
  · have one : minor h₀ = 1 := by simp only [minor, hB, det_one]
    have same (i) : solve h₀ (g₀ i) = g₀ i := by rw [fixes (spans ▸ subset_span ⟨i, rfl⟩), one, one_smul]
    simpa only [same, one, mul_one, Pi.zero_apply] using congrFun zero h₀
  · refine ⟨_, left_ne_zero_of_mul hh, fun x hx => ?_⟩
    have : x - B *ᵥ (conjugates c h₀ *ᵥ x) ∈ span K (Set.range g₀) := by
      rw [spans, cutOut, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hB, one_mulVec, sub_self]
    have := apply_mem_span_image_of_mem_span (solve h) this
    rwa [map_sub, kills, sub_zero, fixes hx, ← Set.range_comp, smul_mem_iff _ (right_ne_zero_of_mul hh)] at this

end
end DegreeFalls
