import NoQuantumKEM.Background.Tests
import NoQuantumKEM.Walk.Spectral

/-!
# Few blocks are dangerous for a key that works with a margin

This is Lemma 7.3 of the paper. Let `ψ` be an eigenvector of `V G` whose eigenvalue clears the threshold by `ξ`. If much
of `ψ` fails to work for another oracle `G'`, then `V G'` and `V G` act very differently on `ψ`. By the hybrid argument,
the test must then put a large query weight on the points where the oracles differ. It can do so on only a few blocks.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum

variable {X Y W : Register} [AddCommGroup Y] {V : (X → Y) → Op W} {n J : ℕ}

/-- If `ψ` is nearly an eigenvector, with an eigenvalue well above the threshold, then little of it fails to work. -/
theorem sq_mul_failing_le {V : Op W} (hV : V.IsHermitian) {t ξ a : ℝ} (hξ : 0 ≤ ξ) (margin : t + ξ ≤ a) (ψ : Ket W) :
    ξ ^ 2 * expectation (1 - working t V) (ketbra ψ ψ) ≤ normSq (a • ψ - V *ᵥ ψ) := by
  have shifted : a • ψ - V *ᵥ ψ = cfc (a - ·) V *ᵥ ψ := by
    rw [hV.cfc_sub, hV.cfc_const, hV.cfc_id, sub_mulVec, smul_mulVec, one_mulVec]
  rw [shifted, normSq_eq_re, braket_mulVec_left, mulVec_mulVec, ← expectation_ketbra, ← expectation_smul_left]
  refine expectation_mono_left ?_ (posSemidef_ketbra ψ)
  -- Both operators are functions of `V`, so it is enough to compare them on each eigenvalue.
  rw [(isHermitian_cfc V _).eq, working, ← hV.cfc_mul, ← hV.cfc_one, ← hV.cfc_sub, ← hV.cfc_const_mul, ← hV.cfc_sub]
  refine hV.posSemidef_cfc fun i => ?_
  split_ifs with works
  · simpa using mul_self_nonneg (a - hV.eigenvalues i)
  · linarith [mul_self_le_mul_self hξ (show ξ ≤ a - hV.eigenvalues i by linarith [not_le.1 works])]

/-- The hybrid argument, applied to the reflection `1 - 2 P` of the test, bounds the change of `V G *ᵥ ψ`. -/
theorem IsTest.exists_weights (h : IsTest V n) {ψ : Ket W} (hψ : IsState ψ) (G : X → Y) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x ≤ 2 * n ∧
      ∀ G', normSq (V G *ᵥ ψ - V G' *ᵥ ψ) ≤ 2 * n * changedWeight w G G' := by
  obtain ⟨T, input, P, hinput, -, reflection, operator⟩ := h.exists_reflection
  obtain ⟨w, weights, close⟩ := exists_weights_on_input reflection (hinput.isState_mulVec hψ)
  refine ⟨w G, weights.nonneg G, by exact_mod_cast weights.sum_le G, fun G' => ?_⟩
  have clean (H : X → Y) : inputᴴ *ᵥ flipSign (P H) *ᵥ input *ᵥ ψ = ψ - (2 : ℂ) • V H *ᵥ ψ := by
    rw [flipSign_mulVec, mulVec_sub, mulVec_smul, operator]
    simp only [mulVec_mulVec, hinput.conjTranspose_mul, one_mulVec, Matrix.mul_assoc]
  have shorter (χ : Ket T) : ‖inputᴴ *ᵥ χ‖₂ ≤ ‖χ‖₂ := by
    rw [← hinput.norm₂_mulVec, mulVec_mulVec]
    exact norm₂_projection_mulVec_le (isProjection_mul_conjTranspose hinput) χ
  have change := (shorter _).trans (close G G')
  rw [mulVec_sub, clean, clean, sub_sub_sub_cancel_left, ← smul_sub, norm₂_smul, norm₂_sub_comm,
    norm₂_eq_sqrt] at change
  refine (Real.sqrt_le_sqrt_iff (mul_nonneg (by positivity) (changedWeight_nonneg (weights.nonneg G) G G'))).1 ?_
  simp only [hybridBound, Complex.norm_ofNat, Nat.cast_mul, Nat.cast_ofNat] at change
  exact le_of_mul_le_mul_left change two_pos

/-- **Lemma 7.3.** Each `G' j` differs from `G` only on block `j`. The probabilities that these changes break an
eigenvector with the margin `ξ` add up to at most `4 n² / ξ²`. -/
theorem IsTest.stable_eigenvector (h : IsTest V n) {t ξ a : ℝ} (hξ : 0 < ξ) (block : X → Fin J) {G : X → Y}
    {G' : Fin J → X → Y} (same : ∀ j x, block x ≠ j → G x = G' j x) {ψ : Ket W} (hψ : IsState ψ)
    (eigenvector : V G *ᵥ ψ = a • ψ) (margin : t + ξ ≤ a) :
    ∑ j, expectation (1 - working t (V (G' j))) (ketbra ψ ψ) ≤ 4 * n ^ 2 / ξ ^ 2 := by
  obtain ⟨w, nonneg, total, change⟩ := h.exists_weights hψ G
  rw [le_div_iff₀' (by positivity), mul_sum]
  calc _ ≤ ∑ j, normSq (V G *ᵥ ψ - V (G' j) *ᵥ ψ) :=
        sum_le_sum fun j _ => eigenvector ▸ sq_mul_failing_le (h.isEffect _).posSemidef.1 hξ.le margin ψ
    _ ≤ ∑ j, 2 * n * ∑ x ∈ univ.filter (block · = j), w x :=
        sum_le_sum fun j _ => (change _).trans <| mul_le_mul_of_nonneg_left
          (changedWeight_le_sum nonneg fun x outside => same j x (by simpa using outside)) (by positivity)
    _ = 2 * n * ∑ x, w x := by rw [← mul_sum, sum_fiberwise]
    _ ≤ 2 * n * (2 * n) := by gcongr
    _ = _ := by ring

/-- **Lemma 7.3**, summed over the eigenvectors. -/
theorem IsTest.stable (h : IsTest V n) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (block : X → Fin J) {G : X → Y}
    {G' : Fin J → X → Y} (same : ∀ j x, block x ≠ j → G x = G' j x) :
    ∑ j, expectation (1 - working t (V (G' j))) (working (t + ξ) (V G)) ≤
      4 * n ^ 2 / ξ ^ 2 * workingDim (t + ξ) (V G) := by
  have hV : (V G).IsHermitian := (h.isEffect G).posSemidef.1
  have expand : working (t + ξ) (V G) = ∑ i, (if t + ξ ≤ hV.eigenvalues i then 1 else 0 : ℝ) •
      ketbra (hV.eigenvectorsᵀ i) (hV.eigenvectorsᵀ i) := (hV.isDiagonalization_cfc _).eq_sum
  rw [workingDim_eq hV, expand, mul_sum]
  simp only [expectation_sum_right, expectation_smul_right]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split_ifs with margin
  · simpa only [one_mul, mul_one] using
      h.stable_eigenvector hξ block same (isState_eigenvector hV i) (hV.mulVec_eigenvectors i) margin
  · simp

end NoQuantumKEM
