import QuantumIdealCipher.Background.Parts

/-! # Families of vectors

After some measurements, the state of an algorithm is a family of vectors, one for each list of outcomes. The squared
length of a member is the probability of its outcomes. We treat such a family as one long vector. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {ι κ J J' B : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J'] [Fintype B]

/-- The length of a family of vectors. -/
def familyNorm (f : J → Ket ι) : ℝ := ‖fun p : J × ι => f p.1 p.2‖₂

theorem familyNorm_sq (f : J → Ket ι) : familyNorm f ^ 2 = ∑ j, normSq (f j) := by
  rw [familyNorm, norm₂_sq, normSq_eq_sum_fst]

theorem familyNorm_nonneg (f : J → Ket ι) : 0 ≤ familyNorm f := norm₂_nonneg _

theorem familyNorm_congr {f : J → Ket ι} {g : J' → Ket κ} (h : ∑ j, normSq (f j) = ∑ j, normSq (g j)) :
    familyNorm f = familyNorm g := by
  rwa [← sq_eq_sq₀ (familyNorm_nonneg f) (familyNorm_nonneg g), familyNorm_sq, familyNorm_sq]

/-- The triangle inequality. -/
theorem familyNorm_add_le {f g : J → Ket ι} {a b : ℝ} (hf : familyNorm f ≤ a) (hg : familyNorm g ≤ b) :
    familyNorm (fun j => f j + g j) ≤ a + b :=
  (norm₂_add_le _ _).trans (add_le_add hf hg)

theorem familyNorm_sub_le {f g : J → Ket ι} {a b : ℝ} (hf : familyNorm f ≤ a) (hg : familyNorm g ≤ b) :
    familyNorm (fun j => f j - g j) ≤ a + b :=
  (norm₂_sub_le _ _).trans (add_le_add hf hg)

theorem familyNorm_le_mul {f g : J → Ket ι} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, normSq (f j) ≤ c ^ 2 * normSq (g j)) :
    familyNorm f ≤ c * familyNorm g := by
  rw [← sq_le_sq₀ (familyNorm_nonneg f) (mul_nonneg hc (familyNorm_nonneg g)), mul_pow, familyNorm_sq, familyNorm_sq,
    mul_sum]
  exact sum_le_sum fun j _ => h j

theorem familyNorm_mulVec [DecidableEq ι] {U : J → Op ι} (h : ∀ j, IsUnitary (U j)) (f : J → Ket ι) :
    familyNorm (fun j => U j *ᵥ f j) = familyNorm f :=
  familyNorm_congr (sum_congr rfl fun j _ => (h j).normSq_mulVec (f j))

/-- The probabilities of an event in two families of length one differ by at most their distance. -/
theorem abs_sum_outcomeProb_sub_le {f g : J → Ket ι} (hf : familyNorm f = 1) (hg : familyNorm g = 1) (E : ι → Prop) :
    |∑ j, outcomeProb (f j) E - ∑ j, outcomeProb (g j) E| ≤ familyNorm fun j => f j - g j := by
  classical
  have close := abs_outcomeProb_sub_le (isState_iff_norm₂.2 hf) (isState_iff_norm₂.2 hg) fun p => E p.2
  rwa [outcomeProb_eq_sum_fst, outcomeProb_eq_sum_fst] at close

/-! ## Families indexed by lists of outcomes -/

/-- The length of the state after `i` measurements. -/
def normAt (i : ℕ) (f : List B → Ket ι) : ℝ := familyNorm fun outcomes : Fin i → B => f (List.ofFn outcomes)

theorem normAt_nonneg (i : ℕ) (f : List B → Ket ι) : 0 ≤ normAt i f := by
  rw [normAt]
  exact familyNorm_nonneg _

theorem normAt_zero (f : List B → Ket ι) : normAt 0 f = ‖f []‖₂ := by
  rw [normAt, ← sq_eq_sq₀ (familyNorm_nonneg _) (norm₂_nonneg _), familyNorm_sq, norm₂_sq]
  simp

/-- The latest outcome can be set apart, and a last unitary ignored. -/
theorem normAt_succ [DecidableEq ι] {U : Op ι} (hU : IsUnitary U) {i : ℕ} {f : List B → Ket ι}
    {g : B × (Fin i → B) → Ket ι} (h : ∀ j, f (j.1 :: List.ofFn j.2) = U *ᵥ g j) :
    normAt (i + 1) f = familyNorm g := by
  rw [normAt]
  refine familyNorm_congr (Fintype.sum_equiv (Fin.consEquiv fun _ => B).symm _ _ fun outcomes => ?_)
  rw [← hU.normSq_mulVec (g _), ← h, List.ofFn_succ]
  rfl

end QuantumIdealCipher
