import EKEX.Sessions.Quantum.Programs

/-! # One weakly measured query

Everything about a query that is damped on the set `S` is expressed by the length of the part of the state that asks `S`. -/

noncomputable section
namespace EKEX.Watching
open Function Matrix Shared.Quantum
variable {A B R : Type} (w : A ⊕ B ↪ R) (H : (A → Bool) → B → Bool) (S : (A → Bool) → Prop) (r : ℝ) (ψ φ : Ket (R → Bool))

open Classical in
/-- The part of `ψ` in which the input of the query lies in `S`. -/
def asking : Ket (R → Bool) := fun z => if S (queryInput w z) then ψ z else 0

theorem asking_sub : asking w S (ψ - φ) = asking w S ψ - asking w S φ :=
  funext fun z => by by_cases h : S (queryInput w z) <;> simp [asking, h]

variable [Fintype R] [DecidableEq R]

theorem normSq_asking_add : normSq (asking w S ψ) + normSq (asking w (fun p => ¬S p) ψ) = normSq ψ := by
  simp only [normSq, ← Finset.sum_add_distrib, asking]
  exact Finset.sum_congr rfl fun z _ => by by_cases h : S (queryInput w z) <;> simp [h]

theorem sq_asking_sub_le : (‖asking w S ψ‖₂ - ‖asking w S φ‖₂) ^ 2 ≤ normSq (asking w S (ψ - φ)) := by
  rw [← norm₂_sq, asking_sub, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm₂_sub_le _ _) 2

variable [Fintype A] [Fintype B]

theorem asking_damped :
    asking w S (dampedQuery w H (damping S r) *ᵥ ψ) = (r : ℂ) • (dampedQuery w H 1 *ᵥ asking w S ψ) :=
  funext fun z => by by_cases h : S (queryInput w z) <;> simp [asking, dampedQuery_mulVec, damping, h]

theorem not_asking_damped {H' : (A → Bool) → B → Bool} (agree : ∀ p, ¬S p → H' p = H p) :
    asking w (fun p => ¬S p) (dampedQuery w H' (damping S r) *ᵥ ψ) = dampedQuery w H 1 *ᵥ asking w (fun p => ¬S p) ψ :=
  funext fun z => by
    by_cases h : S (queryInput w z)
    · simp [asking, dampedQuery_mulVec, h]
    · simp [asking, dampedQuery_mulVec, damping, h, agree _ h]

theorem detection_query : detection (dampedQuery w H (damping S r)) ψ = (1 - r ^ 2) * ‖asking w S ψ‖₂ ^ 2 := by
  rw [detection, ← normSq_asking_add w S ψ, ← normSq_asking_add w S (_ *ᵥ ψ), asking_damped,
    not_asking_damped w H S r ψ fun _ _ => rfl, normSq_smul, norm₂_sq]
  simp only [(isUnitary_dampedQuery_one w H).normSq_mulVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- A damped query to `H'` and a plain query to `H` drive two states apart only as far as both of them ask `S`. -/
theorem query_drift {H' : (A → Bool) → B → Bool} (agree : ∀ p, ¬S p → H' p = H p) (hr : 0 ≤ r) :
    normSq (dampedQuery w H' (damping S r) *ᵥ ψ - dampedQuery w H 1 *ᵥ φ) + detection (dampedQuery w H' (damping S r)) ψ ≤
      normSq (ψ - φ) + 2 * (1 + r) * ‖asking w S ψ‖₂ * ‖asking w S φ‖₂ := by
  have plain := asking_damped w H S 1 φ
  have plain' := not_asking_damped w H S 1 φ (H' := H) fun _ _ => rfl
  rw [damping_one] at plain plain'
  have inside : ‖asking w S (dampedQuery w H' (damping S r) *ᵥ ψ - dampedQuery w H 1 *ᵥ φ)‖₂ ≤
      r * ‖asking w S ψ‖₂ + ‖asking w S φ‖₂ := by
    rw [asking_sub, asking_damped, plain]
    refine (norm₂_sub_le _ _).trans_eq ?_
    simp only [norm₂_smul, (isUnitary_dampedQuery_one w H).norm₂_mulVec, (isUnitary_dampedQuery_one w H').norm₂_mulVec,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, abs_one, one_mul]
  have outside : normSq (asking w (fun p => ¬S p) (dampedQuery w H' (damping S r) *ᵥ ψ - dampedQuery w H 1 *ᵥ φ)) =
      normSq (asking w (fun p => ¬S p) (ψ - φ)) := by
    rw [asking_sub, not_asking_damped w H S r ψ agree, plain', ← mulVec_sub,
      (isUnitary_dampedQuery_one w H).normSq_mulVec, asking_sub]
  have square := pow_le_pow_left₀ (norm₂_nonneg _) inside 2
  rw [norm₂_sq] at square
  rw [detection_query, ← normSq_asking_add w S (ψ - φ), ← normSq_asking_add w S (_ *ᵥ ψ - _), outside]
  linarith [sq_asking_sub_le w S ψ φ]

/-- Changing the strength of the measurement changes an amplitude only as far as both states ask `S`. -/
theorem query_change (r' : ℝ) :
    ‖braket φ (dampedQuery w H (damping S r) *ᵥ ψ) - braket φ (dampedQuery w H (damping S r') *ᵥ ψ)‖ ≤
      |r - r'| * (‖asking w S φ‖₂ * ‖asking w S ψ‖₂) := by
  have : braket φ (dampedQuery w H (damping S r) *ᵥ ψ) - braket φ (dampedQuery w H (damping S r') *ᵥ ψ) =
      (r - r' : ℝ) * braket (asking w S φ) (dampedQuery w H 1 *ᵥ asking w S ψ) := by
    simp only [braket_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : S (queryInput w z)
    · simp [asking, dampedQuery_mulVec, damping, h]; ring
    · simp [asking, dampedQuery_mulVec, damping, h]
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← (isUnitary_dampedQuery_one w H).norm₂_mulVec (asking w S ψ)]
  exact mul_le_mul_of_nonneg_left (norm_braket_le _ _) (abs_nonneg _)

/-- Under a full measurement, the values on `S` do not matter. -/
theorem query_punctured {H' : (A → Bool) → B → Bool} (agree : ∀ p, ¬S p → H' p = H p) :
    dampedQuery w H' (damping S 0) = dampedQuery w H (damping S 0) :=
  ext_ket fun y => funext fun z => by
    rw [dampedQuery_mulVec, dampedQuery_mulVec]
    by_cases h : S (queryInput w z)
    · simp [damping, h]
    · rw [agree _ h]

end EKEX.Watching
