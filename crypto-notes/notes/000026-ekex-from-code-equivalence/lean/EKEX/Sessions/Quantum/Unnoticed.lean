import EKEX.Sessions.Quantum.OneQuery
import Shared.Probability.Basic

/-! # Watching inputs that Eve cannot guess

Let `S x` be a random set that contains any given input with probability at most `κ`, and let `H' x` differ from `H` only
there. We compare the circuit with the oracle `H' x`, weakly measured on `S x`, with the plain circuit with the oracle `H`,
which knows nothing about `x`. There are two bounds on the probability of a detection. A strong measurement stops Grover's
search from building up an amplitude. A weak one seldom detects whatever has been built up. -/

noncomputable section
namespace EKEX.Watching
open Function Matrix Shared.Quantum
variable {X R : Type} [Fintype R] [DecidableEq R] {μ : Law X} {κ r : ℝ}

theorem ex_asking_le {A B : Type} {S : X → (A → Bool) → Prop} (rare : ∀ p, μ.pr (S · p) ≤ κ) (w : A ⊕ B ↪ R)
    {φ : Ket (R → Bool)} (state : IsState φ) : (μ.ex fun x => ‖asking w (S x) φ‖₂ ^ 2) ≤ κ := by
  classical
  rw [← mul_one κ, ← state.normSq_eq]
  simp only [norm₂_sq, normSq, Law.ex_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => le_trans ?_ (mul_le_mul_of_nonneg_right (rare (queryInput w z)) (by positivity))
  rw [Law.pr_eq, ← Law.ex_mul_const]
  exact Law.ex_mono _ fun x => by by_cases h : S x (queryInput w z) <;> simp [asking, h]

namespace Program
variable {G : GateSet} {a q g : ℕ} {U : Hash → (Block → ℝ) → Op (R → Bool)} (h : Program G a U q g)
  {S : X → Block → Prop} (rare : ∀ p, μ.pr (S · p) ≤ κ) {H : Hash} {H' : X → Hash} (agree : ∀ x p, ¬S x p → H' x p = H p)
  (r0 : 0 ≤ r) (r1 : r ≤ 1)
include h rare agree r0 r1

/-- The bound for a strong measurement: the chance of a detection grows only linearly with the number of queries. -/
theorem strong_watch (ψ : X → Ket (R → Bool)) {φ : Ket (R → Bool)} (state : IsState φ) :
    (1 - r) * (2 * (μ.ex fun x => normSq (U (H' x) (damping (S x) r) *ᵥ ψ x - U H 1 *ᵥ φ)) +
        μ.ex fun x => detection (U (H' x) (damping (S x) r)) (ψ x)) ≤
      (1 - r) * (2 * μ.ex fun x => normSq (ψ x - φ)) + 4 * (1 + r) * (q * κ) := by
  induction h generalizing ψ φ with
  | gates h =>
    have u := h.isUnitary (invertible G).unitary
    simp [← mulVec_sub, u.normSq_mulVec, detection_unitary u]
  | query w =>
    rw [Nat.cast_one, one_mul]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ex_asking_le rare w state) (by linarith)))
    simp only [← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    have drift := mul_le_mul_of_nonneg_left (query_drift w H (S x) r (ψ x) φ (agree x) r0) (sub_nonneg.2 r1)
    rw [detection_query] at drift ⊢
    linarith [mul_nonneg (by linarith : 0 ≤ 1 + r) (sq_nonneg ((1 - r) * ‖asking w (S x) (ψ x)‖₂ - 2 * ‖asking w (S x) φ‖₂))]
  | @andThen U V _ _ _ _ hU _ before after =>
    have before := before ψ state
    have after := after (fun x => U (H' x) (damping (S x) r) *ᵥ ψ x) ((hU.isUnitary H).isState_mulVec state)
    simp only [detection_mul, Law.ex_add, ← mulVec_mulVec, Nat.cast_add]
    linarith

/-- The bound for a weak measurement, with the distance between the states that the induction needs. -/
theorem weak_watch (ψ : X → Ket (R → Bool)) {φ : Ket (R → Bool)} (state : IsState φ) {d : ℝ} (pos : 0 < d)
    (near : (μ.ex fun x => normSq (ψ x - φ)) ≤ κ * d ^ 2) :
    (μ.ex fun x => normSq (U (H' x) (damping (S x) r) *ᵥ ψ x - U H 1 *ᵥ φ)) ≤ κ * (d + 2 * q) ^ 2 ∧
    (μ.ex fun x => detection (U (H' x) (damping (S x) r)) (ψ x)) ≤ (1 - r ^ 2) * (κ * (((d + 2 * q) ^ 3 - d ^ 3) / 6)) := by
  induction h generalizing ψ φ d with
  | gates h =>
    have u := h.isUnitary (invertible G).unitary
    simpa [← mulVec_sub, u.normSq_mulVec, detection_unitary u] using near
  | query w =>
    have plain := ex_asking_le rare w state
    have κ0 : 0 ≤ κ := (Law.pr_nonneg _ _).trans (rare default)
    have asks : (μ.ex fun x => ‖asking w (S x) (ψ x)‖₂ ^ 2) ≤ κ * (d + 1) ^ 2 := by
      have : d * (μ.ex fun x => ‖asking w (S x) (ψ x)‖₂ ^ 2) ≤
          (d + 1) * (μ.ex fun x => normSq (ψ x - φ)) + d * (d + 1) * μ.ex fun x => ‖asking w (S x) φ‖₂ ^ 2 := by
        simp only [← Law.ex_const_mul, ← Law.ex_add]
        refine Law.ex_mono _ fun x => ?_
        have part := (sq_asking_sub_le w (S x) (ψ x) φ).trans
          ((le_add_of_nonneg_right (normSq_nonneg _)).trans_eq (normSq_asking_add w (S x) _))
        linarith [mul_le_mul_of_nonneg_left part (by linarith : 0 ≤ d + 1),
          sq_nonneg (‖asking w (S x) (ψ x)‖₂ - (d + 1) * ‖asking w (S x) φ‖₂)]
      refine le_of_mul_le_mul_left ?_ pos
      linarith [mul_le_mul_of_nonneg_left near (by linarith : 0 ≤ d + 1),
        mul_le_mul_of_nonneg_left plain (by positivity : 0 ≤ d * (d + 1))]
    have weak : 0 ≤ 1 - r ^ 2 := sub_nonneg.2 (pow_le_one₀ r0 r1)
    rw [Nat.cast_one]
    constructor
    · have : (d + 1) * (μ.ex fun x => normSq (dampedQuery w (H' x) (damping (S x) r) *ᵥ ψ x - dampedQuery w H 1 *ᵥ φ)) ≤
          (d + 1) * (μ.ex fun x => normSq (ψ x - φ)) + 2 * (μ.ex fun x => ‖asking w (S x) (ψ x)‖₂ ^ 2) +
            2 * (d + 1) ^ 2 * μ.ex fun x => ‖asking w (S x) φ‖₂ ^ 2 := by
        simp only [← Law.ex_const_mul, ← Law.ex_add]
        refine Law.ex_mono _ fun x => ?_
        have drift := query_drift w H (S x) r (ψ x) φ (agree x) r0
        rw [detection_query] at drift
        have step : normSq (dampedQuery w (H' x) (damping (S x) r) *ᵥ ψ x - dampedQuery w H 1 *ᵥ φ) ≤
            normSq (ψ x - φ) + 4 * (‖asking w (S x) (ψ x)‖₂ * ‖asking w (S x) φ‖₂) := by
          linarith only [drift, mul_nonneg weak (sq_nonneg ‖asking w (S x) (ψ x)‖₂), mul_nonneg (sub_nonneg.2 r1)
            (mul_nonneg (norm₂_nonneg (asking w (S x) (ψ x))) (norm₂_nonneg (asking w (S x) φ)))]
        linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ d + 1),
          sq_nonneg (‖asking w (S x) (ψ x)‖₂ - (d + 1) * ‖asking w (S x) φ‖₂)]
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < d + 1)
      linarith [mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ d + 1),
        mul_le_mul_of_nonneg_left plain (sq_nonneg (d + 1))]
    · simp only [detection_query, Law.ex_const_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) weak
  | @andThen U V q _ _ _ hU _ before after =>
    have before := before ψ state pos near
    have after := after (fun x => U (H' x) (damping (S x) r) *ᵥ ψ x) ((hU.isUnitary H).isState_mulVec state)
      (by positivity : 0 < d + 2 * q) before.1
    simp only [detection_mul, Law.ex_add, ← mulVec_mulVec, Nat.cast_add]
    exact ⟨by linarith [after.1], by linarith [before.2, after.2]⟩

/-- Both bounds, for a common starting state. -/
theorem ex_detection_le {φ : Ket (R → Bool)} (state : IsState φ) :
    (1 - r) * (μ.ex fun x => detection (U (H' x) (damping (S x) r)) φ) ≤ 4 * (1 + r) * (q * κ) ∧
    (μ.ex fun x => detection (U (H' x) (damping (S x) r)) φ) ≤ (1 - r ^ 2) * (κ * (((1 + 2 * q) ^ 3 - 1 ^ 3) / 6)) := by
  have κ0 : 0 ≤ κ := (Law.pr_nonneg _ _).trans (rare default)
  refine ⟨?_, (h.weak_watch rare agree r0 r1 (fun _ => φ) state one_pos (by simpa using κ0)).2⟩
  have := h.strong_watch rare agree r0 r1 (fun _ => φ) state
  rw [sub_self, normSq_zero, Law.ex_const] at this
  linarith [mul_nonneg (sub_nonneg.2 r1)
    (μ.ex_nonneg _ fun x => normSq_nonneg (U (H' x) (damping (S x) r) *ᵥ φ - U H 1 *ᵥ φ))]

end Program
end EKEX.Watching
