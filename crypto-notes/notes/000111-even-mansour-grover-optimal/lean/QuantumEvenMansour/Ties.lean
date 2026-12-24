import QuantumEvenMansour.Ties.Restriction
import QuantumEvenMansour.Ties.Seen

/-! # Ties are rare for good keys

This is Proposition 12.4, in two halves. The part of the state with a tie is bounded by the classical *risk* of a tie for
a random walk on the database (`expect_component_sq_le`, below), and the mean risk over the good keys is O(η / N)
(`expect_risk_le`). -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {m ℓ t w : ℕ} {k : ℕ → X} {u : Fin (m + 2) → X}

/-- Let the event `Q` depend only on the paths `u`, and imply a tie on these paths. Then the part of the state in which it
happens is bounded by the risk. The factor `β` is 1, or N if `Q` also implies that the transcript joins the first path to
the second. -/
theorem expect_component_sq_le {g : Database (Fin ℓ) X → ℝ} (hm : m ≤ 2) (few : Few X t) (injective : Injective u)
    (bounded : ∀ I, g I ≠ 0 → Bounded t I) (used : ℕ → Prop) (x : Bool × X) (τ : Table X) {β : ℝ} (hβ : 0 ≤ β)
    (Q : Layers ℓ X → Database (Fin ℓ) X → Prop)
    (depends : ∀ H H' I, (∀ a, path H (u a) = path H' (u a)) → Q H I → Q H' I)
    (tie : ∀ H I, Q H I → β ≤ weight τ (closing k (bundle u H)) ∧
      Tie (length m ℓ) w used (unroll I τ) (unrollKeys ℓ k) x (bundle u H ∘ place m ℓ)) :
    β * 𝔼 H : Layers ℓ X, component k Q g H ^ 2 ≤ walkFactor ℓ * ∑ I, g I ^ 2 * risk m w used k x τ I := by
  have same (H : Layers ℓ X) (I) : (∃ H', bundle u H' = bundle u H ∧ Q H' I) ↔ Q H I :=
    ⟨fun ⟨H', h, hQ⟩ => depends H' H I (fun a => funext fun i => congrFun h (a, i)) hQ, fun h => ⟨H, rfl, h⟩⟩
  have walks := expect_expand_bundle_le hm few injective k (fun z I => ind (∃ H, bundle u H = z ∧ Q H I) * g I)
    fun _ I h => bounded I (right_ne_zero_of_mul h)
  simp only [same] at walks
  refine (mul_le_mul_of_nonneg_left walks hβ).trans ?_
  rw [mul_left_comm, expect_sum_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun I _ => ?_) (Nat.cast_nonneg _)
  rw [risk, mass, mul_expect, mul_expect]
  refine expect_le_expect fun z _ => ?_
  by_cases h : ∃ H, bundle u H = z ∧ Q H I
  · rw [ind_pos h]
    obtain ⟨H, rfl, hQ⟩ := h
    rw [ind_pos (tie H I hQ).2, one_mul, one_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (tie H I hQ).1 (bundleWeight_nonneg _ _ _)).trans (bundleWeight_le k I τ _)) (sq_nonneg _)
  · rw [ind_neg h, zero_mul, zero_pow two_ne_zero, zero_mul, mul_zero]
    positivity

variable {U : Finset X} {H : Layers ℓ X} {I : Database (Fin ℓ) X}

/-- A round that has seen the paths gives a recorded point on the line. -/
theorem recorded_of_seen (covers : ∀ a ∈ U, ∃ i, u i = a) (τ : Table X) {c : Fin ℓ} (h : c ∈ seen k U H I) :
    ∃ i : Fin (m + 2), Recorded (unroll I τ (index ℓ i c))
      (false, (link (unrollKeys ℓ k) (bundle u H ∘ place m ℓ) (index ℓ i c)).1) := by
  obtain ⟨a, ha, hit⟩ := mem_seen.1 h
  obtain ⟨i, rfl⟩ := covers a ha
  exact ⟨i, by rw [unroll_index, link_index]; exact hit⟩

omit [Fintype X] [DecidableEq X] in
/-- A point on the paths is on the line. -/
theorem on_line (covers : ∀ a ∈ U, ∃ i, u i = a) {x : Point (Fin ℓ) X} (h : ∃ a ∈ U, Passes k (path H a) x) :
    ∃ i : Fin (m + 2), side x.2.1 (link (unrollKeys ℓ k) (bundle u H ∘ place m ℓ) (index ℓ i x.1)) = x.2.2 := by
  obtain ⟨a, ha, passes⟩ := h
  obtain ⟨i, rfl⟩ := covers a ha
  exact ⟨i, by rw [link_index]; exact passes⟩

end QuantumEvenMansour.Ties
