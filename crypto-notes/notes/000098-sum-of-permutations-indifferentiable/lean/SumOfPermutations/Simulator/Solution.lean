import SumOfPermutations.Simulator.Equations

/-! # The solution of the simulator's system gives the weights, and the only ones -/

noncomputable section
namespace SumOfPermutations
variable {Γ : Graph} {α : Γ.V → ℝ} {h : Γ.Z → ℝ}

theorem Table.Weights.eq_one {T : Table Γ} (hw : T.Weights α h) (empty : T = ∅) : α = (fun _ => 1) ∧ h = fun _ => 1 := by
  subst empty
  exact ⟨funext fun v => by simpa [Table.θ, Table.used, sub_eq_zero] using hw.α_near v,
    funext fun z => by simpa [Table.θ, sub_eq_zero] using hw.h_near z⟩

namespace Sim.Sparse
open Poly
variable {T : List (Entry Γ)} {s : Unknown Γ → ℝ} (hT : Sparse T)
include hT

theorem weights_of_solves (hs : Solves (rule T) s) : (table T).Weights (αOf T s) (hOf T s) := by
  have scaled (i : Unknown Γ) := abs_le.1 ((abs_mul (table T).θ (s i)).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (hs.abs_le i)).trans_eq (abs_of_nonneg (table T).θ_nonneg)))
  refine ⟨fun v hv => ite_eq_left (isUsed_iff.2 hv), fun v hv => ?_, fun z => ?_, fun z => ?_, fun v hv => ?_⟩
  · rw [αOf, ite_eq_right (mt isUsed_iff.1 hv), abs_le]
    constructor <;> linarith [(scaled (.inl v)).1, (scaled (.inl v)).2]
  · rw [hOf, abs_le]
    constructor <;> linarith [(scaled (.inr z)).1, (scaled (.inr z)).2]
  · have := hT.color_equation (s := s) z
    rw [hs.eq, sub_self, mul_zero] at this
    exact sub_eq_zero.1 this.symm
  · have := hT.vertex_equation (s := s) v
    rw [hs.eq, sub_self, mul_zero] at this
    have zero := (mul_eq_zero.1 this.symm).resolve_left (by linarith [d_div_N_near hT.L_ge])
    have unused : αOf T s v = 1 - 5 * (table T).θ * s (.inl v) := ite_eq_right (mt isUsed_iff.1 hv)
    linarith

/-- Conversely, all weights come from a solution. -/
theorem exists_solves_of_weights (pos : 0 < (table T).θ) (hw : (table T).Weights α h) :
    ∃ s, Solves (rule T) s ∧ αOf T s = α ∧ hOf T s = h := by
  obtain ⟨s, sv, sz⟩ : ∃ s : Unknown Γ → ℝ, (∀ v, s (.inl v) = if isUsed T v then 0 else (1 - α v) / (5 * (table T).θ)) ∧
      ∀ z, s (.inr z) = (h z - 1) / (2.5 * (table T).θ) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have five : 0 < 5 * (table T).θ := by linarith
  have half : 0 < 2.5 * (table T).θ := by linarith
  have hα : αOf T s = α := funext fun v => by
    rw [αOf, sv]
    split_ifs with hv
    · exact (hw.α_used v (isUsed_iff.1 hv)).symm
    · rw [mul_div_cancel₀ _ five.ne', sub_sub_cancel]
  have hh : hOf T s = h := funext fun z => by rw [hOf, sz, mul_div_cancel₀ _ half.ne', add_sub_cancel]
  refine ⟨s, ⟨?_, ?_⟩, hα, hh⟩ <;> rintro (v | z)
  · rw [sv]
    split_ifs with hv
    · simp
    · rw [abs_div, abs_of_pos five, div_le_one five, abs_sub_comm]
      exact hw.α_near v (mt isUsed_iff.2 hv)
  · rw [sz, abs_div, abs_of_pos half, div_le_one half]
    exact hw.h_near z
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ((hT.vertex_equation v).trans (mul_eq_zero_of_right _ ?_))).resolve_left five.ne')
    rw [hα, hh, sv]
    split_ifs with hv
    · simp [hw.α_used v (isUsed_iff.1 hv)]
    · rw [mul_div_cancel₀ _ five.ne']
      linarith [hw.α_eq v (mt isUsed_iff.2 hv)]
  · refine (sub_eq_zero.1 ((mul_eq_zero.1 ((hT.color_equation z).trans ?_)).resolve_left half.ne')).symm
    rw [hα, hh, hw.h_eq, sub_self]

theorem eq_of_weights (hs : Solves (rule T) s) (hw : (table T).Weights α h) : α = αOf T s ∧ h = hOf T s := by
  obtain empty | nonempty := (table T).eq_empty_or_nonempty
  · obtain ⟨hα, hh⟩ := (hT.weights_of_solves hs).eq_one empty
    rw [hα, hh]
    exact hw.eq_one empty
  · obtain ⟨s', hs', rfl, rfl⟩ := hT.exists_solves_of_weights (div_pos (Nat.cast_pos.2 nonempty.card_pos) Γ.L_pos) hw
    rw [(existsUnique_solves hT.load_rule).unique hs hs']
    exact ⟨rfl, rfl⟩

/-- The weights of the table are given by the solution of the simulator's system. -/
theorem exists_solves : ∃ s, Solves (rule T) s ∧ (table T).α = αOf T s ∧ (table T).h = hOf T s :=
  (existsUnique_solves hT.load_rule).exists.imp fun s hs => ⟨hs, hT.eq_of_weights hs
    (Classical.epsilon_spec (p := fun w : _ × _ => (table T).Weights w.1 w.2) ⟨(αOf T s, hOf T s), hT.weights_of_solves hs⟩)⟩

end Sim.Sparse
end SumOfPermutations
