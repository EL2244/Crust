import LpnToLwe.Circuits.Frames
import LpnToLwe.Garbling.Garble

/-!
# Garbling all gates alike

When all gates use samples of the same shared instance, the error of the garbled circuit depends only on which sets of
checks fail, and on how often.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {Q S h j : ℕ} {ι Y In O : Type} {gs : List (Gate Y)} {ε η : ℝ} {γ : ℕ∞}

/-- Checks fail only at the active gates. -/
theorem card_failures_le (gs : List (Gate Y)) (y : Y) : (failures gs y).card ≤ activeCount gs y := by
  rw [failures, ← Multiset.countP_eq_card_filter, Multiset.coe_countP, List.countP_map]
  exact List.countP_mono_left (by simp +contextual [Gate.Active])

theorem card_le_of_mem_failures (fits : ∀ g ∈ gs, g.Fits h j) (y : Y) : ∀ F ∈ failures gs y, #F ≤ j := by
  intro F hF
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_of_mem_filter hF)
  exact (fits g hg).2 y

namespace SharedInstance
variable (I : SharedInstance Q ι)

/-- The total error of some gates, with the given sets of failing checks. -/
def errors (fails : Multiset (Finset ℕ)) : Law (ι → ZMod Q) := (fails.map fun F => I.error (I.paired F)).sum

theorem errors_cons (F : Finset ℕ) (Fs : Multiset (Finset ℕ)) :
    I.errors (F ::ₘ Fs) = I.error (I.paired F) + I.errors Fs := by
  simp only [errors, Multiset.map_cons, Multiset.sum_cons]

theorem errors_failures (gs : List (Gate Y)) (y : Y) :
    I.errors (failures gs y) = (gs.map fun g => I.error (I.paired (g.fails y))).sum := by
  have none : I.error ∅ = 0 := by simp [error, zero_law]
  induction gs with
  | nil => rfl
  | cons g gs ih => rcases (g.fails y).eq_empty_or_nonempty with h | h <;> simp [← ih, errors, failures, h, none]

/-- The noise levels of the gates add up. -/
theorem noiseLevel_errors (noise : ∀ F, #F ≤ j → NoiseLevel η (I.error F)) (Fs : Multiset (Finset ℕ))
    (order : ∀ F ∈ Fs, #F ≤ j) : NoiseLevel (Fs.card * η) (I.errors Fs) := by
  induction Fs using Multiset.induction_on with
  | empty => exact NoiseLevel.zero.mono (by simp)
  | cons F Fs ih =>
    rw [Multiset.forall_mem_cons] at order
    rw [errors_cons]
    exact ((noise _ ((I.card_paired_le F).trans order.1)).add (ih order.2)).mono
      (by rw [Multiset.card_cons]; push_cast; linarith)

/-- Construction 8.5 with the same instance for every gate. -/
theorem garble [NeZero Q] [Fintype ι] [Fintype In] [Fintype O] {pub : Set (Y → F2)} {wire : In → Y → Prop}
    (circuit : IsCircuit pub (forms (ZMod Q) (Set.range wire)) gs) {out : O → Y → ZMod Q}
    (hout : ∀ o, out o ∈ extend (forms (ZMod Q) (Set.range wire)) gs)
    (fits : ∀ g ∈ gs, g.Fits (Fintype.card I.Share) j) (secure : I.Secure j S ε)
    (light : ∀ F, #F ≤ j → ∀ p ∈ I.law.support, weight (∑ i ∈ F, (p.2 i).1) ≤ γ) :
    ∃ G : Garbling Q ι S (gs.length * ε) pub wire out, Fintype.card G.Col = gs.length * (1 + Fintype.card I.Col) ∧
      (∀ y, G.coins.map (G.error · y) = I.errors (failures gs y)) ∧
      ∀ y, ∀ ω ∈ G.coins.support, weight (G.secret ω y) ≤ activeCount gs y * (1 + γ) := by
  rw [show gs.length * ε = (gs.map fun _ => ε).sum by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]]
  obtain ⟨G, columns, error, sparse⟩ := LpnToLwe.garble circuit hout (fun _ => I) (fun _ => ε) (fun _ => γ)
    fun g hg => ⟨j, fits g hg, secure, light⟩
  refine ⟨G, by rw [columns, List.map_const', List.sum_replicate, smul_eq_mul],
    fun y => (error y).trans (I.errors_failures gs y).symm, fun y ω hω => (sparse y ω hω).trans_eq ?_⟩
  simp [List.sum_map_ite, activeCount, List.countP_eq_length_filter, mul_add]

end SharedInstance
end LpnToLwe
