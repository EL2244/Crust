import EKEX.Run.Parameters
import EKEX.DirectProduct.Verdicts
import EKEX.DirectProduct.Threshold

/-! # How often each verdict occurs in eKEX -/

namespace EKEX

theorem eKEX_missed : eKEX.missed ≤ 0.0039 := by
  have general (P : Parameters) (h₁ : P.ℓ₁ = 1186) (h₂ : P.ℓ₂ = 12) (hν : P.samples = 117696) (hθ : P.threshold = 1082502)
      (room : 1198 ≤ P.n P.last) : P.missed ≤ 0.0039 := by
    suffices ∀ ν, ν = 117696 → ((((noise 37 (P.n P.last) P.ℓ₁ P.ℓ₂).map fun e => lee ((∑ i, e i) / 2)).iid (Fin ν)).pr
      fun y => P.threshold < ∑ i, y i) ≤ 0.0039 from this _ hν
    rintro _ rfl
    rw [h₁, h₂, hθ]; exact missed_le room
  exact general _ rfl rfl rfl rfl (by decide +kernel)

theorem eKEX_falseAlarm : eKEX.falseAlarm ≤ 0.00165 := by
  have general (P : Parameters) (hν : P.samples = 117696) (hθ : P.threshold = 1082502) : P.falseAlarm ≤ 0.00165 := by
    suffices ∀ ν, ν = 117696 → (((law (lee (p := 37))).iid (Fin ν)).pr fun y => ∑ i, y i ≤ P.threshold) ≤ 0.00165 from this _ hν
    rintro _ rfl
    rw [hθ]; exact false_alarm_le
  exact general _ rfl rfl

theorem eKEX_hasNumbers (swap : Bool) : (eKEX_valid.model swap).HasNumbers := by
  have general {P : Parameters} (valid : P.Valid) : (valid.model swap).verdicts = P.verdicts ∧ (valid.model swap).Impartial ∧ 0 ≤ P.missed :=
    have same := P.planLaw_verdict valid.rounds
    ⟨same false, fun a => (same a).trans (same false).symm, Law.pr_nonneg _ _⟩
  obtain ⟨same, impartial, nonneg⟩ := general eKEX_valid
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, impartial, ?_, ?_, ?_, ?_⟩ <;>
    rw [same] <;> linarith [eKEX_missed, eKEX_falseAlarm, eKEX.hidden_add_exposed, eKEX.exposed_le, eKEX.disagreeing_le]

end EKEX
