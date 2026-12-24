import ShannonKEM.Background.NoiseBits
import ShannonKEM.GeneralForm.Channel
/-! The conditions on a key under which the bounds on the noise weight are proved. -/
noncomputable section
namespace ShannonKEM.Scheme
variable {l : ℕ} {X : Type}

theorem onesAt_eq_mu (e : Table (Fin l) X) (x : X) : onesAt e x = Basic.mu e x := onesAt_eq e x

variable [Fintype X] {K : OverlapBounds} {e : Table (Fin l) X}

/-- Conditions (i) to (iii) of the overlap test. -/
def Passes (K : OverlapBounds) (e : Table (Fin l) X) : Prop :=
  ∑ x, (2 : ℚ) ^ onesAt e x ≤ K.B1 ∧
  (∀ i, Nat.card {x // e i x = 1 ∧ 2 ≤ onesAt e x} ≤ K.B2) ∧
  ∀ i j, i ≠ j → Nat.card {x // e i x = 1 ∧ e j x = 1} ≤ K.B3

/-- The overlap test is these three conditions, and that no multiplicity is above 5. -/
theorem passesOverlapTest_iff_passes :
    Slots.PassesOverlapTest K e ↔ (∀ x, onesAt e x ≤ 5) ∧ Passes K e := by
  simp only [Slots.PassesOverlapTest, Passes, card_filter_eq_card_subtype]
  norm_cast

end ShannonKEM.Scheme
