import UnpinnedLevels.AssumedCount
/-! A ground fold refuses a coin exactly when one of its ground bits is set, and every challenge is the value of some coin that passes. -/
open TowerProofs TowerProofs.HiddenFolds TowerField
namespace RecursiveVerifier
theorem chG_isSome (g : ℕ) (c : HiddenFolds.Cl) : (chG (g + 1) c).isSome ↔ ∀ p < g + 1, bt c p = false := by
  show (ite _ _ _ : Option FF).isSome ↔ _
  split <;> simp_all
theorem chG_onto (y : FF) : ∃ c, chG 16 c = some y := by
  obtain ⟨t, rfl⟩ := iF_sur y
  refine ⟨fun _ => ⟨⟨0, t.1, t.2, t.3⟩, ⟨0, 0, 0, 0⟩⟩, (if_pos fun p hp => ?_).trans rfl⟩
  have : p < 16 := hp
  unfold bt; rw [show p / 64 = 0 by omega]
  exact BitVec.getLsbD_zero
#print axioms chG_isSome
#print axioms chG_onto
end RecursiveVerifier
