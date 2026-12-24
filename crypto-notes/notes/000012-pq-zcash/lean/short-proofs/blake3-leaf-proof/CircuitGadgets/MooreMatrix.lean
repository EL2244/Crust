import CircuitGadgets.DumpedGadgets
set_option Elab.async false
namespace Moore
open TowerField GadgetData
def mo (j i : Nat) : K := (moore.getD j []).getD i 0#64
def st (j : Nat) : Prop := ∀ i, i < 64 → kmul (mo (j+1) i) (mo (j+1) i) = mo j i
instance (j) : Decidable (st j) := by unfold st; infer_instance
theorem m0 : ∀ i, i < 64 → mo 0 i = BitVec.twoPow 64 i := by decide +kernel
theorem s0 : ∀ j, j < 7 → st (0+j) := by decide +kernel
theorem s1 : ∀ j, j < 7 → st (7+j) := by decide +kernel
theorem s2 : ∀ j, j < 7 → st (14+j) := by decide +kernel
theorem s3 : ∀ j, j < 7 → st (21+j) := by decide +kernel
theorem s4 : ∀ j, j < 7 → st (28+j) := by decide +kernel
theorem s5 : ∀ j, j < 7 → st (35+j) := by decide +kernel
theorem s6 : ∀ j, j < 7 → st (42+j) := by decide +kernel
theorem s7 : ∀ j, j < 7 → st (49+j) := by decide +kernel
theorem s8 : ∀ j, j < 7 → st (56+j) := by decide +kernel
theorem step (j) (h : j < 63) : st j := by
  have : (∃ k, k < 7 ∧ j = 0+k) ∨ (∃ k, k < 7 ∧ j = 7+k) ∨ (∃ k, k < 7 ∧ j = 14+k) ∨ (∃ k, k < 7 ∧ j = 21+k) ∨ (∃ k, k < 7 ∧ j = 28+k) ∨ (∃ k, k < 7 ∧ j = 35+k) ∨ (∃ k, k < 7 ∧ j = 42+k) ∨ (∃ k, k < 7 ∧ j = 49+k) ∨ (∃ k, k < 7 ∧ j = 56+k) := by revert j; decide
  rcases this with ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩ | ⟨k, a, rfl⟩
  · exact s0 k a
  · exact s1 k a
  · exact s2 k a
  · exact s3 k a
  · exact s4 k a
  · exact s5 k a
  · exact s6 k a
  · exact s7 k a
  · exact s8 k a
/-- mo j i raised to the power 2^j equals X^i -/
theorem moore_ok (j) (h : j < 64) (i) (hi : i < 64) : ksq j (mo j i) = BitVec.twoPow 64 i := by
  induction j with
  | zero => exact m0 i hi
  | succ j ih => rw [ksq, step j (by omega) i hi, ih (by omega)]
end Moore
