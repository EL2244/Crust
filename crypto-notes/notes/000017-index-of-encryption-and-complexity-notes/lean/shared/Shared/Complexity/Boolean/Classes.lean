import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Boolean.Simulations
import Shared.Complexity.Boolean.FourierTail

/-! # AC⁰ ⊊ AC⁰[2], and AC⁰[m] ⊆ TC⁰ ⊆ NC¹ ⊆ P/poly -/

noncomputable section

namespace Complexity

open Filter

theorem AC0_subset_AC0Mod (m : ℕ) : AC0 ⊆ AC0Mod m := fun _ ⟨c, d, h⟩ =>
  ⟨c, d, h.mono fun _ h => h.mono_gates fun _ => GateSet.andOr.andOrMod⟩

theorem AC0Mod_subset_TC0 (m : ℕ) : AC0Mod m ⊆ TC0 := by
  rintro L ⟨c, d, h⟩
  refine ⟨c + (c + 3), d * 2, ?_⟩
  filter_upwards [h, eventually_ge_atTop (6 * m + 9)] with n h large
  have one : 1 ≤ n ^ c := Nat.pow_pos (by omega)
  have wires : n + 2 + n ^ c ≤ 3 * n ^ (c + 1) := by rw [Nat.pow_succ]; nlinarith
  have le : (Fintype.card (Fin n) + 2 + n ^ c) * 2 * (m + 1) ≤ n ^ (c + 2) := by
    rw [Fintype.card_fin, Nat.pow_succ n (c + 1)]
    nlinarith
  have fanIn : 4 * n ^ (c + 2) + 5 ≤ n ^ (c + 3) := by
    have : 1 ≤ n ^ (c + 2) := Nat.pow_pos (by omega)
    rw [Nat.pow_succ n (c + 2)]
    generalize n ^ (c + 2) = u at this
    nlinarith
  have size : n ^ c * (2 * n ^ (c + 2) + 3) ≤ n ^ c * n ^ (c + 3) := Nat.mul_le_mul_left _ (by omega)
  exact ((MapInSizeDepth.majority_of_andOrMod h le).mono (size.trans (Nat.pow_add n c _).ge) le_rfl).mono_gates
    fun _ hg => hg.mono (fanIn.trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- For NC¹ the bound on the size follows from that on the depth. -/
theorem mem_NC_one_iff {L : Lang} : L ∈ NC 1 ↔ ∃ c : ℕ, ∀ᶠ n in atTop, InDepth (atLength L n) (c * Nat.log2 n) := by
  refine exists_congr fun c => ⟨fun h => h.mono fun n h => ⟨_, Nat.pow_one _ ▸ h⟩, fun h => ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h pos
  refine h.inSizeDepth.mono ((Nat.sub_le _ _).trans ?_) (by simp)
  rw [Nat.pow_mul']
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) c

theorem TC0_subset_NC_one : TC0 ⊆ NC 1 := by
  rintro L ⟨c, d, h⟩
  refine mem_NC_one_iff.2 ⟨d * (20 * c + 5), ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h large
  have one : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
  refine (h.inDepth_of_majority (k := (n.log2 + 1) * c) ?_).mono ?_
  · rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le c
  · rw [Nat.mul_assoc d]
    exact Nat.mul_le_mul_left d (by nlinarith)

theorem NC_subset_PPoly (k : ℕ) : NC k ⊆ PPoly := fun _ ⟨c, h⟩ => ⟨c, h.mono fun _ h => h.size⟩

/-- The strings with an odd number of ones. -/
def PARITY : Lang := {x | Odd (x.count true)}

theorem atLength_PARITY (n : ℕ) : atLength PARITY n = parityOf :=
  funext fun x => decide_eq_decide.2 (iff_of_eq (congrArg Odd (countOnes_eq_card x)))

theorem PARITY_mem_AC0Mod_two : PARITY ∈ AC0Mod 2 :=
  ⟨0, 1, .of_forall fun n => (inSizeDepth_dvd 2 (fun _ => true) true).congr fun x => by
    rw [atLength_PARITY, parityOf, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, Nat.odd_iff]
    omega⟩

/-- **Parity is not in AC⁰** (Furst, Saxe and Sipser; Ajtai). -/
theorem PARITY_notMem_AC0 : PARITY ∉ AC0 := by
  rintro ⟨c, d, h⟩
  obtain ⟨n₀, h⟩ := eventually_atTop.1 h
  -- The length `2 ^ (u (d + 2))` exceeds every constant multiple of `u ^ (d + 1)`.
  obtain ⟨u, pos, large, big⟩ : ∃ u, 1 ≤ u ∧ n₀ ≤ u ∧ 4 * (10 * ((d + 2) * c + 1)) ^ (d + 1) ≤ u :=
    ⟨1 + n₀ + 4 * (10 * ((d + 2) * c + 1)) ^ (d + 1), by omega, by omega, by omega⟩
  have circuit := h ((2 ^ u) ^ (d + 2)) (large.trans (Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by omega) _)))
  rw [atLength_PARITY] at circuit
  have := (circuit.mono le_rfl d.le_succ).parity_size (t := ((d + 2) * c + 1) * u) (Nat.mul_pos (Nat.succ_pos _) pos) <| by
    rw [Fintype.card_fin, ← Nat.mul_assoc, Nat.mul_pow _ u, ← Nat.mul_assoc, Nat.pow_succ' (n := d + 1)]
    exact Nat.mul_le_mul (big.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_le_pow_iff_right (by omega)] at this
  linarith

theorem AC0_ssubset_AC0Mod_two : AC0 ⊂ AC0Mod 2 :=
  ⟨AC0_subset_AC0Mod 2, fun h => PARITY_notMem_AC0 (h PARITY_mem_AC0Mod_two)⟩

end Complexity
