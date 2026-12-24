import RigidMatrices.Halving.Reduction
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the constants of a round

A batch costs `C k` equations for its claims, so the batches are made large compared with `C`. The rest costs
polylog(`k`) for each old equation, so `k` is then made large compared with that. This is the arithmetic of the paper's
lemma "Cost criterion".
-/

namespace RigidMatrices.Round

/-- With `W / g + 1` batches, and programs of `D ν + 1` inputs and `(2 D + 2) W` steps, everything fits. The system has
to be `L` times as long as its list of equations, and `(κ + 2) ^ e` is the factor polylog(`k`). -/
structure Room (L C D g e κ ν W V W' V' : ℕ) : Prop where
  pos : 0 < W
  dense_pos : 0 < V'
  enough : W ≤ g * (W / g + 1)
  batches : W / g + 1 ≤ W
  inputs : 2 ^ κ * (D * ν + 1) ≤ W
  boundary : 2 ^ κ * V ≤ W
  square : ν * ν ≤ W
  steps : (2 * D + 2) * W ≤ W'
  equations : L * (C * (2 ^ κ * (W / g + 1)) + (κ + 2) ^ e * ((2 * D + 2) * W + 1)) < W'
  dense : 2 ^ κ * (V + (κ + 2) ^ e * (D * ν + 1)) ≤ V'

/-- In the end `k` exceeds polylog(`k`). -/
theorem exists_packing_exponent (κ₀ a e : ℕ) : ∃ κ, κ₀ < κ ∧ a * (κ + 2) ^ e ≤ 2 ^ κ :=
  ((Filter.eventually_gt_atTop κ₀).and (by growth)).exists

variable {L C D g e κ k p W : ℕ}

/-- The claims take at most `k W / 4` equations. -/
theorem claims_le (hg : 8 * L * C ≤ g) (batches : g * (W / g + 1) ≤ 2 * W) :
    8 * (L * (C * (k * (W / g + 1)))) ≤ 2 * (k * W) :=
  calc _ = k * (8 * L * C * (W / g + 1)) := by ring
    _ ≤ k * (2 * W) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hg).trans batches)
    _ = _ := by ring

/-- The work on packed factors takes at most `k W / 8`. -/
theorem factors_le (hk : 8 * L * (2 * D + 3) * p ≤ k) (pos : 0 < W) : 8 * (L * (p * ((2 * D + 2) * W + 1))) ≤ k * W :=
  calc _ ≤ 8 * (L * (p * ((2 * D + 2) * W + W))) := by gcongr; omega
    _ = 8 * L * (2 * D + 3) * p * W := by ring
    _ ≤ _ := Nat.mul_le_mul_right W hk

/-- One power of `ν + 2` covers everything that does not grow with `W`. -/
theorem exists_polylog_bound (c₀ g p D : ℕ) :
    ∃ c, c₀ < c ∧ ∀ ν : ℕ, g + ν * ν + p * (D * ν + 1) ≤ (ν + 2) ^ c := by
  refine ⟨c₀ + (g + 1 + p * D + p) + 2, by omega, fun ν => ?_⟩
  obtain ⟨one, linear, square⟩ : 1 ≤ (ν + 2) ^ 2 ∧ ν ≤ (ν + 2) ^ 2 ∧ ν * ν ≤ (ν + 2) ^ 2 := by
    rw [show (ν + 2) ^ 2 = ν * ν + 4 * ν + 4 by ring]
    omega
  calc _ = g * 1 + ν * ν + p * (D * ν + 1) := by ring
    _ ≤ g * (ν + 2) ^ 2 + (ν + 2) ^ 2 + p * (D * (ν + 2) ^ 2 + (ν + 2) ^ 2) := by gcongr
    _ = (g + 1 + p * D + p) * (ν + 2) ^ 2 := by ring
    _ ≤ _ := by
      rw [pow_add _ (c₀ + _) 2]
      exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ c₀).trans (Nat.lt_pow_self (a := ν + 2) (by omega)).le)

/-- **For large batches and large `k`, the new system has half the size.** -/
theorem exists_room (c₀ : ℕ) (hL : 0 < L) (hg : 8 * L * C + 2 ≤ g) (hκ : 8 * L * (2 * D + 3) * (κ + 2) ^ e ≤ 2 ^ κ) :
    ∃ c, c₀ < c ∧ ∀ {ν W V W' V'}, RoundSizes κ c ν W V W' V' → Room L C D g e κ ν W V W' V' := by
  have factor : 0 < (κ + 2) ^ e := by positivity
  generalize hp : (κ + 2) ^ e = p at hκ factor
  obtain ⟨c, large, covers⟩ := exists_polylog_bound c₀ g p D
  refine ⟨c, large, fun {ν W V W' V'} ⟨halved, dense, few⟩ => ?_⟩
  have covers := covers ν
  generalize (ν + 2) ^ c = X at covers dense
  have within {x : ℕ} (le : x ≤ V + X) : 2 ^ κ * x ≤ V' := (Nat.mul_le_mul_left _ le).trans dense
  have above : X ≤ V' := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos κ)).trans (within (Nat.le_add_left ..))
  have below : V' ≤ W := (Nat.le_mul_of_pos_left V' (Nat.zero_lt_of_lt large)).trans few
  have batches : g * (W / g + 1) ≤ 2 * W := by have := Nat.mul_div_le W g; rw [mul_add]; omega
  have claims := claims_le (L := L) (C := C) (k := 2 ^ κ) (by omega) batches
  have factors := factors_le (W := W) hκ (by omega)
  have inputs := Nat.le_mul_of_pos_left (D * ν + 1) factor
  have steps := (Nat.le_mul_of_pos_left ((2 * D + 2) * W + 1) factor).trans (Nat.le_mul_of_pos_left _ hL)
  have two := Nat.mul_le_mul_right (W / g + 1) (show 2 ≤ g by omega)
  exact {
    pos := by omega
    dense_pos := by omega
    enough := (Nat.lt_mul_div_succ W (by omega)).le
    batches := by omega
    inputs := (within (by omega)).trans below
    boundary := (within (by omega)).trans below
    square := by omega
    steps := by omega
    equations := by rw [hp, Nat.mul_add L]; omega
    dense := within (by rw [hp]; omega) }

end RigidMatrices.Round
