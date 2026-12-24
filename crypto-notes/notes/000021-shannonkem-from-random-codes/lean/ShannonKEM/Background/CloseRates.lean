import ShannonKEM.SquareRootBound.Trial.OneInstance
/-! This file proves `ratio`, which bounds the mean square deviation from 1 of a likelihood ratio
after it is updated for one outcome and capped at 1. It also defines `Close`, which says that a rate
agrees, up to an error of mean at most `η`, with a function that takes values in [0, 1] and whose
mean square deviation from `p` is at most both `v * p` and `v * (1 - p)`. -/
noncomputable section
namespace ShannonKEM
open Classical
variable {Y : Type}
variable [Finite Y] [Nonempty Y]
/-- One outcome updates the likelihood ratio `L` to a new ratio `L'`, which is capped at 1. -/
theorem ratio {p v : ℚ} (p0 : 0 ≤ p) (v0 : 0 ≤ v) {h L : Y → ℚ} (h0 : ∀ y, 0 ≤ h y) (hd : meanSquareDeviation h p ≤ v * p) (hL : ∀ y, 0 ≤ L y ∧ L y ≤ 1) :
    ∃ L' : Y → ℚ, (∀ y, 0 ≤ L' y ∧ L' y ≤ 1) ∧ (∀ y, p * L' y ≤ L y * h y) ∧
      p * meanSquareDeviation L' 1 ≤ p * meanSquareDeviation L 1 - 2 * avg (fun y => L y * (1 - L y) * (h y - p)) + v := by
  by_cases z : p = 0
  · subst z
    have := Fintype.ofFinite Y
    have e (y) : h y = 0 := by
      have a := Finset.single_le_sum (f := fun y => (h y - 0) * (h y - 0)) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ y)
      have b := mul_le_mul_of_nonneg_left hd (Rat.le_of_lt (cast_card_pos (α := Y)))
      rw [sum_avg] at a
      have c : h y * h y = 0 := Rat.le_antisymm (by unfold meanSquareDeviation at b; lin) (mul_self_nonneg _)
      exact (Rat.mul_eq_zero.1 c).elim id id
    refine ⟨L, hL, fun y => by rw [e]; lin, ?_⟩
    rw [avg_congr (g := fun _ => 0) fun y => by rw [e]; lin, avg_const]; lin
  · have q0 := Rat.le_of_lt (Rat.inv_pos.2 (Rat.lt_of_le_of_ne p0 (Ne.symm z)))
    have q1 := Rat.mul_inv_cancel p z
    generalize p⁻¹ = q at *
    have w (y) : 0 ≤ L y * h y * q := Rat.mul_nonneg (Rat.mul_nonneg (hL y).1 (h0 y)) q0
    refine ⟨fun y => if L y * h y * q ≤ 1 then L y * h y * q else 1, fun y => by have := w y; dsimp only; split <;> lin, fun y => ?_, ?_⟩
    · have : p * (L y * h y * q) = L y * h y := by lin
      dsimp only; split
      · lin
      · rename_i n; have := mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.1 n)) p0; lin
    · have d := mul_le_mul_of_nonneg_left hd q0
      rw [show q * (v * p) = v by lin] at d
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 d)
      simp only [meanSquareDeviation, ← avg_mul, ← avg_sub, ← avg_add]
      refine avg_le fun y => ?_
      have ll := mul_le_mul_of_nonneg_left (hL y).2 (hL y).1
      have := (hL y).2
      obtain ⟨u, hu⟩ : ∃ u, h y = p * u := ⟨h y * q, by lin⟩
      rw [hu, show L y * (p * u) * q = L y * u by lin, show q * ((p * u - p) * (p * u - p)) = p * ((u - 1) * (u - 1)) by lin]
      have a := mul_le_mul_of_nonneg_left (show L y * L y ≤ 1 by lin) (Rat.mul_nonneg p0 (mul_self_nonneg (u - 1)))
      have b := Rat.mul_nonneg p0 (mul_self_nonneg (L y * u - 1))
      clear hu q1 d w
      split <;> lin
/-- `Close r p v η` says that the rate `r y` is close to `p`. -/
def Close (r : Y → ℚ) (p v η : ℚ) : Prop := ∃ h f : Y → ℚ,
  (∀ y, (h y - f y ≤ r y ∧ r y ≤ h y + f y) ∧ 0 ≤ h y ∧ h y ≤ 1) ∧ meanSquareDeviation h p ≤ v * p ∧ meanSquareDeviation h p ≤ v * (1 - p) ∧ avg f ≤ η
end ShannonKEM
