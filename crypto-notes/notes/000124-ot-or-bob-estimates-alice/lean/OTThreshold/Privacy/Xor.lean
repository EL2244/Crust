import OTThreshold.Privacy.OneBit

/-! # XOR (Proposition 15.3)

On uniform inputs, Bob outputs his input and Alice outputs the XOR of hers with the common output. The two bits agree exactly
when the protocol is right, and privacy keeps both mean-square advantages below `θ²`, where `θ = (l - 1) / (l + 1)`. -/

namespace OTThreshold.Privacy
open Complexity Cryptography

variable {V : Type} [Coded V] {l : ℚ} {ρ : ℝ}

/-- The gain `2u - u²` lies below its tangents at `θ` and at `-θ`, whose slopes are in the ratio `1 : l`. -/
theorem gain_le_tangents {l : ℝ} (hl : 0 ≤ l) (u : ℝ) :
    2 * u - u ^ 2 ≤ ((l - 1) / (l + 1)) ^ 2 + 4 / (l + 1) * (max u 0 - l * max (-u) 0) := by
  have pos : 0 < l + 1 := by linarith
  rw [← sub_nonneg]
  rcases le_total 0 u with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    exact (sq_nonneg (u - (l - 1) / (l + 1))).trans_eq (by field_simp; ring)
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    exact (sq_nonneg (u + (l - 1) / (l + 1))).trans_eq (by field_simp; ring)

/-- A private uniform input, shifted by anything that the party knows, has mean-square advantage at most `θ²`. -/
theorem IsPrivate.gainLE_xor {view : ℕ → F2 → Law V} (hview : IsPrivate l view) (hl : 0 ≤ l) {out : ℕ → V → F2}
    (hout : Efficient out) (s : F2) :
    GainLE (inputs 1) view out (fun y c => .ofBit (y + s * c)) (((l - 1) / (l + 1)) ^ 2) := fun h => by
  have hl' : (0 : ℝ) ≤ l := mod_cast hl
  refine hview.payoff_le hl hout h (K := 4 / (l + 1)) (by positivity)
    (payoff := fun y c t => 2 * (Estimate.ofBit (y + s * c)).val * t.val - t.val ^ 2)
    (fun y c t => max ((Estimate.ofBit (y + s * c)).val * t.val) 0) (fun _ => by ptime)
    (fun _ _ t => ⟨le_max_right _ _, max_le (mod_cast (abs_le.1 (Estimate.abs_mul_le _ t)).2) zero_le_one⟩) fun y c t => ?_
  simpa [bitSign_add, mul_pow, mul_assoc] using gain_le_tangents hl' (bitSign (y + s * c) * t.val)

/-- **Proposition 15.3.** -/
theorem OneBit.otExists_xor (P : OneBit V l ρ (· + ·)) {Z : Set (ℕ → Advice)} (resists : ∀ z ∈ Z, P.Resists z) (hl : 0 ≤ l)
    (accurate : xorAccuracy l < ρ) : OTExistsAgainst Z .univ := by
  have hl' : (0 : ℝ) ≤ l := mod_cast hl
  refine P.otExists 1 _ _ _ (α := 2 * ρ - 1) ?_ ?_
    (fun z hz x => ((resists z hz).alice x).gainLE_xor hl (by efficient [P.efficientA.call]) 0)
    fun z hz y => ((resists z hz).bob y).gainLE_xor hl (by efficient [P.efficientB.call]) 1
  · have threshold : ((l - 1) / (l + 1) : ℝ) ^ 2 = 2 * xorAccuracy l - 1 := by rw [xorAccuracy]; field_simp; ring
    rw [Law.ex_const, abs_of_nonneg (sq_nonneg _)]
    linarith
  · have right (x y c : F2) :
        -(((Estimate.ofBit (x + 1 * c)).val : ℝ) * (Estimate.ofBit (y + 0 * c)).val) = if c ≠ x + y then 1 else -1 := by
      have agree : x + 1 * c = y + 0 * c ↔ c = x + y := by decide +revert
      simp only [Estimate.cast_ofBit, bitSign_mul_bitSign, agree]
      by_cases h : c = x + y <;> simp [h]
    simp only [mean, right, Law.ex_ite]
    refine (LimsupLE.ex (inputs 1) fun x => .ex (inputs 1) fun y =>
      ((P.accurateA x y).const_mul zero_le_two).add (.const (-1))).mono
      (fun κ => Law.ex_mono _ fun x => Law.ex_mono _ fun y => by linarith) ?_
    simp only [Law.ex_const]
    linarith

end OTThreshold.Privacy
