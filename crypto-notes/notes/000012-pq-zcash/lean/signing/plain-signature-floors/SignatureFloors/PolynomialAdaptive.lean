-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.AdaptiveLengthFloor
import SignatureFloors.PolynomialCost
open Real
namespace PlainSigFloors
theorem polyAdaptive : PolyAdaptive := by
  obtain ⟨c, c0, H⟩ := adaptiveLengthFloor
  intro d ε e0
  have e1 : 0 < min ε (1 / 16) := lt_min e0 (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min ε (1 / 16) / (2 * (d + 2) ^ 2) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have C : (0 : ℝ) < c := by exact_mod_cast c0
  obtain ⟨lam0, P⟩ := poly_par c d e1 (2 * c ^ 2 / κ)
  refine ⟨κ / (2 * c) / (6 * (d + 2)), max lam0 1, by positivity, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q v qs l lam hl ⟨h0, hq, hs, hM⟩ hb ha hα hL h1 h2
  have l1 := (le_max_right _ _).trans hl
  have G : (2 : ℝ) ^ (min ε (1 / 16) * lam) ≤ min (qs : ℝ) (2 ^ (lam / 16)) := by
    refine le_min (le_trans ?_ hs) ?_ <;> refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    · gcongr; exact min_le_left ..
    · calc _ ≤ 1 / 16 * lam := by gcongr; exact min_le_right ..
        _ = lam / 16 := by ring
  obtain ⟨-, a, q', b1, b2, b3, b4, b5, b6⟩ := P lam ((le_max_left _ _).trans hl) Q0 q _ h0 hq G
  have key := H X Y M R0 R SK PK S sc S0 Q0 q' v qs l lam (hb.mono _ b1 (min_le_left _ _))
    (fun k m s f g x hx => (ha k m s f g x hx).trans (Nat.pow_le_pow_right two_pos b1)) h1 h2 b2
    (by exact_mod_cast (one_le_rpow one_le_two (by positivity)).trans hs) hα b3 b4 hM
    fun A N T hN hT hA => sc.euf_forger (fun k => (hA k).1) ▸ hL.plain hN hT fun k => (hA k).2
  rw [← hκ] at b5
  have z : 1 / c * lam ^ 2 * (κ * lam / logb 2 lam ^ 2) - c ≤ l + 6 * v * ((d + 2) * logb 2 lam) := by
    refine le_trans ?_ (key.trans (by gcongr))
    rw [mul_div_assoc (1 / c * lam ^ 2)]
    gcongr
  have w : c ≤ κ / (2 * c) * lam ^ 3 / logb 2 lam ^ 2 := by
    calc (c : ℝ) = κ / (2 * c) * 1 * (2 * c ^ 2 / κ) := by field_simp
      _ ≤ κ / (2 * c) * lam * (lam ^ 2 / logb 2 lam ^ 2) := by gcongr
      _ = _ := by ring
  have e : 1 / c * lam ^ 2 * (κ * lam / logb 2 lam ^ 2) = 2 * (κ / (2 * c) * lam ^ 3 / logb 2 lam ^ 2) := by
    field_simp
  have e2 : κ / (2 * c) / (6 * (d + 2)) * lam ^ 3 / logb 2 lam ^ 2
      = κ / (2 * c) * lam ^ 3 / logb 2 lam ^ 2 / (6 * (d + 2)) := by ring
  rw [e2, div_le_iff₀ (by positivity)]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) d)
  nlinarith [Nat.cast_nonneg (α := ℝ) l]
end PlainSigFloors
#print axioms PlainSigFloors.polyAdaptive
