import EKEX.Numbers.Certificate.Rounds0
import EKEX.Numbers.Certificate.Rounds1
import EKEX.Numbers.Certificate.Rounds2
import EKEX.Numbers.Certificate.Rounds3
import EKEX.Numbers.Ends
import EKEX.Run.OneRun
import EKEX.Run.Parameters

/-! # Adding up the bounds for one run

A run has 241 masks, a first message and 117,696 samples. The certificates bound the masks. -/

noncomputable section
namespace EKEX.Numbers

def certificate (r : ℕ) : Round := (rounds0 ++ rounds1 ++ rounds2 ++ rounds3).getD r round0

theorem certificate_number : ∀ r < 120, (certificate r).number = r := by decide +kernel

/-- The sum over the masks. Each counts half, except the last. -/
def overMasks (part : ℚ × ℚ → ℚ) : ℚ :=
  (∑ r ∈ Finset.range 120, (part (certificate r).negation + part (certificate r).origin)) / 2 + part (certificate 119).origin

theorem masks_le : overMasks Prod.fst ≤ 0.00092 ∧ overMasks Prod.snd ≤ 0.00043 := by decide +kernel

attribute [irreducible] certificate

def bounds (scale : ℝ) : Parameters.Bounds where
  blank := (7.5e-5, 8.5e-5 * scale)
  negation r := ((certificate r).negation.1, (certificate r).negation.2 * scale)
  origin r := ((certificate (r - 1)).origin.1, (certificate (r - 1)).origin.2 * scale)
  sample := (2.6e-10, 2.2e-10 * scale)

theorem hides {G : GateSet} {scale T : ℝ} (room : Room G scale T 32) : eKEX.Hides (observers G) T (bounds scale) := by
  have fits : T + 32 * overhead ≤ scale * 2 ^ 154 := by exact_mod_cast room.fits
  have room' : Room G scale T 9 := { room with fits := by push_cast; linarith only [fits, Masks.overhead_nonneg] }
  refine ⟨Ends.eKEX_hidesBlank room.hard room.large fits room.limit, fun r lt => ?_, fun r lt => ?_,
    Ends.eKEX_hidesNoise room.hard room.large fits room.limit⟩
  · have := (certificate r).valid.1.hides room'
    rwa [certificate_number r lt, add_comm _ 4, ← add_assoc] at this
  · have := (certificate r).valid.2.hides room'
    rwa [certificate_number r lt] at this

theorem total_le {scale : ℝ} (pos : 0 ≤ scale) :
    (eKEX.total (bounds scale)).1 ≤ 0.00099 ∧ (eKEX.total (bounds scale)).2 ≤ 0.0005 * scale := by
  have masks := masks_le
  unfold overMasks at masks
  to_real masks
  simp only [Parameters.total, bounds, show eKEX.last = 120 from rfl, show eKEX.samples = 117696 from rfl, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Nat.add_sub_cancel, ← add_mul, ← Finset.sum_mul, Nat.cast_ofNat,
    Nat.reduceSub]
  exact ⟨by linarith only [masks.1], by linarith only [mul_le_mul_of_nonneg_right masks.2 pos, pos]⟩

/-- **One run of eKEX hides its bit**, if code equivalence is hard. -/
theorem one_run {G : GateSet} (hard : Assumption G) (missed : eKEX.missed ≤ 0.004) (swap : Bool) :
    (eKEX_valid.model swap).OneRun (observers G) (2 ^ 135) 0.00101 (0.00059 / 2 ^ 154) := by
  intro T large
  rcases le_total T (3500 * 2 ^ 154) with small | huge
  · obtain ⟨τ, σ⟩ := total_le (scale := 1.02 * T / 2 ^ 154) (by linarith only [large])
    exact Run.weaken (eKEX_valid.one_run (q := 124 / 125) (hides (scale := 1.02 * T / 2 ^ 154) ⟨hard, by linarith only [large],
      by rw [overhead]; push_cast; linarith only [large], by linarith only [small]⟩) swap (by norm_num) (by linarith only [missed]))
      le_rfl (by linarith only [τ]) (by linarith only [σ, large])
  · -- the bound is at least 2
    intro φ ρ bias range
    obtain ⟨x⟩ := (eKEX_valid.model swap).realRun.nonempty
    have bounded (μ : Law _) := μ.abs_ex_le_const ((observers G).abs_le bias)
    exact (abs_sub _ _).trans ((add_le_add (bounded _) (bounded _)).trans (by linarith only [huge, range x x]))

end EKEX.Numbers
