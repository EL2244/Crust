import Vrf.Vole.Proof.Hide.Short
import Vrf.Vole.Proof.Hide.SpreadLean
import Vrf.Vole.Proof.Hide.SpreadWhole
import Vrf.Vole.Sound.Lawful
/-! # Theorem 3 for each ending

The simulator makes the calls of the simulator for the plain ending, or fewer. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype
open scoped ENNReal
theorem two_pow_le {k : ℕ} {L : ℝ} (h0 : 0 < L) (h : L ≤ 2 ^ k) : (2 / 2 ^ k : ℝ≥0∞) ≤ .ofReal (2 / L) := by
  rw [ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_ofNat]
  gcongr
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]; exact ENNReal.ofReal_le_ofReal h
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
theorem Setup.short_of {μ : Ending X} (A : Setup R X μ) (h : (hashed A.T A.e (digests R X) A.sa A.co).Small) : A.Short (nv S R) :=
  have H : A.O.Small :=
    { h with chi := fun _ => ⟨μ.noDraw_chi _, μ.calls_chi _⟩, third := fun _ _ _ => ⟨μ.noDraw_third .., μ.calls_third ..⟩
             last := fun _ _ => ⟨μ.noDraw_last .., μ.calls_last ..⟩ }
  (H.lawful A.F (fun σ π => (H.labels σ π).2) A.U A.co.once A.t _ _ (le_nv S R) le_rfl).simulate
theorem leanEndHides : LeanEndHides := fun F μ St W K U x a M ok hU hS hR hc ht h0 ap hD hC => by
  have := ok.fine
  have := Setup.hides (A := F.setupAt U x a μ) hS hR hU hc le_rfl (by rw [ENNReal.ofReal_zero]; exact F.guards) (Setup.meet_rare _) ht h0
    (Setup.short_of _ F.small) (one_le_pow₀ one_le_two) (two_pow_le (by positivity) le_rfl) (F.veil_spread hS.used) ap hD hC
  rw [F.setupAt_Γ, F.setupAt_F] at this
  simp only [mul_zero, zero_add] at this
  exact this
theorem wholeEndHides : WholeEndHides := fun F μ St W K U x a M ok hU hS hR hc ht h0 ap hD hC => by
  have := ok.fine
  have p : (1 : ℝ) ≤ card F.Seed := by exact_mod_cast card_pos
  have l : (1 : ℝ) ≤ min ((2 : ℝ) ^ card F.Tail) (card F.Seed : ℝ) := le_min (one_le_pow₀ one_le_two) p
  have := Setup.hides (A := F.setupAt U x a μ) (g := 1 / card F.Seed) hS hR hU hc (by positivity)
    (by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]; exact F.guards) (Setup.meet_rare _) ht h0
    (Setup.short_of _ F.small) l le_rfl (F.spread hS.used (two_pow_le (by positivity) (min_le_left ..))
      ((Setup.inv_le (one_pos.trans_le l) (min_le_right ..)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right one_le_two (zero_le_one.trans l))))) ap hD hC
  simp only [mul_one_div] at this
  exact this
theorem wholeEndHidesShort : WholeEndHidesShort := fun F μ St W K U x a M r ok hU hS hR hc hs hb _ h0 hD hC => by
  have := ok.fine
  have p : (1 : ℝ) ≤ card F.Seed := by exact_mod_cast card_pos
  have l : (1 : ℝ) ≤ min ((2 : ℝ) ^ card F.Tail) (card F.Seed : ℝ) := le_min (one_le_pow₀ one_le_two) p
  exact Setup.hides_short (A := F.setupAt U x a μ) hS hR hU hc hs hb F.guards h0 (Setup.short_of _ F.small) l
    (Setup.inv_le (one_pos.trans_le l) (min_le_right ..)) (F.spread hS.used (two_pow_le (by positivity) (min_le_left ..))
      ((Setup.inv_le (one_pos.trans_le l) (min_le_right ..)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right one_le_two (zero_le_one.trans l))))) hD hC
end Vrf.Vole
