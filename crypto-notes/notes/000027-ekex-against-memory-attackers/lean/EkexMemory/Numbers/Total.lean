import EkexMemory.Numbers.Certificate.Rounds0
import EkexMemory.Numbers.Certificate.Rounds1
import EkexMemory.Numbers.Certificate.Rounds2
import EkexMemory.Numbers.Certificate.Rounds3
import EkexMemory.Numbers.Certificate.Rounds4
import EkexMemory.Numbers.Certificate.Rounds5
import EkexMemory.Numbers.Ends
import EkexMemory.Run.OneRun
import EkexMemory.Run.Numbers

/-! # The bound for one run

We add up the certificates of the 78 rounds and the two ends. -/

noncomputable section
namespace EkexMemory.Numbers
open EKEX Ends Finset
set_option exponentiation.threshold 500
variable {G : GateSet} {scale T : ℝ}

def round (r : ℕ) : Round := (rounds0 ++ rounds1 ++ rounds2 ++ rounds3 ++ rounds4 ++ rounds5).getD r round0

theorem round_number : ∀ r < 78, (round r).number = r := by decide +kernel

theorem masks_le :
    2⁻¹ * ∑ r ∈ range 78, (round r).origin.1 + ∑ r ∈ range 78, (round r).turn.1 + 2 * (round 77).origin.1 ≤ 0.000356 ∧
    2⁻¹ * ∑ r ∈ range 78, (round r).origin.2 + ∑ r ∈ range 78, (round r).turn.2 + 2 * (round 77).origin.2 ≤ 0.000757 := by decide +kernel

theorem apply_of_listed {C : Case 53} {a : ℚ} {plans : List Plan} (hard : Assumption G) (limit : scale ≤ 2 ^ 20)
    (valid : ∀ A ∈ plans, A.Valid C a ∧ A.root ≤ 1 ∧ (A.N C, A.h C, A.P) ∈ EkexMemory.triples ∧ 400 ≤ A.P) : Apply G C a (scale * 2 ^ 283) plans :=
  fun A m => let ⟨V, root, listed, large⟩ := valid A m
    ⟨V, root, hard _ _ _ listed, le_trans (by linarith only [limit]) (pow_le_pow_right₀ one_le_two large)⟩

def bounds (scale : ℝ) : Bounds where
  blank := (1.17e-6, 6.18e-5 * scale)
  mark r i :=
    let b := boundAt (round r).bob (eKEX402.schedule.added r + eKEX402.schedule.setAside r + i)
    (b.1, b.2 * scale)
  origin r := ((round (r - 1)).origin.1, (round (r - 1)).origin.2 * scale)
  sample := (1.11e-11, 1.14e-10 * scale)

theorem hides (room : Room G scale T 9) (limit : scale ≤ 2 ^ 20) (floor : 1 / 2 ^ 63 ≤ scale) :
    eKEX402.Hides (observers G) T (bounds scale) := by
  have fits := room.fits
  have large := room.large
  have nonneg := Masks.overhead_nonneg
  push_cast at fits
  have valid (r : ℕ) (lt : r < 78) := round_number r lt ▸ (round r).valid
  refine ⟨?_, fun r lt i few => (valid r lt).1.1.unmatchable (k := 5) room (by omega), fun r lt => (valid r lt).2.hides room, ?_⟩
  · rw [show eKEX402.n 0 = 9043 by decide +kernel, show eKEX402.schedule.hullDim 0 = 1615 by decide +kernel]
    exact Run.weaken (hidesBlank (apply_of_listed room.hard limit blankPlans_valid) large (by linarith only [fits, nonneg])) le_rfl
      (by norm_num [bounds]) (by norm_num [bounds, priceOf, rootOf]; linarith only [floor])
  · rw [show eKEX402.n eKEX402.last = 5693 by decide +kernel, show eKEX402.schedule.hullDim eKEX402.last + 4 = 1365 by decide +kernel]
    exact Run.weaken (hidesNoise (apply_of_listed room.hard limit noisePlans_valid) large (by linarith only [fits, nonneg])) le_rfl
      (by norm_num [bounds]) (by norm_num [bounds, priceOf, rootOf]; linarith only [floor])

theorem total_le (nonneg : 0 ≤ scale) : (eKEX402.total (bounds scale)).1 ≤ 0.000358 ∧ (eKEX402.total (bounds scale)).2 ≤ 0.0007955 * scale := by
  have bob (r : ℕ) (mem : r ∈ range 78) : ((bounds scale).bob r).1 ≤ (round r).turn.1 ∧ ((bounds scale).bob r).2 ≤ (round r).turn.2 * scale := by
    have sums := (round r).valid.1.2
    rw [round_number r (mem_range.1 mem)] at sums
    to_real sums
    simp only [Bounds.bob, bounds, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero, ← sum_mul]
    exact ⟨sums.1, by linarith only [mul_le_mul_of_nonneg_right sums.2 nonneg]⟩
  have first := sum_le_sum fun r mem => (bob r mem).1
  have second := sum_le_sum fun r mem => (bob r mem).2
  have masks := masks_le
  to_real masks
  rw [Parameters.total, show eKEX402.last = 78 from rfl, show eKEX402.samples = 63360 from rfl]
  generalize (bounds scale).bob = turn at first second ⊢
  simp only [bounds, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Nat.add_sub_cancel,
    Nat.reduceSub, Nat.cast_ofNat, ← sum_mul] at second ⊢
  exact ⟨by linarith only [first, masks.1], by linarith only [second, mul_le_mul_of_nonneg_right masks.2 nonneg, nonneg]⟩

/-- **One run hides its bit.** To an observer of size `T` whose bias stays in an interval of length `2 ρ`, a hidden run and the ideal run differ by
at most `0.00036 ρ + 0.0008 T / 2²⁸³`. -/
theorem oneRun (hard : Assumption G) : eKEX402_valid.model.OneRun (observers G) (2 ^ 220) 0.00036 (0.0008 / 2 ^ 283) := by
  intro T large
  rcases le_total T (2 ^ 300) with small | huge
  · obtain ⟨τ, σ⟩ := total_le (scale := 1.0001 * T / 2 ^ 283) (by linarith)
    exact Run.weaken (eKEX402_valid.one_run (hides (scale := 1.0001 * T / 2 ^ 283) ⟨hard, by linarith only [large], by
      rw [overhead]; push_cast; linarith only [large]⟩ (by linarith only [small]) (by linarith only [large])) (by norm_num) eKEX402_numbers.quiet)
      le_rfl ((div_le_iff₀ (by norm_num)).2 (by linarith only [τ])) ((div_le_iff₀ (by norm_num)).2 (by linarith only [σ, large]))
  · intro φ ρ bias range
    obtain ⟨x⟩ := eKEX402_valid.model.realRun.nonempty
    refine (abs_sub _ _).trans ((add_le_add (Law.abs_ex_le_const _ bias.1) (Law.abs_ex_le_const _ bias.1)).trans ?_)
    linarith only [range x x, huge]

end EkexMemory.Numbers
