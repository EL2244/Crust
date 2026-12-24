import ReversibleCircuits.Statements
import ReversibleCircuits.Flips
import ReversibleCircuits.Moments
import ReversibleCircuits.Counts.Enough
import ReversibleCircuits.Counts.Necessary
/-!
# The theorems

The lower bounds on the gaps come from the ring (`BackToGates`, `Line`, `Flips`), and the upper bounds from a single bit (`FirstBit`). A gap
says how many gates are enough, and a wire that is rarely touched says how many are necessary.
-/
namespace ReversibleCircuits

variable {n t : ℕ}

theorem InRange.add_two_le (h : InRange n t) : t + 2 ≤ 2 ^ n := by have := h.pos; have := h.le_max; omega

theorem InRange.le_card (h : InRange n t) : t ≤ 2 ^ n := by have := h.add_two_le; omega

theorem InRange.three_lt (h : InRange n t) : 3 < n := by have := h.wires; omega

/-! ## Gaps -/

theorem allToAll_gap : AllToAllGap := fun n t h => by
  have := nonempty_triple h.three_lt.le
  refine ⟨?_, (hasSlowBias_allToAll h.three_lt.le h.pos h.le_card).spectralGap_le⟩
  simpa only [allToAll_eq, ← gatesAt_top] using le_spectralGap_gatesAt h.wires h.add_two_le le_top

theorem widthTwo_gap : WidthTwoGap := fun n t h => by
  have := nonempty_triple h.three_lt.le
  refine ⟨?_, (hasSlowBias_widthTwo h.three_lt.le h.pos h.le_card).spectralGap_le⟩
  simpa only [widthTwo_eq] using le_spectralGap_gatesAt h.wires h.add_two_le le_rfl

theorem nearestNeighbour_gap : NearestNeighbourGap := fun _ _ h =>
  ⟨le_spectralGap_nearestNeighbour h.wires h.add_two_le, (hasSlowBias_nearestNeighbour h.three_lt.le h.pos h.le_card).spectralGap_le⟩

theorem brickwork_gap : BrickworkGap := fun _ _ h => sq_biasNorm_brickwork_le h.wires h.add_two_le

theorem mostlyAffine_gap : MostlyAffineGap := fun _ _ h =>
  have := nonempty_triple h.three_lt.le
  le_spectralGap_mostlyAffine h.wires h.add_two_le

theorem neighbourFlip_gap : NeighbourFlipGap :=
  exists_dotProduct_neighbourFlip_le.imp fun _ => And.imp_right fun lower n t h =>
    ⟨lower n t h.wires h.add_two_le, hasSlowBias_neighbourFlip h.pos h.le_card,
      sum_sets_le h.le_card (lower n t h.wires h.add_two_le), exists_slow_on_sets h.pos (by have := h.add_two_le; omega)⟩

theorem moment_gap : MomentGap := fun n t hn =>
  have big : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  (norm_sub_alternating_le (even_of_mem_support_allToAll (by omega)) t).trans
    (le_sub_comm.1 (allToAll_gap n _ ⟨hn, by omega, le_rfl⟩).1)

theorem no_gap_beyond : NoGapBeyond := fun n _ hn ht =>
  have := n.two_pow_pos
  (hasSlowBias_allToAll_zero hn (by omega) (by omega)).spectralGap_le.antisymm (spectralGap_nonneg ..)

/-! ## Numbers of gates -/

/-- A step with a gap of order `1 / n` that usually misses some wire needs `Θ(n (n t + s))` repetitions. -/
theorem hasTightGateCount_of_gap {step : ∀ n, RandomPerm n} (K : ℝ) (hK : 0 < K)
    (gap : ∀ n t, InRange n t → 1 / (K * n) ≤ spectralGap (step n) t)
    (misses : ∀ {n t}, 3 ≤ n → 0 < t → t ≤ 2 ^ n → MissesAWire (step n) t) : HasTightGateCount step := by
  have log_pos := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / 36, Real.log 2 * K, by positivity, fun n t h two s hs r => ?_⟩
  have hn : (14 : ℝ) ≤ n := mod_cast h.wires
  refine ⟨fun long => pointwiseClose_of_gap (gap n t h) ?_, fun close => ?_⟩
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  · refine le_trans ?_ ((misses h.three_lt.le h.pos h.le_card).le_steps h.three_lt h.le_card hs.le close)
    have pairs := le_pairCount h.three_lt two h.le_card
    generalize ((n : ℝ) - 1) * pairCount n t - 1 = x at pairs
    calc Real.log 2 / 36 * (n * (n * t + s)) = n / 4 * Real.log 2 * ((n * t + s) / 9) := by ring
      _ ≤ n / 4 * Real.log 2 * max s x := by gcongr; linarith [le_max_left s x, le_max_right s x]
      _ ≤ (n - 3) / 3 * Real.log 2 * max s x := by gcongr ?_ * _ * _; linarith

theorem InRange.inv_le (h : InRange n t) : (1 / (14 * n) : ℝ) ≤ 1 / (4 * n + 128) :=
  one_div_le_one_div_of_le (by positivity) (by have := h.wires; norm_cast; omega)

theorem allToAll_count : AllToAllCount :=
  hasTightGateCount_of_gap 14 (by norm_num) (fun n t h => h.inv_le.trans (allToAll_gap n t h).1) missesAWire_allToAll

theorem widthTwo_count : WidthTwoCount :=
  hasTightGateCount_of_gap 14 (by norm_num) (fun n t h => h.inv_le.trans (widthTwo_gap n t h).1) missesAWire_widthTwo

theorem nearestNeighbour_count : NearestNeighbourCount := by
  refine hasTightGateCount_of_gap (10 ^ 4) (by norm_num) (fun n t h => le_trans ?_ (nearestNeighbour_gap n t h).1)
    missesAWire_nearestNeighbour
  have hn : (14 : ℝ) ≤ n := mod_cast h.wires
  rw [div_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem explicit_count : ExplicitCount := fun n t h s hs r =>
  ⟨fun long => pointwiseClose_of_gap (allToAll_gap n t h).1 (by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith),
    (missesAWire_allToAll h.three_lt.le h.pos h.le_card).le_steps h.three_lt h.le_card hs.le⟩

/-- The bound on the squared norm of brickwork, as a gap. -/
theorem le_spectralGap_brickwork (h : InRange n t) : 1 / 400000 ≤ spectralGap (brickwork n) t :=
  le_sub_comm.1 (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ((brickwork_gap n t h).trans (by norm_num)))

theorem brickwork_depth : BrickworkDepth := by
  have log_pos := Real.log_pos one_lt_two
  have rate_pos : 0 < Real.log 40320 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 8 / Real.log 40320, Real.log 2 * 400000, by positivity, fun n t h two s hs r => ?_⟩
  refine ⟨fun long => pointwiseClose_of_gap (le_spectralGap_brickwork h) (by linarith), fun close => ?_⟩
  have hn := h.three_lt
  have needed := close.le_steps_of_commute (a := Real.log 40320) (u := ⟨0, by omega⟩) hs.le h.le_card (by
    rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div]
    exact le_pr_commute_brickwork hn.le rfl)
  rw [div_mul_eq_mul_div, div_le_iff₀ rate_pos]
  linarith [mul_le_mul_of_nonneg_left (le_pairCount hn two h.le_card) log_pos.le]

/-! ## Attackers -/

theorem fools_attackers : FoolsAttackers := fun _ _ _ _ ht nonneg close => close.queryIndist ht nonneg

end ReversibleCircuits
