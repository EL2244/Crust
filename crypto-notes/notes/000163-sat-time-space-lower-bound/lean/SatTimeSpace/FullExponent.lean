import SatTimeSpace.FullExponent.LessTime
import SatTimeSpace.FullExponent.ThreeSteps
/-!
# The exponent 1.9087 (Section 10)

Batch evaluation applies complementation to a list of results, and the shorter the list, the better.
The list cannot be too short, because one result has to be checked in time at most the γ-th power of
the length of the list. So the input is hidden once again, this time to shorten that check. This is
done for many short lists, and complementation is postponed until they have been joined into one.

`FullExponent/Joining.lean` defines `JoinedComplement W η κ`: complementation for the class
U(x, η x), once strings of 2^x bits have been joined into 2^(κ x) bits. This file completes the list
of `Improvements` for machines. `FullExponent/ThreeSteps.lean` shows, by an argument on exponents
alone, that such a list leads to a speedup with ν < 1/c.
-/
namespace SatTimeSpace

open Lists Hiding Joining
variable {c β γ η z κ : ℚ} {W : Algorithm c}

/-! ## Less time under the universal quantifier -/

/-- Guess 2^(z x) more configurations in each interval, and use complementation inside it. Then an
interval is verified in time 2^(c z x). -/
theorem interval_by_complementation (hc : 1 ≤ c) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hη : 1 ≤ η) (hz : 1 ≤ z)
    (enough : β * (η - 1) ≤ (c - 1) * η - z) (fast : (c - 1) * η + (c - 1) * β * (η - 1) ≤ (1 + γ) * z)
    (batch : Batch W β) (complement : Complement W γ) : IntervalTime W η (c * z) := by
  -- A batch has 2^(β (η - 1) x) segments.
  have nonneg : 0 ≤ β * (η - 1) := mul_nonneg hβ (sub_nonneg.2 hη)
  have oneBatch : c * (β * (η - 1)) ≤ γ * z := by linarith
  have allBatches : (c - 1) * (η + β * (η - 1)) ≤ (1 + γ) * z := by linarith
  intro α _ _ M g x r hg hx hr block time
  obtain ⟨R, y, parts, hR, hy, hparts, many, fills, covers, partTime, wholeTime⟩ :=
    exists_parts hc hβ hγ nonneg hz le_rfl oneBatch allBatches hx hr block time
  -- The segments of one part are verified in batches, in time 2^(γ z x).
  have onePart := (interval_in_batches hc batch M hg hx hr hR hy fills).mono
    (partTime.comp (φ := fun p : α × List ℕ => p.1) (by pt))
  -- So Complement(γ) verifies all parts.
  have allParts := interval_of_parts hc hγ complement M (k := fun p => R p + y p) hg hparts many onePart
  exact ⟨fun p => R p + y p + parts p, covers,
    allParts.mono (wholeTime.comp (φ := fun p : α × List ℕ => p.1) (by pt))⟩

/-- **Lemma 10.1.** Hiding the input decreases the exponent under the universal quantifier from η to
c z, and preserves the exponent of the input length. So what can be verified for c z can be verified
for η. -/
theorem less_time (hc : 1 ≤ c) (hβ : 0 ≤ β) (hγ : 1 ≤ γ) (hη : 1 ≤ η) (hη3 : η ≤ 3) (hz : 1 ≤ z)
    (hκ : 0 ≤ κ) (enough : β * (η - 1) ≤ (c - 1) * η - z)
    (fast : (c - 1) * η + (c - 1) * β * (η - 1) ≤ (1 + γ) * z) (batch : Batch W β)
    (complement : Complement W γ) (joined : JoinedComplement W (c * z) κ) :
    JoinedComplement W η κ := by
  have interval : IntervalTime W η (c * z) :=
    interval_by_complementation hc hβ (by linarith) hη hz enough fast batch complement
  -- Hide each string with the same h, and guess its intervals. The statement that they are all
  -- correct is in the class U(x, c z x).
  exact joined_by_hiding hc hη hη3 (by positivity) hκ interval joined

/-! ## The main theorem -/

/-- Every algorithm admits all the improvements. The last two are proved in
`FullExponent/FasterBatches.lean`. -/
theorem Algorithm.improvements (W : Algorithm c) (hc : 1 ≤ c) :
    Improvements c (Speedup W) (Complement W) (Batch W) (JoinedComplement W) where
  speedup_one := speedup_one
  complement_one := complement_one hc
  batch_of_speedup {ν γ} _ hγ :=
    batch_of_speedup hc (by linarith) (mul_div_cancel₀ ν (one_pos.trans_le hγ).ne').ge
  speedup_of_batch := speedup_of_batch hc
  complement_of_batch := complement_of_batch hc
  less_time hβ hγ hη hη3 hz hκ := less_time hc hβ hγ hη hη3 hz (by linarith)
  joined_of_complement hγ _ :=
    complement_on_pairs (by linarith) hc (mul_div_cancel₀ c (one_pos.trans_le hγ).ne').ge
  batch_of_joined _ hη hκ := batch_by_sequences hc hη.le hκ (mul_div_cancel₀ _ hη.ne').ge

/-- **Every algorithm with an exponent from 1.9 up to c* = 1.90879… is refuted.** -/
theorem noAlgorithm_of_lt_cStar (large : (1.9 : ℝ) ≤ c) (below : c < cStar) : NoAlgorithm c := by
  intro W
  have hc : 1 ≤ c := by exact_mod_cast (by linarith : (1 : ℝ) ≤ c)
  -- The algorithm has a speedup with ν < 1/c,
  obtain ⟨ν, nonneg, fast, speedup⟩ := (W.improvements hc).reach_fast_speedup large below
  -- which refutes it.
  exact refuted_of_speedup nonneg fast speedup

/-- Every real number below c* is exceeded by such a rational exponent. -/
theorem noAlgorithm_below_cStar : ∀ c < cStar, ∃ q : ℚ, 0 < q ∧ c < q ∧ NoAlgorithm q := by
  intro c below
  obtain ⟨q, above, below⟩ :=
    exists_rat_btwn (max_lt below (by linarith [value_cStar.1] : 1.9 < cStar))
  obtain ⟨above, large⟩ := max_lt_iff.1 above
  exact ⟨q, Rat.cast_pos.1 (by linarith : (0 : ℝ) < q), above, noAlgorithm_of_lt_cStar large.le below⟩

end SatTimeSpace
