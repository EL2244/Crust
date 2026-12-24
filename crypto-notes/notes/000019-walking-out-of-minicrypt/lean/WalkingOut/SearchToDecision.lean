import WalkingOut.Statements
import SearchToDecision.Main
import SearchToDecision.Sanity

/-!
# From search to decision (Section 8.4)

The companion note 000046 proves that whoever can recognize a masked copy of a random code can find the mask, at every rate and
with any success probability below 1. Here is the case that the paper quotes as Theorem 8.5. The main theorem needs only
its consequence for polynomial sizes (`masks_hide`), which we take directly from that note.
-/

namespace WalkingOut
open Complexity Cryptography Filter SearchToDecision
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] [Bits F] {n k : ℕ}

/-- The dimension at rate 1/2. -/
theorem floor_half_mul (n : ℕ) : ⌊(1 / 2 : ℝ) * n⌋₊ = n / 2 := by
  rw [one_div_mul_eq_div, Nat.floor_div_ofNat, Nat.floor_natCast]

/-- If the decision assumption fails, there is a distinguisher, and its advantage is at most 1. -/
theorem distinguishable_of_not_dce {S : ℕ} {ε : ℝ} (fails : ¬DCE F n k S ε) : Distinguishable F n k S ε ∧ ε ≤ 1 := by
  rw [DCE, indist_iff_advantage_le] at fails
  push Not at fails
  obtain ⟨D, size, gap⟩ := fails
  exact ⟨⟨D, by rwa [Nat.floor_natCast], gap.le⟩, gap.le.trans (advantage_le_one D)⟩

/-- **Theorem 8.5 (search to decision).** Take rate 1/2 and `r = 7` in the companion note's theorem. Then its solver
fails with probability `200 / q⁷ ≤ 0.01`, and its factor `(q n)^(3r)` is at most `(n / ε)^42`. -/
theorem search_to_decision : Statements.DecisionFromSearch := by
  intro F _ _ _ _ field
  obtain ⟨c, y, n₀, reduction⟩ := polynomial_loss F field (1 / 2) one_half_pos one_half_lt_one
  refine ⟨c + 42, y + 7, ?_⟩
  filter_upwards [eventually_ge_atTop (n₀ + card F + 7 ^ 2)] with n large S ε pos fails
  obtain ⟨distinguisher, le_one⟩ := distinguishable_of_not_dce fails
  have solver := reduction n (by omega) S 7 ε pos (by omega) (by omega) (by rwa [floor_half_mul])
  rw [floor_half_mul, show n / 2 + (y + 7) = (n + 2 * (y + 7)) / 2 by omega] at solver
  obtain ⟨A, size, succeeds⟩ := solver
  refine ⟨A, size.mono (Nat.floor_le_floor ?size), le_trans ?success succeeds⟩
  case size =>
    have n_le : (n : ℝ) ≤ n / ε := le_div_self n.cast_nonneg pos le_one
    have q_le : (card F : ℝ) ≤ n / ε := (Nat.cast_le.2 (by omega)).trans n_le
    calc (S + n) * (n / ε) ^ c * (card F * n) ^ (3 * 7)
      _ ≤ (S + n) * (n / ε) ^ c * (n / ε * (n / ε)) ^ (3 * 7) := by gcongr
      _ = (S + n) * (n / ε) ^ (c + 42) := by ring
  case success =>
    calc (99 / 100 : ℝ) ≤ 1 - 200 / 5 ^ 7 := by norm_num
      _ ≤ 1 - 200 / (card F : ℝ) ^ 7 := by gcongr; exact_mod_cast field

/-- **If code equivalence is hard, masks hide.** This is the companion note's corollary that the search assumption and
the decision assumption are the same. -/
theorem masks_hide [Faithful F] (field : 5 ≤ card F) (hard : SearchIsHard F (1 / 2) (99 / 100)) :
    Polynomially fun n S ε => DCE F n (n / 2) S ε := by
  have decision : DecisionIsHard F (1 / 2) :=
    (same_assumption F field _ _ one_half_pos one_half_lt_one (by norm_num) (by norm_num)).1.1 hard
  have hidden : Polynomially fun n S ε => DCE F n ⌊(1 / 2 : ℝ) * n⌋₊ S ε :=
    (decisionIsHard_iff_indistinguishable F).1 decision
  simpa only [floor_half_mul] using hidden

end WalkingOut
