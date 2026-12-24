import Superlinear.Statements
import Superlinear.Levels.AllLevels
import Superlinear.Levels.Overhead

/-! # Predictors would make data movement cheap (Part III)

Suppose that small signed sums can predict the inner product of a permuted list with another list, even with a
correlation that is exponentially small. Then we can permute long arrays at a cost for each bit that hardly depends on
the address length. Part II says that this is impossible, and Theorem 16.2 follows.

`Predictors/Butterfly.lean` states the theorem. (`Predictors/ExactParity.lean` belongs to its applications.)

The proof is a recursion on the address length. `Oracles.lean` sets up its language, programs with negative
probabilities and an oracle, and shows that a cheap approximation can be treated as an exact oracle.

`Routing/` builds the ordinary tools from an oracle for permutations (Section 17).

| Tool | Theorem | Files in `Routing/` |
|-|-|-|
| permuting, counting, send-receive | | `Letters`, `Ranks`, `Tools` |
| permuting gives the other two | `Multiprefix.of_permutes` | `Scan`, `CountingSort`, `RadixSort` |
| a few words travel far | `sendsSparsely` | `LightArrays`, `Sparse` |
| most words follow simple offsets | `exists_partial_routing` | `Bins`, `Hop`, `ThreeHops`, `Transport`, `Delivery` |
| all words do | `routing_in_three_hops` | `Envelopes`, `Exceptions` |
| longer arrays, at a polynomial cost | `Multiprefix.longer` | `LongerArrays` |

`Levels/` is the recursion itself (Sections 18 and 19.2).

| Step | Theorem | Files in `Levels/` |
|-|-|-|
| masks come from short seeds | `GoodCodes.generator` | `SmallBias`, `Bilinear`, `Codes`, `Generators` |
| signed terms make up for them | `nearlyUniform_smooths` | `SignedMeasure` |
| the predictor is adapted to a layer | `predicts_of_keys` | `Cells`, `Keys`, `Switches`, `Copies`, `Predictor` |
| it permutes long words, up to a weight | `Predicts.weighted` | `Masks`, `Phase`, `Recovery`, `Layer` |
| a butterfly of layers permutes long arrays | `Weighted.butterfly` | `Layers` |
| two butterflies and a shift have a constant weight | `flatten` | `Flatten`, `Shift` |
| addresses grow `L` times, the cost by a constant | `Setting.approximation` | `Sizes`, `Approximation` |
| this can be repeated | `next_level`, `all_levels` | `Transfer`, `NextLevel`, `AllLevels` |
| the top level moves data | `Multiprefix.moves_data` | `Overhead` | -/

namespace Superlinear
open Filter Recursion

/-- **Lemma 19.3.** For a large power of two `L`, predictors at `J` levels give look-ups and translations with an
address length of at least `L ^ J` and the overhead `L ^ k`. The point is that `k` does not depend on `J`. The paper
states this for a range of lengths (compare `Multiprefix.moves_data`), and we pick the one multiple of 129 needed. -/
theorem cheap_data_movement_of_predictors (K : ℕ) : ∃ k, ∀ J, ∀ᶠ l : ℕ in atTop, ∀ L, L = 2 ^ l →
    (∀ j < J, PredictorAt K L j) →
    ∃ p ≥ L ^ J, 129 ∣ p ∧ LookupsHaveOverhead p (L ^ k) ∧ TranslationsHaveOverhead p (L ^ k) := by
  obtain ⟨e, levels⟩ := all_levels K
  obtain ⟨k, overhead⟩ : ∃ k, ∀ L, L ^ e * L ^ e * exactFactor L * L ^ 3 = L ^ k :=
    ⟨e + e + 145 + 3, fun L => by simp only [exactFactor, ← Nat.pow_add]⟩
  refine ⟨k, fun J => ?_⟩
  filter_upwards [levels J, eventually_isLarge] with l levels large L power predictors
  rw [← power] at large
  obtain ⟨O, N, removable, level⟩ := levels L power predictors
  -- The top level moves the data, at 129 times its own address length.
  have digits : 20 ≤ digitLength L := le_trans (by omega) (large.large.trans (le_digitLength L))
  have long : digitLength L ≤ L ^ J * digitLength L := Nat.le_mul_of_pos_left _ (Nat.pow_pos large.pos)
  have above : L ^ J ≤ L ^ J * digitLength L := Nat.le_mul_of_pos_right _ (by omega)
  have below := large.absorbs (L ^ J * digitLength L)
  exact ⟨129 * (L ^ J * digitLength L), by omega, dvd_mul_right _ _,
    level.multiprefix.moves_data removable level.batch large (by omega) (by omega) (by omega) (overhead L).le⟩

/-- **The contradiction (Section 19.3).** With enough levels, that overhead is a smaller power of the address length
than Theorem 7.8 allows. So for every large `L`, one of the levels has no predictor. -/
theorem NoCheapDataMovement.predictor_missing (expensive : NoCheapDataMovement) (K : ℕ) :
    ∃ J, ∀ᶠ l : ℕ in atTop, ∃ j < J, ¬PredictorAt K (2 ^ l) j := by
  obtain ⟨δ, pos, expensive⟩ := expensive
  obtain ⟨p₀, expensive⟩ := eventually_atTop.1 expensive
  obtain ⟨k, cheap⟩ := cheap_data_movement_of_predictors K
  obtain ⟨J, many⟩ := exists_nat_gt (k / δ)
  have levels : 0 < J := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) many)
  refine ⟨J, ?_⟩
  filter_upwards [cheap J, eventually_ge_atTop p₀] with l cheap large
  have base : l < 2 ^ l := Nat.lt_two_pow_self
  generalize 2 ^ l = L at cheap base ⊢
  by_contra none
  obtain ⟨p, long, multiple, lookups, translations⟩ := cheap L rfl fun j hj => not_not.1 fun h => none ⟨j, hj, h⟩
  have longer := Nat.le_self_pow levels.ne' L
  refine not_le.2 (expensive p (by omega) multiple _ lookups translations) ?_
  calc ((L ^ k : ℕ) : ℝ) ≤ ((L ^ J : ℕ) : ℝ) ^ δ := by
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L.cast_nonneg]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) ((div_le_iff₀ pos).1 many.le)
    _ ≤ (p : ℝ) ^ δ := by gcongr

/-- Suppose that for every large power of two `L`, one of the pairs `d = L ^ a`, `w = L ^ j * d` with `j < J` has the
property `Q`. Then there is such a pair below every large `p`: take the largest `L` with `L ^ (J + a) ≤ p`. -/
theorem atSomeLength_of_levels {Q : ℕ → ℕ → Prop} {a J : ℕ} (two : 2 ≤ a)
    (levels : ∀ᶠ l : ℕ in atTop, ∃ j < J, Q ((2 ^ l) ^ a) ((2 ^ l) ^ j * (2 ^ l) ^ a)) :
    AtSomeLength ((J + a : ℕ) : ℝ)⁻¹ Q := by
  obtain ⟨l₀, levels⟩ := eventually_atTop.1 levels
  have span : 0 < J + a := by omega
  refine eventually_atTop.2 ⟨2 ^ ((l₀ + 1) * (J + a)), fun p large => ?_⟩
  have nonzero : p ≠ 0 := ((Nat.two_pow_pos _).trans_le large).ne'
  obtain ⟨l, large, below, above⟩ : ∃ l, l₀ + 1 ≤ l ∧ (J + a) * l ≤ p.log2 ∧ p.log2 < (J + a) * (l + 1) :=
    ⟨_, (Nat.le_div_iff_mul_le span).2 ((Nat.le_log2 nonzero).2 large), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ span⟩
  obtain ⟨j, hj, property⟩ := levels l (by omega)
  simp only [← Nat.pow_mul, ← Nat.pow_add] at property
  have fits : 2 ^ (l * j + l * a) ≤ p := (Nat.le_log2 nonzero).1 (by linarith [Nat.mul_le_mul_left l hj.le])
  have root : p ≤ (2 ^ (l * a)) ^ (J + a) := by
    have longer : l + 1 ≤ l * a := by have := Nat.mul_le_mul_left l two; omega
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact ((Nat.log2_lt nonzero).1 (above.trans_le (Nat.mul_le_mul_left _ longer))).le
  refine ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _), fits, property⟩
  refine (Real.rpow_le_rpow p.cast_nonneg (Nat.cast_le.2 root) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow _ (J + a), Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) span.ne']

/-- **Theorem 16.2**, from Theorem 7.8. -/
theorem NoCheapDataMovement.signedPredictorBound (expensive : NoCheapDataMovement) : SignedPredictorBound := by
  intro K
  obtain ⟨a, two, digits⟩ := digitLength_eq_pow
  obtain ⟨J, missing⟩ := expensive.predictor_missing K
  simp only [PredictorAt, not_not, digits] at missing
  exact ⟨_, inv_pos.2 (Nat.cast_pos.2 (by omega)), atSomeLength_of_levels two missing⟩

end Superlinear
