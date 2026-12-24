import Superlinear.Halving.Steps
import Superlinear.Bundles.FromGates
import Superlinear.Sums.Counters

/-! # From easy bundled sums to the pieces of an invariant sum

An invariant sum is `∑ τ, count (x, τ) / 2 ^ τ`, and its count is a bundled sum. If that is easy, it splits into small
pieces at every scale. We take the pieces at the scale `τ` and sum them over `τ`. The pieces have scales of `2 * w`
bits, where only `w` are allowed, so finally we drop the scales from `2 ^ w` on, whose weight is negligible. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- At the cost `g`, the budget yields what halving asks for: pieces of total size `S`, and an error of `1 / 2 ^ t.k`.
Six more units of bookkeeping are spent in this file. -/
structure Budget.Yields (t : Budget) (g S : ℕ) : Prop where
  /-- There is room for the bookkeeping. -/
  size : t.size + (g + 6) * t.unit ≤ S
  /-- The sums over auxiliary bits do not use up the accuracy. -/
  accurate : (g + 6) * t.unit ≤ t.accuracy
  /-- One unit of accuracy is enough in the end. -/
  error : t.k < t.unit
  /-- (Long scale) -/
  long : 2 * S ≤ 2 ^ t.w

section
variable {G X : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits X]
  {t : Budget} {A : Translations G X} {g S : ℕ}

/-- A scale has no more bits than a unit has gates, and there are fewer pieces than gates or scales. -/
theorem Budget.Yields.small (yields : t.Yields g S) (sites : t.Allows G) :
    t.w ≤ t.unit ∧ g + 6 * t.unit ≤ S ∧ g < 2 ^ t.w := by
  have scale : t.w ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Easy.counter_costs sites).2.1
  have pieces : g + 6 * t.unit ≤ S := by linarith [yields.size, Nat.le_mul_of_pos_right g t.unit_pos, t.size.zero_le]
  exact ⟨scale, pieces, by have := yields.long; have := t.unit_pos; omega⟩

/-- Summing the pieces of an easy count over its scale. -/
theorem Easy.sum_over_scales {count : X × Word t.w → ℝ}
    (easy : Easy t (A.prod (common G (Word t.w))) g (fun _ => True) count)
    (sites : t.Allows G) (yields : t.Yields g S) :
    Splits (IsInvariantSum A (2 * t.w) t.k S) g (1 / 2 ^ (t.k + 1)) (fun _ => True)
      fun x => ∑ τ, count (x, τ) / 2 ^ num τ := by
  obtain ⟨scale, -, pieces⟩ := yields.small sites
  refine Splits.map easy (fun piece x => ∑ τ : Word t.w, piece ((x, τ), bin _ (num τ))) (fun _ _ _ => sum_add_distrib)
    le_rfl (fun piece isSum => ?size) fun piece near x _ => ?error
  case size =>
    obtain ⟨fewer, _, _⟩ := Easy.counter_costs sites
    have atScale := isSum.comp (B := A.prod (common G (Word t.w))) (g := fun p => (p, bin _ (num p.2))) (t := 0)
      (by gates) fun _ _ => rfl
    exact atScale.sum_common.mono (by lengths; linarith [yields.size, Nat.mul_le_mul_right (Fintype.card G) fewer])
  case error =>
    -- Every scale of `w` bits lies in the range in which the pieces are valid.
    have valid (τ : Word t.w) : num τ + g * 2 ^ t.w < 2 ^ (2 * t.w) := by
      rw [Nat.two_mul, pow_add]
      linarith [num_lt τ, Nat.mul_le_mul_right (2 ^ t.w) (show g + 1 ≤ 2 ^ t.w from pieces)]
    have each (τ : Word t.w) := near ((x, τ), bin _ (num τ))
    simp only [fun τ => num_bin (Nat.lt_of_add_right_lt (valid τ)), valid, and_self, forall_const] at each
    refine (NearModOne.sum each).mono ?_
    rw [card_word, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← pow_add]
    exact magnified_error (by linarith [yields.accurate, yields.error, t.unit_pos])

/-- Cutting the scales of the pieces down to `w` bits at most doubles the error. -/
theorem Splits.shorten_scales {F : X → ℝ}
    (splits : Splits (IsInvariantSum A (2 * t.w) t.k S) g (1 / 2 ^ (t.k + 1)) (fun _ => True) F) (sites : t.Allows G)
    (yields : t.Yields g S) : Splits (IsInvariantSum A t.w t.k S) g (1 / 2 ^ t.k) (fun _ => True) F := by
  obtain ⟨scale, size, pieces⟩ := yields.small sites
  have shortened (piece : X → ℝ) (isSum : IsInvariantSum A (2 * t.w) t.k S piece) :
      Splits (IsInvariantSum A t.w t.k S) 1 (1 / 2 ^ (t.w + (t.k + 1))) (fun _ => True) piece := by
    obtain ⟨short, isSum, close⟩ := isSum.truncate (w := t.w) (by omega)
    refine .single isSum fun x _ => .of_abs ((close x).trans ?_)
    rw [← mul_div_assoc, ← pow_add]
    exact magnified_error (by have := yields.long; have := yields.error; omega)
  refine (splits.bind (by positivity) shortened).mono (fun _ h => h) (by omega) ?_
  have few : (g : ℝ) ≤ 2 ^ t.w := by exact_mod_cast pieces.le
  calc _ ≤ 1 / 2 ^ (t.k + 1) + (2 : ℝ) ^ t.w * (1 / 2 ^ (t.w + (t.k + 1))) := by gcongr
    _ ≤ 1 / 2 ^ (t.k + 1) + 1 / 2 ^ (t.k + 1) := add_le_add le_rfl ((mul_one_div ..).trans_le (magnified_error le_rfl))
    _ = 1 / 2 ^ t.k := by ring

end

/-- **Where the stages begin.** An invariant sum with `2 ^ (k + h)` sites of `2 ^ n` gates splits into small pieces, if
the bundled sums with twice as many bits are easy. Its scale, and each site's share of its input, have at most `2 ^ y`
bits, and this is at most `2 ^ (n - h) / 64`. -/
theorem IsInvariantSum.splits_of_easy {t : Budget} {K d k n h y g S : ℕ} {F : (Word K → Word d) → ℝ}
    (isSum : IsInvariantSum (arrays _ _) t.w (k + h) (2 ^ (n + (k + h))) F)
    (easy : t.BundlesAreEasy (dim := k) (bundles := 2 ^ (n + 1)) (thickness := 2 ^ h) (reads := 1) (cost := g))
    (input : 2 ^ K * d ≤ 2 ^ (y + (k + h))) (scale : t.w ≤ 2 ^ y) (short : y + h + 6 ≤ n) (sites : t.Allows (Word k))
    (yields : t.Yields g S) : Splits (IsInvariantSum (arrays _ _) t.w t.k S) g (1 / 2 ^ t.k) (fun _ => True) F := by
  obtain ⟨β, count, s, injective, size, isCount, value⟩ := isSum
  have gates : s ≤ 2 ^ n := Nat.le_of_mul_le_mul_right (by rwa [← pow_add]) (Nat.two_pow_pos (k + h))
  have columns := hasColumns_input (d := d) (w := t.w) (ρ := 2 ^ y) injective (by rwa [card_word, card_word, ← pow_add])
  have bundled := (isCount.mono gates).bundle_of_short_columns (y := y + 1) columns (by rw [pow_succ]; omega) (by omega)
  have splits := (Easy.sum_over_scales (A := ((arrays _ _).restrict β).restrict (remaining (joinSites k h)))
    (easy _ _ count bundled) sites yields).shorten_scales sites yields
  rw [funext value]
  exact splits.mono (fun _ piece => .of_restrict injective (.of_restrict (remaining_injective _) piece)) le_rfl le_rfl

end Superlinear
