import SatTimeSpace.HidingTheInput
import SatTimeSpace.FullExponent.FasterBatches
/-!
# Less time under the universal quantifier (Lemma 10.1)

Complementation inside an interval, and hiding many strings with the same function h.
-/
namespace SatTimeSpace.Joining

open Lists Hiding
variable {α : Type} [Enc α] [Data α] {c : ℚ} {W : Algorithm c}

/-! ## Inside an interval -/

/-- Guess 2^z more configurations in an interval. If each part is verified in time 2^(γ z), then
complementation verifies the interval in time 2^(c z). -/
theorem interval_of_parts (hc : 1 ≤ c) {γ : ℚ} (hγ : 0 ≤ γ) (complement : Complement W γ)
    (M : Machine α) {g : α → Tree} {x r k z : α → ℕ} (hg : PolyTime g) (hz : Small z)
    (long : ∀ p, x p ≤ z p)
    (onePart : SingleValued W (fun p : α × List ℕ => g p.1)
      (fun p => IntervalCorrect M x r (k p.1) p) (fun p => γ * (z p.1 : ℚ))) :
    SingleValued W (fun p : α × List ℕ => g p.1) (fun p => IntervalCorrect M x r (k p.1 + z p.1) p)
      (fun p => c * (z p.1 : ℚ)) := by
  have := M.size_small
  have allParts := complement (α × List ℕ) (fun p => g p.1)
    (fun p => rowDepth (z p.1) (M.size p.1 + 4)) (fun p => 2 ^ z p.1)
    (fun p => IntervalCorrect M x r (k p.1) p) (by pt) (by pt) (by pt)
    (fun p => Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))
    (onePart.mono (LogLe.of_le fun p => mul_rowDepth hγ _ _))
  have subroutine := (allParts.comp
    (φ := fun w : (((α × List ℕ) × BitArray × ℕ) × Tree × Bool) × BitArray => (w.1.1.1, w.2))
    (by pt)).mono (LogLe.smul (zero_le_one.trans hc) (LogLe.rowDepth (Small.poly (by pt))))
  -- To verify the result of the interval, guess the configurations and run the subroutine.
  refine interval_singleValued M (k := fun p => k p + z p) (n := fun p => c * (z p : ℚ)) ?_
  refine NTime.iff ?_ fun w => boundaries_iff M x r w.1.1 _ _ _ _ w.2 (long _) (cut_le _ _)
  exact NTime.guess_array (NTime.and (NTime.and (NTime.test (by unfold cut boundary; pt))
    (NTime.test_all (by unfold Copies boundary; pt) (by pt) (fun _ => le_rfl) (le_mul hc _)))
    subroutine) (by pt) ((LogLe.rowDepth (Small.poly (by pt))).trans (le_mul hc _))

omit [Data α] in
/-- An interval consists of 2^z' parts of 2^R batches of 2^y' segments. -/
theorem exists_parts (hc : 1 ≤ c) {β γ η y z : ℚ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hy : 0 ≤ y)
    (hz : 1 ≤ z) (fills : β * (η - 1) ≤ y) (oneBatch : c * y ≤ γ * z)
    (allBatches : (c - 1) * (η + y) ≤ (1 + γ) * z) {M : Machine α} {x r : α → ℕ} (hx : Small x)
    (hr : Small r) (block : ∀ p, (r p : ℚ) ≤ (η - 1) * x p)
    (time : (fun p => (M.clock p : ℚ)) ≼ fun p => c * ((x p : ℚ) + (r p + 5))) :
    ∃ R y' z' : α → ℕ, Small R ∧ Small y' ∧ Small z' ∧ (∀ p, x p ≤ z' p) ∧
      (∀ p, β * (r p : ℚ) ≤ (y' p : ℚ)) ∧ (∀ p, M.clock p ≤ r p + (R p + y' p + z' p + x p)) ∧
      ((fun p => (R p : ℚ) + c * (y' p : ℚ)) ≼ fun p => γ * (z' p : ℚ)) ∧
      (fun p => c * (z' p : ℚ)) ≼ fun p => c * z * (x p : ℚ) := by
  obtain ⟨z', hz', below, above⟩ := round_up hx (zero_le_one.trans hz)
  have scaled {a b : ℚ} (le : a ≤ b) (p) := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (x p))
  have parts (p) := mul_le_mul_of_nonneg_left (above p) hγ
  obtain ⟨R, y', hR, hy', fills, covers, cheap⟩ :=
    exists_batches (n := fun p => γ * (z' p : ℚ)) hc hβ hy fills hx hr hz' block time
      (fun p => by linarith [scaled oneBatch p, parts p])
      fun p => by linarith [scaled allBatches p, parts p, above p]
  refine ⟨R, y', z', hR, hy', hz', fun p => ?_, fills, covers, cheap, LogLe.of_rat 0 c fun p => ?_⟩
  · have : (x p : ℚ) ≤ z' p := by linarith [scaled hz p, above p]
    exact_mod_cast this
  · linarith [mul_le_mul_of_nonneg_left (below p) (zero_le_one.trans hc)]

/-! ## Many strings -/

omit [Data α] in
/-- The equivalence (8.2) for 2^u strings at once. One h is good for all of them, and `Ys` is the
concatenation of their arrays Y. -/
theorem all_hold_iff {M : Machine α} {x r : α → ℕ} {p : α} {Xs : BitArray} {P : ℕ → Prop}
    (decides : ∀ j, DecidesOnEveryEncoding M x r p (subarray (x p) j Xs) (P j)) {k : ℕ}
    (long : M.clock p ≤ r p + (k + x p)) (u : ℕ) :
    letI length := rowDepth (x p) (M.size p + 4)
    (∀ j < 2 ^ u, P j) ↔ ∃ h : List ℕ, sz h ≤ descriptionSize M x r p ∧
      ∃ Ys : BitArray, Ys.logLength = length + u ∧
        (∀ j < 2 ^ u, ∀ i < 2 ^ x p, Ends M x p (subarray length j Ys) ∧
          Copies (M.size p) (subarray length j Ys) i (Xs.bit (j * 2 ^ x p + i))) ∧
        (Ys.logLength = length + u ∧ ∀ j < 2 ^ u, ∀ i < 2 ^ x p,
          IntervalCorrect M x r k (p, h) (subarray length j Ys) i) := by
  have each (j h) := (accepting_iff (decides j) long h).symm.trans
    (accepting_iff_intervals M x r p h (subarray (x p) j Xs).bit k)
  constructor
  · intro holds
    obtain ⟨h, short, alive⟩ := exists_good_function M x r p
    obtain ⟨Ys, length, valid⟩ :=
      exists_concatenation _ u _ fun j hj => (each j h).1 ⟨holds j hj, alive _ _⟩
    exact ⟨h, short, Ys, length,
      fun j hj i hi => ⟨(valid j hj).1.1, subarray_bit Xs hi ▸ (valid j hj).1.2 i hi⟩,
      length, fun j hj => (valid j hj).2.2⟩
  · intro ⟨h, _, Ys, _, framed, _, correct⟩ j hj
    exact ((each j h).2 ⟨_, rfl, ⟨(framed j hj 0 (Nat.two_pow_pos _)).1,
      fun i hi => (subarray_bit Xs hi).symm ▸ (framed j hj i hi).2⟩, rfl, correct j hj⟩).1

/-- Hiding each string and guessing its intervals replaces the time 2^(η x) under the universal
quantifier by the time 2^(n x) for one interval. -/
theorem joined_by_hiding (hc : 1 ≤ c) {η n κ : ℚ} (hη : 1 ≤ η) (hη3 : η ≤ 3) (hn : 0 ≤ n)
    (hκ : 0 ≤ κ) (interval : IntervalTime W η n) (joined : JoinedComplement W n κ) :
    JoinedComplement W η κ := by
  intro α _ _ g x u I Q hg hx hu hI hIx long hQ
  obtain ⟨M, r, K, hr, block, time, decides⟩ := slowdown_after_composition hc hη hη3 hg hx hI hIx hQ
  obtain ⟨k, covers, oneInterval⟩ := interval α M g x r hg hx hr block time
  have := M.size_small
  have := M.start_pt
  have := M.ans_pt
  -- The arrays Y are hardly longer than the strings, so the hypothesis applies to them.
  have rows : Poly fun p => M.size p + 4 := Small.poly (by pt)
  have length := joined_rows_short (x := x) (u := u) rows
  have allIntervals := joined (α × List ℕ) (fun p => g p.1)
    (fun p => rowDepth (x p.1) (M.size p.1 + 4)) (fun p => u p.1) (fun p => 2 ^ x p.1)
    (fun p => IntervalCorrect M x r (k p.1) p) (by pt) (by pt) (by pt) (by pt)
    (fun p => Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))
    ((joined_rows_long hκ rows long).comp (φ := fun p : α × List ℕ => p.1) (by pt))
    (oneInterval.mono (LogLe.of_le fun p => mul_rowDepth hn _ _))
  have subroutine := (allIntervals.comp
    (φ := fun w : ((α × BitArray) × List ℕ) × BitArray => ((w.1.1.1, w.1.2), w.2)) (by pt)).mono
    (LogLe.smul (zero_le_one.trans hc)
      (length.comp (φ := fun w : ((α × BitArray) × List ℕ) × BitArray => w.1.1.1) (by pt)))
  have framed := all_pairs
    (ok := fun w : ((α × BitArray) × List ℕ) × BitArray => W.Correct (g w.1.1.1))
    (R := fun w j i =>
      letI p := w.1.1.1
      letI Y := subarray (rowDepth (x p) (M.size p + 4)) j w.2
      Ends M x p Y ∧ Copies (M.size p) Y i (w.1.1.2.bit (j * 2 ^ x p + i)))
    (x := fun w => x w.1.1.1) (u := fun w => u w.1.1.1)
    (n := fun w => c * ((x w.1.1.1 + u w.1.1.1 : ℕ) : ℚ)) (by pt) (by pt)
    (by unfold Ends Accepting Copies boundary; pt) (le_mul hc _)
  -- Guess h and the arrays, check their ends and their copies of the strings, and run the subroutine.
  refine NTime.congr ?_ K fun z N hN correct => and_congr_right fun _ =>
    all_hold_iff (fun j => decides z.1 (subarray (x z.1) j z.2) rfl fun l hl =>
      correct l (hl.trans (range_le hc (Nat.le_add_right _ _) hN z K))) (covers z.1) (u z.1)
  exact NTime.and (NTime.test (by pt)) (NTime.guess (NTime.guess_array (framed.and subroutine) (by pt)
    ((length.comp (φ := fun w : (α × BitArray) × List ℕ => w.1.1) (by pt)).trans (le_mul hc _)))
    (by unfold descriptionSize; pt))

end SatTimeSpace.Joining
