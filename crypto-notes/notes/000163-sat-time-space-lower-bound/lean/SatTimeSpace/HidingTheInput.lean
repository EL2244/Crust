import SatTimeSpace.SpeedupAndBatches
import SatTimeSpace.HidingTheInput.Restriction.Runs
import SatTimeSpace.HidingTheInput.Composition.Or
import SatTimeSpace.HidingTheInput.Composition.Replay
import SatTimeSpace.HidingTheInput.Composition.Intervals
/-!
# Hiding the input (Section 8)

This is the central step: batch evaluation improves complementation.

Speedups need a short input, and the input does not get shorter when the computation does. So each
input bit is replaced by the OR of a block. This does not increase the nondeterministic time, and
the machine that the slowdown produces is correct on *every* string with the given ORs. Once that
machine is fixed, each bit is hidden at a pseudorandom position in a block of zeros. A machine with
little memory cannot find the hidden bits much faster than by scanning. For some choice of the
positions, every segment of its run therefore reads few of them, and is a computation on a short
input.

`HidingTheInput/Constructions.lean` defines OR, h, Z_h(X), the segment map and the intervals.
Section 8.1, the restriction lemma, is in the folder `HidingTheInput/Restriction`, and this file
follows Sections 8.2 and 8.3. An array of about 2^x rows of size S has 2^(rowDepth x S) bits.
-/
namespace SatTimeSpace

open Lists Hiding

/-! ## Slowdown after composition with OR -/

variable {α : Type} [Enc α] [Data α] {c β γ η : ℚ} {W : Algorithm c}

/-- **The slowdown for a composed predicate.** Let `∀ i < I, Q X i` be in the class U(x, η x), and
let r be (η - 1) x, rounded down. One deterministic machine decides it from Z_h(X), for every h, in
time about 2^(c η x). This is the time that the slowdown gives without composition. -/
theorem slowdown_after_composition (hc : 1 ≤ c) (hη : 1 ≤ η) (hη3 : η ≤ 3) {g : α → Tree}
    {x I : α → ℕ} {Q : α → BitArray → ℕ → Prop} (hg : PolyTime g) (hx : Small x) (hI : PolyTime I)
    (hIx : ∀ p, I p ≤ 2 ^ x p) (hQ : SingleValued W g Q fun p => η * (x p : ℚ)) :
    ∃ (M : Machine α) (r : α → ℕ) (K : ℕ), Small r ∧ (∀ p, (r p : ℚ) ≤ (η - 1) * x p) ∧
      ((fun p => (M.clock p : ℚ)) ≼ fun p => c * ((x p : ℚ) + (r p + 5))) ∧
      ∀ p (X : BitArray), X.logLength = x p → (∀ j ≤ K * (x p + lg p), W.Correct (g p) j) →
        DecidesOnEveryEncoding M x r p X (∀ i < I p, Q p X i) := by
  obtain ⟨r, hr, below, above⟩ : ∃ r : α → ℕ, Small r ∧ (∀ p, (r p : ℚ) ≤ (η - 1) * x p) ∧
      ∀ p, (η - 1) * x p ≤ (r p : ℚ) + 1 :=
    ⟨fun p => ⌊(η - 1) * x p⌋₊, by pt, fun _ => Nat.floor_le (by bound),
      fun _ => (Nat.lt_floor_add_one _).le⟩
  -- Padding is free: the composed predicate takes linear time in the length of Z.
  have linear : (fun z : α × BitArray × ℕ => η * (x z.1 : ℚ)) ≼
      fun z => ((x z.1 + (r z.1 + 5) : ℕ) : ℚ) :=
    LogLe.of_le fun z => by push_cast; linarith [above z.1]
  -- Apply the slowdown to it.
  obtain ⟨M, K, time, decides⟩ := slowdown hc W g (fun p => x p + (r p + 5)) I
    (fun p => x p + (r p + 5)) (fun p Z i => Q p (orBlocks (x p) (r p + 5) Z) i) hg (by pt) hI (by pt)
    (fun p => (hIx p).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) (LogLe.refl _)
    ⟨compose_with_or (ok := fun p => W.Correct (g p)) (u := fun p => r p + 5) hx (by pt)
        (hQ.1.mono linear),
      compose_with_or (ok := fun p => W.Correct (g p)) (u := fun p => r p + 5)
        (Q := fun p A i => ¬ Q p A i) hx (by pt) (hQ.2.mono linear)⟩
  refine ⟨M, r, 6 * K, hr, below, time.trans (LogLe.of_le fun p => by push_cast; exact le_rfl),
    fun p X hX correct h T hT => ?_⟩
  have short : r p ≤ 2 * x p := by
    have : (r p : ℚ) ≤ 2 * x p := (below p).trans (by gcongr; linarith)
    exact_mod_cast this
  have := one_le_lg p
  -- The machine is correct on every Z, in particular on Z_h(X), whose OR is X.
  have decides := decides p (hide h (readLimit M p * x p) (r p + 5) (x p) X.bit) rfl
    (fun j hj => correct j (hj.trans (by
      rw [Nat.mul_comm 6 K, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)))) T hT
  simpa only [orBlocks_hide h _ _ hX] using decides

omit [Data α] in
/-- For some h the run is never abandoned, whatever X is. Apply the restriction lemma to the segments
from all configurations of `M`. -/
theorem exists_good_function (M : Machine α) (x r : α → ℕ) (p : α) :
    ∃ h : List ℕ, sz h ≤ descriptionSize M x r p ∧
      ∀ X t, ((segment M x r (p, h) X)^[t] (M.start p, false)).2 = false := by
  obtain ⟨starts, few, all⟩ := exists_all_data (σ := Tree) (M.size p)
  obtain ⟨h, length, short, good⟩ := segments_read_little (M.addr p) (M.step p) starts (x p) (r p)
    (readLimit M p) (Nat.le_add_left _ _)
    (few.trans (Nat.pow_le_pow_right (by decide) (by unfold readLimit; omega)))
  refine ⟨h, sz_numbers length.le short, fun X t => ?_⟩
  induction t with
  | zero => rfl
  | succ t alive =>
    have fits := segments_fit M x r (p, h) X t (C := (M.start p, false)) (M.start_le p)
    rw [Function.iterate_succ_apply']
    exact Bool.or_eq_false_iff.2 ⟨alive, decide_eq_false (Nat.not_le.2 (good X _ (all _ fits)))⟩

omit [Data α] in
/-- Unless the run is abandoned, the segments follow the machine on Z_h(X). So no h leads to a false
acceptance. -/
theorem accepting_iff {M : Machine α} {x r : α → ℕ} {p : α} {X : BitArray} {P : Prop}
    (decides : DecidesOnEveryEncoding M x r p X P) {k : ℕ} (long : M.clock p ≤ r p + k)
    (h : List ℕ) :
    letI last := (segment M x r (p, h) X.bit)^[2 ^ k] (M.start p, false)
    Accepting M p last ↔ P ∧ last.2 = false :=
  and_congr_left fun alive =>
    (congrArg (M.ans p · = true) (segments_follow (2 ^ r p) (2 ^ k) _ alive)).to_iff.trans
      (decides h (2 ^ r p * 2 ^ k) (Nat.pow_add .. ▸ Nat.pow_le_pow_right (by decide) long))

omit [Data α] in
/-- **Lemma 8.3: h may be guessed.** `P` holds if and only if, for some h, the segments lead to an
accepting configuration. -/
theorem holds_iff_segments {M : Machine α} {x r : α → ℕ} {p : α} {X : BitArray} {P : Prop}
    (decides : DecidesOnEveryEncoding M x r p X P) {k : ℕ} (long : M.clock p ≤ r p + k) :
    P ↔ ∃ h : List ℕ, sz h ≤ descriptionSize M x r p ∧
      Accepting M p ((segment M x r (p, h) X.bit)^[2 ^ k] (M.start p, false)) := by
  obtain ⟨good, short, alive⟩ := exists_good_function M x r p
  exact ⟨fun holds => ⟨good, short, (accepting_iff decides long good).2 ⟨holds, alive _ _⟩⟩,
    fun ⟨h, _, accepts⟩ => ((accepting_iff decides long h).1 accepts).1⟩

/-- **Lemma 8.4: segments are verified in batches.** If y ≥ β r, the result of 2^(R + y) consecutive
segments is verified in nondeterministic time 2^(R + c y), for every h. -/
theorem segments_in_batches {τ : Type} [Enc τ] (hc : 1 ≤ c) (batch : Batch W β) (M : Machine α)
    {g : α → Tree} {x r R y : α → ℕ} {π : τ → α × List ℕ} {X : τ → ℕ → Bool}
    {C : τ → Tree × Bool} (hg : PolyTime g) (hx : Small x) (hr : Small r) (hR : Small R) (hy : Small y)
    (hπ : PolyTime π) (hX : PolyTime2 X) (hC : PolyTime C) (hs : ∀ z, sz (C z).1 ≤ M.size (π z).1)
    (fills : ∀ p, β * (r p : ℚ) ≤ (y p : ℚ)) :
    NTime (fun w : τ × Tree × Bool => W.Correct (g (π w.1).1))
      (fun w => (segment M x r (π w.1) (X w.1))^[2 ^ (R (π w.1).1 + y (π w.1).1)] (C w.1) = w.2)
      (fun w => (R (π w.1).1 : ℚ) + c * (y (π w.1).1 : ℚ)) := by
  have := M.size_small
  have : Small (rowSize M x) := by unfold rowSize; pt
  have listing : ∀ p, ((R p + y p : ℕ) : ℚ) ≤ (R p : ℚ) + c * (y p : ℚ) := fun p => by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (y p))]
  -- On h, a configuration and a guess of the hidden bits, a segment is a computation that does not
  -- depend on X. This is the paper's function J. Evaluate it in batches.
  have replayed := batch (α × List ℕ) (Tree × List ℕ) (Tree × List ℕ)
    ((τ × Tree × Bool) × BitArray) (fun p => g p.1) (fun p => r p.1) (fun p => R p.1) (fun p => y p.1)
    (fun p => rowSize M x p.1) (fun p => 2 ^ (R p.1 + y p.1))
    (fun q => M.size q.1.1 + sz q.2.1 + readLimit M q.1.1 * (2 * x q.1.1 + 1) + 1)
    (fun q => (q.2.1, [])) (fun q => hiddenStep M x r q.1 fun i => decide (i ∈ q.2.2))
    (fun w => π w.1.1)
    (fun w j =>
      letI row : Row := w.2.row (rowSize M x (π w.1.1).1) j
      ((row.1.1, row.2.1), row.2.2))
    (by pt) (by pt) (by pt) (by pt) (by pt) (by pt) (by pt) (by pt) (hiddenStep_pt M x r hx hr)
    (by pt) (by pt)
    (fun q j _ => by
      obtain ⟨fits, few, short⟩ := hiddenStep_short M x r q.1 (fun i => decide (i ∈ q.2.2)) j q.2.1
      exact Nat.succ_le_succ (Nat.add_le_add (fits.trans (by omega)) (sz_numbers few short)))
    (fun _ => le_rfl) (LogLe.of_le fun p => fills p.1)
  -- Guess these data for every segment, and compare the guessed bits with X.
  refine NTime.iff ?_ fun w => segments_iff M x r (π w.1) (X w.1) _ w.2 (hs w.1)
  refine NTime.guess_array (NTime.and (NTime.and (NTime.test (by pt))
    (NTime.test_all (by unfold Consistent; pt) (by pt) (fun _ => le_rfl)
      (LogLe.of_le fun _ => listing _))) replayed) (by pt)
    ((LogLe.rowDepth (Small.poly (by pt))).trans (LogLe.of_le fun _ => listing _))

/-- The same for an interval between two guessed configurations, whether it is correct or not. -/
theorem interval_in_batches (hc : 1 ≤ c) (batch : Batch W β) (M : Machine α) {g : α → Tree}
    {x r R y : α → ℕ} (hg : PolyTime g) (hx : Small x) (hr : Small r) (hR : Small R) (hy : Small y)
    (fills : ∀ p, β * (r p : ℚ) ≤ (y p : ℚ)) :
    SingleValued W (fun p : α × List ℕ => g p.1) (fun p => IntervalCorrect M x r (R p.1 + y p.1) p)
      (fun p => (R p.1 : ℚ) + c * (y p.1 : ℚ)) := by
  have := M.size_small
  exact interval_singleValued M (k := fun p => R p + y p) (n := fun p => (R p : ℚ) + c * (y p : ℚ))
    (segments_in_batches (τ := (α × List ℕ) × BitArray × ℕ) hc batch M (π := fun z => z.1)
      (X := fun z j => (boundary (M.size z.1.1) z.2.1 j).2)
      (C := fun z => cut (M.size z.1.1) (boundary (M.size z.1.1) z.2.1 z.2.2).1)
      hg hx hr hR hy (by pt) (by unfold boundary; pt) (by unfold cut boundary; pt)
        (fun _ => cut_le _ _) fills)

/-! ## Improving the complementation -/

/-- **Proposition 8.5: Batch(β) and Complement(γ) give Complement(η)**, if an interval has enough
segments to fill a batch, and is verified fast enough for Complement(γ) to apply. -/
theorem complement_of_batch (hc : 1 ≤ c) (hβ : 0 ≤ β) (hγ : 1 ≤ γ) (hη : 1 ≤ η) (hη3 : η ≤ 3)
    (enough : β * (η - 1) ≤ (c - 1) * η) (fast : (c - 1) * η + (c - 1) * β * (η - 1) ≤ γ)
    (batch : Batch W β) (complement : Complement W γ) : Complement W η := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  intro α _ _ g x I Q hg hx hI hIx hQ
  -- Compose with OR and apply the slowdown.
  obtain ⟨M, r, K, hr, block, time, decides⟩ := slowdown_after_composition hc hη hη3 hg hx hI hIx hQ
  have := M.size_small
  have := M.start_pt
  have := M.ans_pt
  -- In batches, whether one of the 2^x intervals is correct is computed in time 2^(γ x).
  obtain ⟨R, y, hR, hy, fills, covers, cheap⟩ := exists_batches (z := fun _ => 0)
    (n := fun p => γ * (x p : ℚ)) hc hβ (mul_nonneg hβ (sub_nonneg.2 hη)) le_rfl hx hr (by pt) block
    time (fun p => mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    fun p => by rw [Nat.cast_zero, sub_zero]; gcongr ?_ * _; linarith
  have oneInterval := (interval_in_batches hc batch M hg hx hr hR hy fills).mono
    (cheap.comp (φ := fun p : α × List ℕ => p.1) (by pt))
  -- So Complement(γ) verifies all of them in time 2^(c x).
  have allIntervals := complement (α × List ℕ) (fun p => g p.1)
    (fun p => rowDepth (x p.1) (M.size p.1 + 4)) (fun p => 2 ^ x p.1)
    (fun p => IntervalCorrect M x r (R p.1 + y p.1) p) (by pt) (by pt) (by pt)
    (fun p => Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))
    (oneInterval.mono (LogLe.of_le fun p => mul_rowDepth hγ0 _ _))
  have subroutine := (allIntervals.comp
    (φ := fun w : ((α × BitArray) × List ℕ) × BitArray => ((w.1.1.1, w.1.2), w.2)) (by pt)).mono
    (LogLe.smul hc0 (LogLe.rowDepth (Small.poly (by pt))))
  -- The predicate holds if and only if this is so for some h and Y. That is (8.2).
  have guessable (p X) length correct :=
    (holds_iff_segments (decides p X length correct) (k := R p + y p + x p) (covers p)).trans
      (exists_congr fun h => and_congr_right fun _ => accepting_iff_intervals M x r p h X.bit _)
  refine NTime.congr ?_ K fun z N hN correct => and_congr_right fun length =>
    guessable z.1 z.2 length fun j hj => correct j (hj.trans (range_le hc le_rfl hN z K))
  -- Guess them, check the two ends and the copy of X, and run the subroutine.
  exact NTime.and (NTime.test (by pt)) (NTime.guess (NTime.guess_array
    (NTime.and (NTime.and (NTime.test (by unfold Ends Accepting boundary; pt))
      (NTime.test_all (by unfold Copies boundary; pt) (by pt) (fun _ => le_rfl) (le_mul hc _)))
      subroutine)
    (by pt) ((LogLe.rowDepth (Small.poly (by pt))).trans (le_mul hc _)))
    (by unfold descriptionSize; pt))

end SatTimeSpace
