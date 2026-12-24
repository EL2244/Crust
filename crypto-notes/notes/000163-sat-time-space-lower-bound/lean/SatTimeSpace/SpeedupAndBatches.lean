import SatTimeSpace.Slowdown
import SatTimeSpace.SpeedupAndBatches.Lists
import SatTimeSpace.SpeedupAndBatches.Diagonalization
/-!
# Speedup and batches (Section 7)

The whole argument is an iteration on the exponents of three properties, which are defined in
`SpeedupAndBatches/ThreeProperties.lean`:

* `Speedup W ν`: T steps on a short input are verified in nondeterministic time T^ν;
* `Batch W β`: at least T^β such computations are verified in time T^((c - 1) β) each;
* `Complement W γ`: roughly, coNTIME(n^γ) ⊆ NTIME(n^c).

A speedup with ν < 1/c refutes the algorithm. Complementation improves the speedup, by way of
batches, from ν to c ν / (ν + γ). Hidden inputs are not used in this section.
-/
namespace SatTimeSpace

open Lists
variable {c ν β γ : ℚ} {W : Algorithm c}

/-! ## The starting point -/

/-- Speedup(1): verify the run step by step. -/
theorem speedup_one : Speedup W 1 := by
  intro α σ _ _ _ _ g a S start step _ ha hS hstart hstep space
  simpa only [one_mul] using NTime.iterate (ok := fun p => W.Correct (g p)) ha hS hstart hstep space

/-- Complement(1): apply the slowdown, and simulate the resulting machine. -/
theorem complement_one (hc : 1 ≤ c) : Complement W 1 := by
  intro α _ _ g x I Q hg hx hI hIx hQ
  obtain ⟨M, K, time, decides⟩ :=
    slowdown hc W g x I x Q hg hx hI hx hIx (LogLe.refl _) (by simpa only [one_mul] using hQ)
  have := M.start_pt
  have := M.addr_pt
  have := M.step_pt
  have := M.ans_pt
  have := M.clock_small
  have := M.size_small
  have simulated := NTime.iterate (ok := fun z : α × BitArray => W.Correct (g z.1))
    (a := fun z => M.clock z.1) (S := fun z => M.size z.1) (start := fun z => M.start z.1)
    (step := fun z C => M.step z.1 C (z.2.bit (M.addr z.1 C))) (by pt) (by pt) (by pt) (by pt)
    fun z j _ => M.run_short z.1 z.2.bit j
  have accepted := NTime.of_graph (ok := fun z : α × BitArray => W.Correct (g z.1))
    (n := fun z => (M.clock z.1 : ℚ)) (F := fun z => M.run z.1 z.2.bit (2 ^ M.clock z.1))
    (S := fun z => M.size z.1) (R := fun z C => z.2.logLength = x z.1 ∧ M.ans z.1 C = true)
    simulated (by pt) (fun _ => M.run_short ..) (by pt)
  refine (accepted.mono (time.comp (φ := fun z : α × BitArray => z.1) (by pt))).congr K
    fun z N hN correct => and_congr_right fun length => ?_
  exact (decides z.1 z.2 length (fun j hj => correct j (hj.trans (range_le hc le_rfl hN z K))) _
    le_rfl).symm

/-! ## The contradiction -/

/-- **Lemma 7.2: a speedup with c ν < 1 refutes the algorithm.** On formulas of size T the algorithm
runs for T^c steps, so its answer is verified in time T^(c ν), which is less than T. That
verification therefore fits into the formulas themselves. -/
theorem refuted_of_speedup (hν : 0 ≤ ν) (fast : c * ν < 1) (speedup : Speedup W ν) : Refuted W := by
  obtain ⟨K, L, diagonal⟩ := Diagonalization.contrary_formulas W hν fast speedup
  refine ⟨K, L, fun g long correct => ?_⟩
  -- There are two formulas, each of which is satisfiable exactly if the algorithm names the other.
  obtain ⟨la, F, large, small, below, contrary⟩ := diagonal g long correct
  -- They keep the promise, so the algorithm has to give the other answer.
  have opposite : W.answer g la F = !W.answer g la F :=
    correct la small large F below _ (by simp [contrary]) (by simp [contrary])
  exact Bool.not_ne_self _ opposite.symm

/-! ## Improving the speedup -/

/-- **Lemma 7.3: Speedup(ν) and Complement(γ) give Batch(β)** for β ≥ ν / γ. Divide the computations
into lists, and use complementation on each list. -/
theorem batch_of_speedup (hc : 1 ≤ c) (hγ : 0 ≤ γ) (hβ : ν ≤ γ * β) (speedup : Speedup W ν)
    (complement : Complement W γ) : Batch W β := by
  intro α ι σ τ _ _ _ _ _ _ _ g a R y Z H S start step π inst hg ha hR hy hZ hH hS hstart hstep hπ
    hinst space few long
  have time := list_time hγ hβ long
  -- By the speedup, whether one result is correct is computed in time 2^(ν a) ≤ 2^(γ y).
  have oneResult := result_singleValued speedup (α := α × ℕ) (β := α × ι) (g := fun q => g q.1)
    (a := fun q => a q.1) (by pt) (by pt) hS hstart hstep space (g' := fun p => g p.1)
    (a' := fun p => a p.1) (n := fun p => γ * (rowDepth (y p.1) (Z p.1) : ℚ))
    (fun p A i => (p.1, (A.row (Z p.1) i : ι × σ).1)) (fun p A i => (A.row (Z p.1) i : ι × σ).2)
    (by pt) (by pt) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ((time.comp (φ := fun p : α × ℕ => p.1) (by pt)).trans
      (LogLe.of_le fun p => mul_rowDepth hγ _ _))
  -- So complementation verifies a list of 2^y results in time 2^(c y).
  have oneList := complement (α × ℕ) (fun p => g p.1) (fun p => rowDepth (y p.1) (Z p.1))
    (fun p => min (2 ^ y p.1) (H p.1 - 2 ^ y p.1 * p.2)) _ (by pt) (by pt) (by pt)
    (fun p => min_le_of_left_le (Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))) oneResult
  -- List number k is guessed and compared with the input.
  have copied : NTime (fun w : (τ × ℕ) × BitArray => W.Correct (g (π w.1.1)))
      (fun w => ∀ i < min (2 ^ y (π w.1.1)) (H (π w.1.1) - 2 ^ y (π w.1.1) * w.1.2),
        sz (inst w.1.1 (2 ^ y (π w.1.1) * w.1.2 + i)) ≤ Z (π w.1.1) ∧
        w.2.row (Z (π w.1.1)) i = inst w.1.1 (2 ^ y (π w.1.1) * w.1.2 + i))
      (fun w => c * (rowDepth (y (π w.1.1)) (Z (π w.1.1)) : ℚ)) :=
    NTime.test_all (j := fun w => rowDepth (y (π w.1.1)) (Z (π w.1.1))) (by pt) (by pt)
      (fun w => min_le_of_left_le (Nat.pow_le_pow_right (by decide) (le_rowDepth _ _))) (le_mul hc _)
  let Correct (z : τ) (result : ι × σ) : Prop :=
    (step (π z, result.1))^[2 ^ a (π z)] (start (π z, result.1)) = result.2
  let Good (z : τ) := ListCorrect (Correct z) (inst z) (y (π z)) (Z (π z)) (H (π z))
  have guessed := NTime.guess_array (ok := fun z : τ × ℕ => W.Correct (g (π z.1)))
    (n := fun z => c * (rowDepth (y (π z.1)) (Z (π z.1)) : ℚ))
    (d := fun z => rowDepth (y (π z.1)) (Z (π z.1))) (R := fun z A => Good z.1 z.2 A)
    (copied.and (oneList.comp (φ := fun w : (τ × ℕ) × BitArray => ((π w.1.1, w.1.2), w.2)) (by pt)))
    (by pt) (le_mul hc _)
  have hZ' : Small fun z : τ × ℕ => Z (π z.1) := by pt
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  -- This is done for each of the 2^R lists.
  exact (NTime.all (ok := fun z : τ => W.Correct (g (π z))) (n := fun z => c * (y (π z) : ℚ))
    (R := fun z k => ∃ A : BitArray, A.logLength = rowDepth (y (π z)) (Z (π z)) ∧ Good z k A)
    (I := fun z => 2 ^ R (π z)) (j := fun z => R (π z))
    (guessed.mono (LogLe.smul hc0 (LogLe.rowDepth hZ'.poly))) (by pt) (fun _ => le_rfl)
    fun z => by positivity).iff fun z => lists_iff (Correct z) (inst z) (few (π z))

/-- **Lemma 7.4: Batch(β) gives Speedup(c β / (1 + β)).** Cut the computation into intervals, and
evaluate them as one batch. -/
theorem speedup_of_batch (hc : 1 ≤ c) (hβ : 0 ≤ β) (batch : Batch W β) :
    Speedup W (c * β / (1 + β)) := by
  have positive : 0 < 1 + β := by linarith
  rw [mul_div_assoc]
  intro α σ _ _ _ _ g a S start step hg ha hS hstart hstep space
  -- With x = β / (1 + β) and k = x a, the 2^k intervals of 2^(a - k) steps fill a batch.
  obtain ⟨k, hk, rounded, fewer, fills⟩ := exists_interval_count (x := β / (1 + β)) ha hβ
    (div_nonneg hβ positive.le) ((div_le_one positive).2 (by linarith))
    (by linarith [div_mul_cancel₀ β positive.ne'])
  have intervals := batch α σ σ ((α × σ) × BitArray) g (fun p => a p - k p) (fun _ => 0) k
    (fun p => 2 * S p + 1) (fun p => 2 ^ k p) (fun q => S q.1 + sz q.2) (fun q => q.2)
    (fun q C => boundedStep (step q.1) (S q.1) C) (fun w => w.1.1)
    (fun w j => (w.2.row (S w.1.1) j, w.2.row (S w.1.1) (j + 1)))
    hg (by pt) (by pt) hk (by pt) (by pt) (by pt) (by pt) (by unfold boundedStep; pt) (by pt) (by pt)
    (fun q j _ => boundedStep_le _ _ _ _) (fun p => by rw [Nat.zero_add]) fills
  have hS' : Small fun z : α × σ => S z.1 := by pt
  -- Guess the configurations between them. The time is 2^(c k).
  have guessed := NTime.guess_array (ok := fun z : α × σ => W.Correct (g z.1))
    (n := fun z => c * (k z.1 : ℚ)) (d := fun z => rowDepth (k z.1) (S z.1))
    (R := fun z A => (A.row (S z.1) 0 = start z.1 ∧ A.row (S z.1) (2 ^ k z.1) = z.2) ∧
      ∀ i < 2 ^ k z.1,
        sz ((A.row (S z.1) i, A.row (S z.1) (i + 1)) : σ × σ) ≤ 2 * S z.1 + 1 ∧
        (boundedStep (step z.1) (S z.1))^[2 ^ (a z.1 - k z.1)] (A.row (S z.1) i) = A.row (S z.1) (i + 1))
    ((NTime.test (by pt)).and (intervals.mono (LogLe.of_le fun w => by simp)))
    (by pt) ((LogLe.rowDepth hS'.poly).trans (le_mul hc _))
  refine (guessed.iff fun z => intervals_iff z.2 (fewer z.1) (space z.1)).mono
    (LogLe.of_le fun z => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rounded _) (zero_le_one.trans hc)

end SatTimeSpace
