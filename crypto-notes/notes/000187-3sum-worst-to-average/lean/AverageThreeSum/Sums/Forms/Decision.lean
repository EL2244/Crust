import AverageThreeSum.Cost.OneSided
import AverageThreeSum.Method.Solvers
import AverageThreeSum.Models.Legible
import AverageThreeSum.Sums.Forms.Suspects

/-!
# The cost of going from decision to search (Lemma 6.9)

A threshold `1 / Y` on the influence multiplies the cost `S` by `Y²`. For the right threshold, it multiplies the
probability `p` by `Y`, so that `S / p²` stays the same. The paper tries all powers of two. Since only exponents matter
here, finitely many powers of a small power of `N` are enough.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open scoped BigOperators

variable [Scale] [Model] {good : Set ℕ} {n T : ℕ → ℕ} {ι s x y e : ℝ}

/-- At each large `good` length, one of finitely many algorithms solves search with a target for lists of `n` elements
of `Γ`. The cost `S` and the probability `p` of each satisfy `S / p² ≤ N ^ (e + o(1))`. -/
def SearchesLists (good : Set ℕ) (n : ℕ → ℕ) (Γ : ℕ → Type) [∀ N, AddCommGroup (Γ N)] [∀ N, Finite (Γ N)]
    [∀ N, Stored (Γ N)] (e : ℝ) : Prop :=
  ByCases good fun case => ∃ s x, s + 2 * x ≤ e ∧ Searches case (fun N (I : Triple (n N)) => I.val) Γ s x

/-- A base `b` with `T ≤ b ^ k`, so small that one more factor `b` hardly changes the exponent. -/
theorem exists_small_base (grows : Grows T x) (lt : x < y) : ∃ (k : ℕ) (b : ℕ → ℕ) (β : ℝ),
    Param b ∧ Grows b β ∧ (k + 1) * β ≤ y ∧ (∀ N, 0 < b N) ∧ ∀ᶠ N in atTop, T N ≤ b N ^ k := by
  obtain ⟨k, large⟩ := exists_nat_gt (x / (y - x))
  have pos : (0 : ℝ) < k := (div_nonneg grows.nonneg (sub_pos.2 lt).le).trans_lt large
  have room : x / k < y / (k + 1) :=
    (div_lt_div_iff₀ pos (by linarith)).2 (by linarith [(div_lt_iff₀ (sub_pos.2 lt)).1 large])
  obtain ⟨β, above, below⟩ := exists_between room
  obtain ⟨b, param, size, long⟩ := exists_param_between ((div_nonneg grows.nonneg pos.le).trans above.le) below
  refine ⟨k, b, _, param, size, (mul_div_cancel₀ _ (by positivity)).le, fun N => (long N).1, ?_⟩
  filter_upwards [grows.le _ ((div_lt_iff₀ pos).1 above)] with N le
  rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast] at le
  exact_mod_cast le.trans (pow_le_pow_left₀ (by positivity) (long N).2 k)

variable [Param n]

open Classical in
/-- Finding the suspects takes one count for each position. -/
theorem fast_suspect [size : Grows n ι] (Y t : ℕ → ℕ) [Param Y] [Param t] [experiments : Grows t y] :
    Fast (ι + y) fun N (results : Fin (t N) → Fin (n N) → Prop) => Suspect (Y N) results := by
  have := size.nonneg
  have := experiments.nonneg
  have columns : Fast (ι + y) fun N (results : Fin (t N) → Fin (n N) → Prop) u i => results i u := Fast.of_local
  have count := Fast.countTrue (a := y) (fun N => Fin (t N)) fun N (agrees : Fin (t N) → Prop) i => agrees i
  exact (columns.each count).step fun N _ agreements (u : Fin (n N)) => t N * (3 + 4 * Y N) ≤ 8 * Y N * agreements u

variable {Γ : ℕ → Type} [∀ N, AddCommGroup (Γ N)] [∀ N, Stored (Γ N)] [∀ N, Numbered (Γ N)] [Index Γ] [Sized Γ 0]
  {D : ∀ N, WithTarget (Γ N) (n N) → Law Bool}

/-- An experiment is one call. -/
theorem samples_experiment [∀ N, Finite (Γ N)] [size : Grows n ι] (cost : Samples s D) (reads : ι ≤ s) :
    Samples s fun N => experiment (D N) := by
  have := size.nonneg
  have verdict : Samples s fun N (p : WithTarget (Γ N) (n N) × (Fin (n N) → Bool)) => verdictKeeping (D N) p.1 p.2 :=
    Samples.draw (cost.call fun N (p : (WithTarget (Γ N) (n N) × (Fin (n N) → Bool)) × (Fin (n N) → Γ N)) =>
      let (((h, σ), keep), fresh) := p
      (fun u => if keep u then h u else fresh u, σ))
  exact Samples.draw (verdict.step fun _ p verdict u => p.2 u = verdict)

variable (sub : Local fun N (p : Γ N × Γ N) => p.1 - p.2)
include sub

/-- One sort does the lookups for all the suspects. -/
theorem fast_completeSuspects [size : Grows n ι] (Y : ℕ → ℕ) [Param Y] [threshold : Grows Y y] :
    Fast (ι + 2 * y) fun N (p : WithTarget (Γ N) (n N) × (Fin (n N) → Prop)) => completeSuspects (Y N) p.1 p.2 := by
  have := size.nonneg
  have := threshold.nonneg
  have suspects := (fast_enumerate (a := ι + 2 * y) n fun N => 4 * Y N ^ 2).call
    fun N (p : WithTarget (Γ N) (n N) × (Fin (n N) → Prop)) => p.2
  have missing := suspects.step fun N p suspect (i : Fin (4 * Y N ^ 2) × Fin (n N)) =>
    p.1.2 - p.1.1 ((suspect i.1).getD i.2) - p.1.1 i.2
  have lookups := Fast.first (suspects.step fun _ p _ => p.1.1) missing
  have triples := (suspects.pair lookups).step (fun N _ found (i : Fin (4 * Y N ^ 2) × Fin (n N)) =>
    (found.1 i.1).bind fun u => (found.2 i).bind fun w => asTriple u i.2 w) (by unfold asTriple; locality)
  refine triples.of_eq fun N p => funext fun i => ?_
  simp only [completeSuspects]
  cases enumerate p.2 i.1 <;> rfl

variable [∀ N, Finite (Γ N)]

/-- The whole procedure costs as much as `Y²` calls. -/
theorem prints_trySuspects [size : Grows n ι] (cost : Samples s D) (reads : ι ≤ s) (Y : ℕ → ℕ) [Param Y]
    [threshold : Grows Y y] : Prints (s + 2 * y) fun N => trySuspects (D N) (Y N) (repetitions N) := by
  have := size.nonneg
  have := threshold.nonneg
  have : Grows (fun N => 16 * Y N ^ 2 * repetitions N) (2 * y) := .infer
  have inputs : Fast (s + 2 * y) fun N (input : WithTarget (Γ N) (n N)) (_ : Fin (16 * Y N ^ 2 * repetitions N)) =>
    input := Fast.of_local
  have experiments := Samples.each inputs (samples_experiment cost reads)
  have results := Local.id.snd.fast (experiments.input.prod experiments.output) experiments.output
  have suspects := experiments.map (g := fun N _ => Suspect (Y N))
    ((fast_suspect (n := n) Y fun N => 16 * Y N ^ 2 * repetitions N).mono.comp results)
  exact Prints.of_samples (suspects.map (g := fun N => completeSuspects (Y N)) (fast_completeSuspects sub Y).mono)

/-- **Lemma 6.9, for decision with a target.** -/
theorem searchesLists_of_decision [∀ N, Written (Γ N)] (size : About n ι)
    (large : ∀ᶠ N in atTop, n N * n N ≤ Nat.card (Γ N)) (cost : Samples s D) (reads : ι ≤ s) (chance : Grows T x)
    (succeeds : ∀ᶠ N in atTop, N ∈ good → 1 ≤ T N * (decisionWithTarget (tripleSum (Γ N) (n N))).success (D N))
    (noticeable : x < ι) (lt : s + 2 * x < e) : SearchesLists good n Γ e := by
  have grows := size.grows
  obtain ⟨y, above, below⟩ := exists_between (lt_min noticeable (show x < (e - s) / 2 by linarith))
  rw [lt_min_iff] at below
  have eight : Grows (fun N => 8 * T N) x := have := chance.nonneg; .infer
  obtain ⟨k, b, β, _, base, fits, pos, enough⟩ := exists_small_base eight above
  have := base.nonneg
  -- The case `i` is that the threshold `1 / b ^ (i + 1)` works.
  let A (i N : ℕ) := trySuspects (D N) (b N ^ (i + 1)) (repetitions N)
  refine ⟨k, fun i => {N | 1 ≤ (4 * k * b N ^ (k - i) : ℕ) * 𝔼 I, listsTarget Subtype.val (A i N) I}, ?_,
    fun i => ?_⟩
  · have loss : Grows (fun N => 2 * k * b N ^ k) (k * β) := .infer
    filter_upwards [succeeds, enough, large, size.exceeds (.const 3) (chance.nonneg.trans_lt noticeable),
      size.exceeds loss (by linarith), (negligible_exp.mul grows.poly).eventually_le (p := 1 / 4) (by norm_num)]
      with N succeeds enough large three long accurate mem
    have := nonempty_triple three
    have advantage : 8 ≤ b N ^ k * (decisionWithTarget (tripleSum (Γ N) (n N))).success (D N) := by
      have enough : (8 * T N : ℝ) ≤ b N ^ k := by exact_mod_cast enough
      have positive := pos_of_mul_pos_right (one_pos.trans_le (succeeds mem)) (T N).cast_nonneg
      linarith [succeeds mem, mul_le_mul_of_nonneg_right enough positive.le]
    obtain ⟨i, lt, works⟩ := exists_trySuspects (D N) (repetitions_pos N) accurate (pos N) advantage
      ((Nat.mul_le_mul_right _ long).trans large)
    exact ⟨⟨i, by omega⟩, works⟩
  · have ratio : s + 2 * ((i.val + 1 : ℕ) * β) + 2 * ((k - i : ℕ) * β) ≤ e := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ i.2), Nat.cast_succ]
      linarith
    exact ⟨_, _, ratio, .infer (le_add_of_le_of_nonneg reads (by positivity)), A i, fun N => 4 * k * b N ^ (k - i),
      prints_trySuspects sub cost reads fun N => b N ^ (i.val + 1), inferInstance, .infer, .of_forall fun _ => id⟩

end AverageThreeSum
