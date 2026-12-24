import AdviceCollisions.Reduction.Trace

/-!
# Writing the table and the salts into one input (Step 4 of Section 5.2)

Half of the positions of the input are blank. Each entry of the table gets `L` spare positions, so that it is blank with
probability only `2 ^ (-L)`. Each salt gets one position, which costs a factor of two for each run. The salts are independent, so
the mean of the product of `k` runs is the `k`-th power of the mean of one.
-/

noncomputable section
namespace AdviceCollisions
open Matrix Shared.Quantum
variable {V Block Short : Type} [Fintype V] [Fintype Short] {S T : ℕ}

theorem ex_halfBlank [Nonempty V] (φ : Option V → ℝ) :
    (blankWith V (1 / 2)).ex φ = 1 / 2 * φ none + 1 / 2 * (unif V).ex fun v => φ (some v) := by
  rw [ex_blankWith (by norm_num) (by norm_num)]
  ring

/-- An entry of the table is blank only if all its positions are. -/
theorem map_findSome? [Nonempty V] (L : ℕ) :
    ((blankWith V (1 / 2)).iid (Fin L)).map Fin.findSome? = blankWith V ((1 / 2) ^ L) := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, ex_blankWith (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Law.iid, Law.pi_finCons, Law.ex_bind, ex_halfBlank]
    simp only [Law.ex_map, Fin.findSome?_succ, Fin.cons_zero, Fin.cons_succ, Option.none_or, Option.some_or, Law.ex_const, ih]
    ring

/-- A random input holds a random table and independent salts. -/
theorem ex_input [Nonempty V] (L k : ℕ) (Φ : (V × Short → Option V) → (Fin k → Option V) → ℝ) :
    (((blankWith V (1 / 2)).iid (Position V Short L k)).ex fun f => Φ (tableOf id f) fun i => f (.inr i)) =
      ((blankWith V ((1 / 2) ^ L)).iid (V × Short)).ex fun table => ((blankWith V (1 / 2)).iid (Fin k)).ex (Φ table) := by
  rw [← map_findSome?, ex_iid_map, Law.iid, Law.pi_sumElim]
  exact ex_iid_rows (blankWith V (1 / 2)) fun cells : (V × Short) × Fin L → Option V =>
    ((blankWith V (1 / 2)).iid (Fin k)).ex (Φ fun x => Fin.findSome? fun i => cells (x, i))

/-- The mean of a product of `k` independent operators, each with the mean `c E`, is `c ^ k E ^ k`. -/
theorem ex_trace_prod {α ι : Type} [Fintype ι] [DecidableEq ι] {μ : Law α} {factor : α → Op ι} {E : Op ι} {c : ℝ}
    (mean : ∀ M, (μ.ex fun a => expectation M (factor a)) = c * expectation M E) (k : ℕ) :
    ((μ.iid (Fin k)).ex fun a => (List.ofFn fun i => factor (a i)).prod.trace.re) = c ^ k * (E ^ k).trace.re := by
  suffices ∀ M, ((μ.iid (Fin k)).ex fun a => expectation M (List.ofFn fun i => factor (a i)).prod) =
    c ^ k * expectation M (E ^ k) by simpa only [expectation_one_left] using this 1
  induction k with
  | zero => simp
  | succ k ih =>
    intro M
    have assoc (P Q : Op ι) : expectation M (P * Q) = expectation (M * P) Q := by simp only [expectation, Matrix.mul_assoc]
    have cycle (P : Op ι) : expectation (M * P) (E ^ k) = expectation (E ^ k * M) P := congrArg Complex.re (trace_mul_cycle _ _ _)
    rw [Law.iid, Law.pi_finCons]
    simp only [Law.ex_bind, Law.ex_map, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ, pow_succ', assoc, ih, cycle,
      Law.ex_const_mul, mean]
    ring

/-- **Step 4.** The mean of `tr (E ^ k)` is a sum, over the basis states `z` of the advice, of the mean amplitude with which `z`
returns to itself after `k` runs. -/
theorem Adversary.ex_moment_eq [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (A : Adversary V Block S T)
    (L k : ℕ) (shorten : Block → Short) (filler : V × Block → V) (tag : Short → Bool) :
    (((blankWith V ((1 / 2) ^ L)).iid (V × Short)).ex fun table =>
        A.moment k (table ∘ Prod.map id shorten) filler (tag ∘ shorten)) =
      2 ^ k * ∑ z, ((blankWith V (1 / 2)).iid (Position V Short L k)).ex fun f => (A.runs shorten filler tag f z z).re := by
  have salts (table : V × Block → Option V) := ex_trace_prod (μ := blankWith V (1 / 2)) (c := 1 / 2)
    (factor := fun salt => salt.elim 0 (A.run table filler (tag ∘ shorten))) (E := A.meanRun table filler (tag ∘ shorten))
    (fun M => by rw [ex_halfBlank, meanRun, expectation_averageState]; simp) k
  have input := ex_input (Short := Short) L k fun table salt =>
    (List.ofFn fun i => (salt i).elim 0 (A.run (table ∘ Prod.map id shorten) filler (tag ∘ shorten))).prod.trace.re
  simp only [salts, Law.ex_const_mul] at input
  simp only [← Law.ex_sum, ← Complex.re_sum]
  refine Eq.trans ?_ (congrArg (2 ^ k * ·) input.symm)
  simp only [← mul_assoc, ← mul_pow, moment]
  norm_num

end AdviceCollisions
