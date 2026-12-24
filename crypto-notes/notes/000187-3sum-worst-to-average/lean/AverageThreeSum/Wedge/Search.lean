import AverageThreeSum.Sums.Hashing
import AverageThreeSum.Wedge.Halving
import AverageThreeSum.Wedge.OneInSixteen
import Shared.Probability.Concentration.Hoeffding

/-!
# Random lists are no harder than the worst ones

An algorithm that decides 3SUM is made reliable by a majority vote. It can then tell whether some intervals of a list
contain a solution, so by halving it finds one. A random list has a solution at least one time in seventeen.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter Finset Halving

/-! ## Asking about a part of a list -/

section
variable {N : ℕ} (h : Fin N → Bounded (N ^ 3)) (kept : Fin N → Prop)

open Classical in
/-- Replace the entries that are not kept by a number too large to be part of a solution. -/
def keepOnly (u : Fin N) : Bounded (N ^ 4) :=
  if kept u then ⟨h u, (h u).2.trans (Nat.cast_le.2 (Nat.pow_le_pow_right u.pos (by norm_num)))⟩
  else ⟨(N ^ 4 : ℕ), (abs_of_nonneg (Int.natCast_nonneg _)).le⟩

theorem integerSum_keepOnly (three : 3 ≤ N) (I : Triple N) :
    integerSum (N ^ 4) N (keepOnly h kept) I = 0 ↔ integerSum (N ^ 3) N h I = 0 ∧ ∀ t, kept (I.val t) := by
  have large : N ^ 3 * 2 < N ^ 4 := Nat.mul_lt_mul_of_pos_left three (Nat.pow_pos (by omega))
  have := abs_le.1 (h (I.val 0)).2
  have := abs_le.1 (h (I.val 1)).2
  have := abs_le.1 (h (I.val 2)).2
  have all : (∀ t, kept (I.val t)) ↔ kept (I.val 0) ∧ kept (I.val 1) ∧ kept (I.val 2) := by simp [Fin.forall_fin_succ]
  simp only [integerSum, tripleSum_eq, keepOnly, apply_ite Subtype.val, all]
  by_cases first : kept (I.val 0) <;> by_cases second : kept (I.val 1) <;> by_cases third : kept (I.val 2) <;>
    simp only [first, second, third, ite_true, ite_false, and_true, and_false, iff_false] <;> omega

end

/-! ## The cost -/

section
variable [Scale] [Model] {cost : Cost} {good : Set ℕ} {a c s τ : ℝ}

attribute [local instance] Grows.length

/-- The majority of `log² N` runs is wrong with negligible probability. -/
theorem Solvable.computes [Implements cost] {X : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [Legible X s]
    {yes : ∀ N, X N → Prop} (h : Solvable cost (fun N => decision (yes N)) τ) (nonneg : 0 ≤ τ) (lt : τ < a)
    (le : s ≤ a := by exponents) : Computes (atLarge .univ) a yes := by
  classical
  obtain ⟨A, cheap, solves⟩ := h
  have once : Samples (X := X) (Y := fun _ => Bool) a A := (cheap.callable nonneg lt).samples le
  have := once.input
  have := once.nonneg
  have inputs : Fast a fun N (x : X N) (_ : Fin (repetitions N)) => x := .of_local
  have vote := (Samples.each inputs once).step fun N _ answers => repetitions N < 2 * #{i | answers i = true}
  refine ⟨_, _, vote, .pow_repetitions (Real.exp_pos (-(1 / 18))) (Real.exp_lt_one_iff.2 (by norm_num)),
    (solves.filter_mono inf_le_left).mono fun N solves x => ?_⟩
  have : Nonempty (X N) := ⟨x⟩
  have majority := Law.hoeffding_majority (ε := 1 / 6) (fun _ : Fin (repetitions N) => A N x)
    (fun _ (answer : Bool) => answer ↔ yes N x) (fun _ => le_trans (by norm_num) (le_success_worstCase.1 solves x))
    (by norm_num)
  rw [Law.pr_map, ← Real.exp_nat_mul]
  refine le_trans (Law.pr_mono _ fun answers wrong => ?_) (majority.trans_eq (by rw [Fintype.card_fin]; ring_nf))
  -- If the vote is wrong, then at most half of the runs are right.
  have all := card_filter_add_card_filter_not (s := univ) fun i => answers i = true
  by_cases holds : yes N x <;> simp [holds] at wrong all ⊢ <;> omega

theorem fast_someWith (K : ℕ → Type) [∀ N, Stored (K N)] [∀ N, Numbered (K N)] [Index K] [Count K c] [Sized K s]
    (le : max c s ≤ a := by exponents) : Fast a fun N (p : K N → Prop) => someWith p :=
  (((Fast.firstTrue fun N => count (K N)).mono (b := a)).call fun N (p : K N → Prop) i => p (number.symm i)).step
    fun N _ found => found.map fun i => (number.symm i : K N)

/-- A round of halving asks one question for each choice of three halves. Its input is the list, the number of the round
and the intervals. -/
theorem Halving.computes_narrow
    (decides : Computes (atLarge good) a fun N (v : Fin N → Bounded (N ^ 4)) => ∃ I, integerSum (N ^ 4) N v I = 0)
    (linear : 1 ≤ a) :
    Computes (atLarge good) a fun N (p : (Fin N → Bounded (N ^ 3)) × ℕ × Intervals N) =>
      narrow (integerSum (N ^ 3) N p.1 · = 0) (logScale N - (p.2.1 + 1)) p.2.2 := by
  have interval : Local fun N (p : Fin N × ℕ) => p.1.val / 2 ^ (logScale N - p.2) :=
    .div_pow logScale Grows.length.poly (fun _ p => p.1.2.le) fun _ _ => Nat.sub_le ..
  have inside : Local fun N (p : ℕ × Intervals N × Fin N) => Inside (logScale N - p.1) p.2.1 p.2.2 := by
    unfold Inside; locality
  have ordered : Local fun N (b : Intervals N) => InOrder b := by unfold InOrder; locality
  have halving : Local fun N (p : Intervals N × Choice) => halves p.1 p.2 := by unfold halves; locality
  have choosing := (fast_someWith (a := 0) fun _ => Choice).toLocal
  have questions : Fast a fun N (p : (Fin N → Bounded (N ^ 3)) × ℕ × Intervals N) choice =>
      keepOnly p.1 (Inside (logScale N - (p.2.1 + 1)) (halves p.2.2 choice)) :=
    Fast.of_local (by unfold keepOnly; locality)
  have round := (Computes.each questions decides).step (Z := fun N => Intervals N) fun N p answers =>
    (someWith fun choice : Choice => InOrder (halves p.2.2 choice) ∧ answers choice).elim p.2.2 (halves p.2.2)
  refine round.of_eventually_eq (.filter_mono inf_le_left ((eventually_ge_atTop 3).mono fun N three p => ?_))
  simp only [narrow, Encloses, integerSum_keepOnly _ _ three]

/-- There are `log N` rounds. -/
theorem Halving.computes_result
    (decides : Computes (atLarge good) a fun N (v : Fin N → Bounded (N ^ 4)) => ∃ I, integerSum (N ^ 4) N v I = 0)
    (linear : 1 ≤ a) :
    Computes (atLarge good) a fun N h => result (integerSum (N ^ 3) N h · = 0) (logScale N) :=
  have start : Fast a fun N (_ : Fin N → Bounded (N ^ 3)) (_ : Fin 3) => (0 : Fin (N + 1)) := .of_local
  have rounds := Computes.loop logScale
    (fun N (h : Fin N → Bounded (N ^ 3)) => narrowed (integerSum (N ^ 3) N h · = 0) (logScale N))
    start (computes_narrow decides linear) fun _ _ _ _ => rfl
  rounds.step (fun _ _ b => toTriple b) (by unfold toTriple; locality)

end

/-- An algorithm that solves each solvable instance with probability `q` solves a random one with probability `q` times
that of being solvable. -/
theorem mul_le_findsSolution {X J Γ : Type} [Zero Γ] {sum : X → J → Γ} (μ : Law X) {A : X → Law (Option J)} {q : ℝ}
    (finds : ∀ h, (∃ j, sum h j = 0) → q ≤ (A h).pr fun answer => ∃ j ∈ answer, sum h j = 0) :
    q * (μ.pr fun h => ∃ j, sum h j = 0) ≤ findsSolution sum μ A := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine μ.ex_mono fun h => ?_
  split_ifs with solvable
  · exact (mul_one q).trans_le (finds h solvable)
  · exact (mul_zero q).trans_le (Law.pr_nonneg ..)

/-- **An algorithm for the worst case solves random lists** at nearly the same cost. -/
theorem Solvable.finds {cost : Cost} {Q : ℕ → ℕ → Problem} {τ ϑ : ℝ} (h : Solvable cost (Q 4) τ)
    (problem : Q ∈ [threeSum, threeListSum]) (linear : 1 ≤ τ) (lt : τ < ϑ) :
    HasSolver cost randomThreeSum ϑ fun _ => 1 / 20 := by
  obtain ⟨_, _, _⟩ := cost.exists_model
  obtain ⟨a, above, below⟩ := _root_.exists_between lt
  have := Grows.length
  have decides : Computes (atLarge .univ) a fun N (v : Fin N → Bounded (N ^ 4)) =>
      ∃ I, integerSum (N ^ 4) N v I = 0 := by
    obtain rfl | rfl : Q = threeSum ∨ Q = threeListSum := by simpa using problem
    · exact h.computes (by linarith) above
    · exact computes_oneList (fun _ => Subtype.val) (h.computes (by linarith) above)
  -- Halving finds a solution in every list that has one, with error at most `N ^ (-5)`.
  obtain ⟨A, cheap, finds⟩ := cost.reliably
    (correct := fun N h answer => (∃ I, integerSum (N ^ 3) N h I = 0) → ∃ I ∈ answer, integerSum (N ^ 3) N h I = 0)
    (computes_result decides (by linarith))
    (fun N _ => result_solves ((le_scale N).trans (scale_lt_two_pow N).le)) below
  refine ⟨A, cheap, ?_⟩
  filter_upwards [finds, one_in_sixteen, eventually_ge_atTop 2] with N finds solvable two
  have error : 1 / (N : ℝ) ^ 5 ≤ 1 / 2 ^ 5 := by gcongr; exact_mod_cast two
  have reliable := le_success_worstCase.1 (le_trans (a := 31 / 32) (by linarith) (finds trivial))
  calc (1 / 20 : ℝ) ≤ 31 / 32 * (unif _).pr fun h => ∃ I, integerSum (N ^ 3) N h I = 0 := by linarith [solvable.1]
    _ ≤ findsSolution (integerSum (N ^ 3) N) (unif _) (A N) :=
      mul_le_findsSolution _ fun h some => (reliable h).trans (Law.pr_mono _ fun _ correct => correct some)

end AverageThreeSum
