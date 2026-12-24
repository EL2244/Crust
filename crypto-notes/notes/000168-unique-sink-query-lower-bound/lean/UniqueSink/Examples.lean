import UniqueSink.Main
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Algorithms.Grover

/-!
# Checks on the definitions

These are not part of the proof. A lower bound would be empty if its algorithms were too weak to succeed, so we check that in each
of the four models some algorithm with 2ⁿ queries always solves either problem, that the usual algorithms are in the models, and
that coins may come from any probability space. It would be cheap if its cubes had faces with several sinks, so we compare the
definition with the criterion of Szabó and Welzl and try it on small cubes. Last, we put numbers into Theorem 6.1.
-/

noncomputable section
namespace UniqueSink
open Cryptography Finset Matrix Shared.Quantum

variable {n : ℕ} {p : Problem n}

/-! ## The answers hide nothing -/

/-- The table of all answers determines the input, and every input has a solution. -/
structure Problem.Solvable (p : Problem n) : Prop where
  answer_injective : p.answer.Injective
  exists_solution : ∀ x, ∃ v, p.IsSolution x v

private theorem eq_of_indicator_eq {S T : Finset (Fin n)} (same : Set.indicator S (1 : Fin n → ZMod 2) = Set.indicator T 1) :
    S = T :=
  coe_injective (Set.indicator_one_inj _ same)

private theorem answer_eq_zero {s : (findSink n).Input} {v : Vertex n} : (findSink n).answer s v = 0 ↔ s.1 v = ∅ :=
  ⟨fun zero => eq_of_indicator_eq (zero.trans (by simp; rfl)),
    fun empty => by simp only [findSink, empty, coe_empty, Set.indicator_empty]; rfl⟩

private theorem eq_of_binary_eq {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (same : binary k x = binary k y) : x = y := by
  refine congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq (x := .ofNatLT x hx) (y := .ofNatLT y hy) fun i hi => ?_)
  have bit : (if x.testBit i then 1 else 0 : ZMod 2) = if y.testBit i then 1 else 0 := congrFun same ⟨i, hi⟩
  show x.testBit i = y.testBit i
  revert bit
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem findSink_solvable : (findSink n).Solvable where
  answer_injective _ _ same := Subtype.ext (funext fun v => eq_of_indicator_eq (congrFun same v))
  exists_solution s := by
    obtain ⟨v, ⟨inside, sink⟩, -⟩ := s.2.1.unique_sink univ fun _ => false
    exact ⟨v, eq_empty_of_forall_notMem fun i => (sink_of_face_iff inside).1 sink i (mem_univ i)⟩

theorem findMinimum_solvable : (findMinimum n).Solvable where
  answer_injective f g same := Subtype.ext <| funext fun v => by
    have bits : 4 ^ n = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
    refine eq_of_binary_eq ((f.2.2 v).trans_eq bits) ((g.2.2 v).trans_eq bits) (funext fun i => ?_)
    simpa only [findMinimum, Fin.append_left] using congrFun₂ same v (Fin.castAdd n i)
  exists_solution f := Finite.exists_min f.1

/-! ## Every model can succeed -/

private theorem always {α β : Type} (μ : Law α) {b : β} {E : α → β → Prop} (holds : ∀ a, E a b) :
    (μ.ex fun a => (Law.pure b).pr (E a)) = 1 :=
  (μ.ex_congr fun a => Law.pr_eq_one_iff.2 (by simpa using holds a)).trans (μ.ex_const 1)

namespace Problem.Solvable
variable (solvable : p.Solvable)
include solvable

/-- A solution can be read off the table of all answers. -/
theorem exists_solver : ∃ solve : (Vertex n → p.Answer) → Vertex n, ∀ x, p.IsSolution x (solve (p.answer x)) := by
  choose solution correct using solvable.exists_solution
  exact ⟨p.answer.extend solution default, fun x => by rw [solvable.answer_injective.extend_apply]; exact correct x⟩

/-- So it is enough to query every vertex. -/
theorem exists_tree :
    ∃ tree : QueryAlg (Vertex n) p.Answer (Vertex n), tree.AtMost (2 ^ n) ∧ ∀ x, p.IsSolution x (tree.run (p.answer x)) := by
  obtain ⟨solve, correct⟩ := solvable.exists_solver
  obtain ⟨tree, budget, runs⟩ := (HasQueries.pi HasQueries.query).map solve
  exact ⟨tree, by simpa using budget, fun x => (runs _).symm ▸ correct x⟩

theorem randomized : ∃ A : Randomized p, A.AtMost (2 ^ n) ∧ ∀ μ, A.success μ = 1 := by
  obtain ⟨tree, budget, correct⟩ := solvable.exists_tree
  exact ⟨.pure tree, fun x => by simpa using budget.length_le _, fun μ => always μ correct⟩

theorem quantum : ∃ A : Quantum p, A.queries ≤ 2 ^ n ∧ ∀ μ, A.success μ = 1 := by
  obtain ⟨tree, budget, correct⟩ := solvable.exists_tree
  obtain ⟨A, queries, same⟩ := HasQueryAlgorithm.of_queryAlg p.answer budget
  exact ⟨A, queries, fun μ => (μ.ex_congr fun x => (same x _).trans
    (Law.pr_eq_one_iff.2 (by simpa using correct x))).trans (μ.ex_const 1)⟩

/-- With one query in each round, this algorithm meets the hypotheses of `PivotRulesAreSlow`. -/
theorem randomizedInRounds : ∃ A : RandomizedInRounds p, A.AtMost (2 ^ n) (2 ^ n) ∧ (∀ μ, A.success μ = 1) ∧
    ∀ x, ∀ tree ∈ A.support, ∀ round ∈ tree.asked (List.map (p.answer x)), round.length = 1 := by
  obtain ⟨tree, budget, correct⟩ := solvable.exists_tree
  refine ⟨.pure (oneByOne tree), fun x => ?_, fun μ => always μ fun x => ?_, by simp [asked_oneByOne]⟩
  · simpa [asked_oneByOne, Function.comp_def] using budget.length_le _
  · exact (run_oneByOne _ tree).symm ▸ correct x

/-- A single round of 2ⁿ queries is enough, which is why Theorem 1.2 has to limit the queries. -/
theorem quantumInRounds : ∃ A : QuantumInRounds p, A.rounds = 1 ∧ A.queries = 2 ^ n ∧ ∀ μ, A.success μ = 1 := by
  classical
  obtain ⟨solve, correct⟩ := solvable.exists_solver
  let e := Fintype.equivFin (Vertex n)
  let A : QuantumInRounds p :=
    { width := Fintype.card (Vertex n), Work := Unit, rounds := 1, active := fun _ => univ
      start := ket (fun j => (e.symm j, 0), ()), start_isState := isState_ket _
      step := fun _ => 1, step_isUnitary := fun _ => isUnitary_one
      output := fun z => solve fun v => (z.1 (e v)).2 }
  have final (x) : A.finalState x = ket (fun j => (e.symm j, p.answer x (e.symm j)), ()) := by
    funext z
    simp only [QuantumInRounds.finalState, A, evolve, mem_univ, ite_true, Matrix.one_mul, Matrix.mul_one]
    simp [Matrix.mulVec, dotProduct, ket_def, tensorPi, Problem.oracle, standardOracle, basisMap, prod_ite_zero,
      Matrix.one_apply, Prod.ext_iff (x := z), funext_iff (f := z.1), Subsingleton.elim (α := Unit) z.2 ()]
    rfl
  refine ⟨A, rfl, by simp [QuantumInRounds.queries, A], fun μ => (μ.ex_congr fun x => ?_).trans (μ.ex_const 1)⟩
  rw [final, outcomeProb_ket, ite_eq_left]
  simpa [A] using correct x

end Problem.Solvable

/-- The shared library's quantum algorithms with `w` parallel queries in every round are a special case of `QuantumInRounds`. -/
theorem quantumInRounds_of_parallel (w : ℕ) (A : QueryAlgorithm (Fin w → Vertex n × p.Answer) (Vertex n)) :
    ∃ B : QuantumInRounds p, B.rounds = A.queries ∧ B.queries = A.queries * w ∧
      ∀ μ, B.success μ = μ.ex fun x => A.prob (parallel w (p.oracle x)) (p.IsSolution x) := by
  refine ⟨⟨w, A.Work, A.queries, fun _ => univ, A.start, A.start_isState, A.step, A.step_isUnitary, A.output⟩,
    rfl, by simp [QuantumInRounds.queries], fun μ => ?_⟩
  simp only [QuantumInRounds.success, QuantumInRounds.finalState, mem_univ, ite_true]
  rfl

/-- So are the algorithms that make one query at a time. -/
theorem quantumInRounds_of_quantum (A : Quantum p) :
    ∃ B : QuantumInRounds p, B.rounds = A.queries ∧ B.queries = A.queries ∧ ∀ μ, B.success μ = A.success μ := by
  let e := (Equiv.funUnique (Fin 1) (Vertex n × p.Answer)).symm
  obtain ⟨A', queries, same⟩ := A.exists_substitute (O := fun x => parallel 1 (p.oracle x)) (P := p.oracle)
    (((QueryImplements.oracle _).submatrix e e).congr fun x => by ext; simp [e, parallel, tensorPi])
  obtain ⟨B, rounds, total, wins⟩ := quantumInRounds_of_parallel 1 A'
  exact ⟨B, by omega, by omega, fun μ => (wins μ).trans (μ.ex_congr fun x => same x _)⟩

/-! ## The usual algorithms are in the models -/

/-- Grover's search finds the sink with O(2^(n/2)) queries. -/
theorem grover_finds_the_sink {m : ℕ} (enough : 2 ^ n ≤ m ^ 2) :
    ∃ A : Quantum (findSink n), A.queries ≤ 2 * m ∧ ∀ μ, 1 / 4 ≤ A.success μ := by
  classical
  obtain ⟨G, queries, finds⟩ :=
    grover_search_unknown (Vertex n) (m := m) (Nat.pos_of_ne_zero fun zero => by simp [zero] at enough)
  obtain ⟨A, twice, same⟩ := G.exists_substitute
    (QueryImplements.phaseOracle_of_value (findSink n).answer id fun _ a => decide (a = 0))
  refine ⟨A, by omega, fun μ => μ.const_le_ex fun s => (finds (fun v => decide ((findSink n).answer s v = 0)) ?_).trans_eq
    ((same s _).trans (by simp only [id, decide_eq_true_eq, answer_eq_zero]; rfl)).symm⟩
  obtain ⟨v, sink⟩ := findSink_solvable.exists_solution s
  have share := (unif (Vertex n)).mass_le_pr (E := fun v => decide ((findSink n).answer s v = 0) = true)
    (decide_eq_true (answer_eq_zero.2 sink))
  rw [mass_unif, div_le_iff₀' (by simp)] at share
  exact share.trans (mul_le_mul_of_nonneg_right (by simpa using (Nat.cast_le (α := ℝ)).2 enough) (Law.pr_nonneg ..))

/-- A rule without memory, run for `k` steps as a decision tree: ask for the outmap of `v`, and move where the rule says. -/
def walk (rule : Vertex n → Finset (Fin n) → Vertex n) : ℕ → Vertex n → QueryAlg (Vertex n) (Fin n → ZMod 2) (Vertex n)
  | 0, v => .ret v
  | k + 1, v => .ask v fun a => if a = 0 then .ret v else walk rule k (rule v {i | a i = 1})

variable {rule : Vertex n → Finset (Fin n) → Vertex n}

private theorem length_walk_le (O) (k : ℕ) (v : Vertex n) : ((walk rule k v).asked O).length ≤ k := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [walk, QueryAlg.asked, List.length_cons]
    split_ifs
    exacts [by simp [QueryAlg.asked], Nat.succ_le_succ (ih _)]

private theorem walk_ends (s : (findSink n).Input) {j k : ℕ} {v : Vertex n} (le : j ≤ k)
    (ends : s.1 ((fun v => rule v (s.1 v))^[j] v) = ∅) :
    s.1 ((walk rule k v).run ((findSink n).answer s)) = ∅ ∧ ((walk rule k v).asked ((findSink n).answer s)).length ≤ j + 1 := by
  induction k generalizing j v with
  | zero => obtain rfl := Nat.le_zero.1 le; exact ⟨ends, Nat.zero_le _⟩
  | succ k ih =>
    have read : ({i | Set.indicator (s.1 v) (1 : Fin n → ZMod 2) i = 1} : Finset (Fin n)) = s.1 v := by
      ext i; by_cases hi : i ∈ s.1 v <;> simp [hi]
    simp only [walk, QueryAlg.run, QueryAlg.asked]
    split_ifs with zero
    · exact ⟨answer_eq_zero.1 zero, by simp [QueryAlg.asked]⟩
    · obtain _ | j := j
      · exact absurd (answer_eq_zero.2 ends) zero
      · erw [read]
        exact (ih (v := rule v (s.1 v)) (Nat.le_of_succ_le_succ le) ends).imp_right Nat.succ_le_succ

/-- Jumping is an algorithm of the model. On the cubes that prove Theorem 1.1, n^((log n)/8 + 1) queries are enough. -/
theorem jumping_solves_hard_cubes :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ μ : Law (findSink n).Input,
      NeedsQueries μ (n ^ ((1 / 16 - o n) * Real.logb 2 n)) ∧
        ∃ A : Randomized (findSink n), A.AtMost ⌊(n : ℝ) ^ (Real.logb 2 n / 8 + 1)⌋₊ ∧ A.success μ = 1 := by
  obtain ⟨o, small, hard⟩ := hard_cubes_yield_to_jumping
  refine ⟨o, small, hard.mono fun n ⟨μ, needs, yields⟩ => ?_⟩
  let leap (v : Vertex n) (S : Finset (Fin n)) : Vertex n := fun i => if i ∈ S then !v i else v i
  refine ⟨μ, needs, .pure (walk leap ⌊(n : ℝ) ^ (Real.logb 2 n / 8 + 1)⌋₊ default),
    fun s _ mem => mem_singleton.1 (Law.support_pure _ ▸ mem) ▸ length_walk_le _ _ _, ?_⟩
  refine (μ.ex_congr_support fun s possible => Law.pr_eq_one_iff.2 fun tree mem => ?_).trans (μ.ex_const 1)
  obtain ⟨k, few, ends⟩ := yields s possible default
  obtain rfl := mem_singleton.1 (Law.support_pure _ ▸ mem)
  exact (walk_ends (rule := leap) s (Nat.le_floor few) ends).1

/-- A walk along outgoing edges reaches the sink. -/
theorem edge_rules_reach_the_sink (s : (findSink n).Input) {choose : Vertex n → Finset (Fin n) → Fin n}
    (outgoing : ∀ v S, S.Nonempty → choose v S ∈ S) (v : Vertex n) :
    ∃ k, s.1 ((fun v => neighbor v (choose v (s.1 v)))^[k] v) = ∅ := by
  have : Std.Irrefl (Relation.TransGen (Edge s.1)) := ⟨s.2.2⟩
  have wf : WellFounded fun u v => Relation.TransGen (Edge s.1) v u := Finite.wellFounded_of_trans_of_irrefl (Function.swap _)
  induction v using wf.induction with | _ v ih
  rcases (s.1 v).eq_empty_or_nonempty with sink | out
  · exact ⟨0, sink⟩
  · obtain ⟨k, ends⟩ := ih _ (.single ⟨_, outgoing v _ out, rfl⟩)
    exact ⟨k + 1, ends⟩

/-- Random-Edge is an algorithm of the model. It never returns to a vertex, so it may choose in advance an outgoing edge for each
vertex and outmap. However these choices are distributed, the path from `v` to the sink has many vertices on some cube. -/
theorem edge_rules_are_slow (d : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ R : Law (Vertex n → Finset (Fin n) → Fin n),
    (∀ choose ∈ R.support, ∀ v S, S.Nonempty → choose v S ∈ S) → ∀ v, ∃ s : (findSink n).Input,
      (n : ℝ) ^ d ≤ R.ex fun choose => (sInf {k : ℕ | s.1 ((fun v => neighbor v (choose v (s.1 v)))^[k] v) = ∅} + 1 : ℕ) := by
  filter_upwards [pivot_rules_with_adaptive_looks 0 d] with n slow R outgoing v
  have : Finite (findSink n).Input := Subtype.finite
  obtain ⟨K, longest⟩ := (Set.finite_range fun x : (findSink n).Input × (Vertex n → Finset (Fin n) → Fin n) =>
    sInf {k : ℕ | x.1.1 ((fun v => neighbor v (x.2 v (x.1.1 v)))^[k] v) = ∅}).bddAbove
  have ends (s) (choose) (possible : choose ∈ R.support) := walk_ends (rule := fun v S => neighbor v (choose v S)) s
    (longest ⟨(s, choose), rfl⟩) (Nat.sInf_mem (edge_rules_reach_the_sink s (outgoing choose possible) v))
  obtain ⟨s, many⟩ := slow (R.map fun choose => walk (fun v S => neighbor v (choose v S)) K v)
    (fun s tree => (tree.asked ((findSink n).answer s)).length)
    (fun s => Law.pr_eq_one_iff.2 fun _ mem => by
      obtain ⟨choose, possible, rfl⟩ := Law.mem_support_map.1 mem
      exact (ends s _ possible).1)
    (by simp)
  exact ⟨s, many.trans (R.ex_mono_support fun choose possible => Nat.cast_le.2 (ends s choose possible).2)⟩

/-! ## Coins from any probability space

The outcome `ω` of the coins determines a decision tree. -/

section Coins
open MeasureTheory ENNReal
variable {μ : Law p.Input} {B : ℝ} {Q R : ℕ} {Ω : Type} [MeasurableSpace Ω] (coins : Measure Ω) [IsProbabilityMeasure coins]

private theorem exists_lucky {wins : Ω → ℝ} {ε : ℝ} (often : .ofReal ε < ∫⁻ ω, .ofReal (wins ω) ∂coins) : ∃ ω, ε < wins ω :=
  by_contra fun none => often.not_ge <|
    (lintegral_mono (g := fun _ => .ofReal ε) fun ω => ofReal_le_ofReal (not_lt.1 fun lucky => none ⟨ω, lucky⟩)).trans_eq (by simp)

theorem NeedsQueries.any_coins (needs : NeedsQueries μ B) (tree : Ω → QueryAlg (Vertex n) p.Answer (Vertex n))
    (budget : ∀ x ω, ((tree ω).asked (p.answer x)).length ≤ Q)
    (wins : .ofReal (1 / n) < ∫⁻ ω, .ofReal (μ.pr fun x => p.IsSolution x ((tree ω).run (p.answer x))) ∂coins) : B ≤ Q := by
  obtain ⟨ω, lucky⟩ := exists_lucky coins wins
  exact needs.randomized (.pure (tree ω)) Q (fun x => by simpa using budget x ω) lucky

theorem NeedsRounds.any_coins (needs : NeedsRounds μ Q B) (tree : Ω → QueryAlg (List (Vertex n)) (List p.Answer) (Vertex n))
    (budget : ∀ x ω, ((tree ω).asked (List.map (p.answer x))).flatten.length ≤ Q ∧
      ((tree ω).asked (List.map (p.answer x))).length ≤ R)
    (wins : .ofReal (1 / n) < ∫⁻ ω, .ofReal (μ.pr fun x => p.IsSolution x ((tree ω).run (List.map (p.answer x)))) ∂coins) :
    B ≤ R := by
  obtain ⟨ω, lucky⟩ := exists_lucky coins wins
  exact needs.randomized (.pure (tree ω)) R (fun x _ mem => mem_singleton.1 (Law.support_pure _ ▸ mem) ▸ budget x ω) lucky

/-- An algorithm that finds the sink almost surely, with no bound on its queries, makes many in expectation on some cube. Here
`cost` is the number of queries or an upper bound on it, such as `n ^ c` times the number of steps of a pivot rule. -/
theorem expected_queries_with_any_coins :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (coins : Measure Ω) [IsProbabilityMeasure coins]
        (tree : Ω → QueryAlg (Vertex n) (findSink n).Answer (Vertex n)) (cost : (findSink n).Input → Ω → ℕ),
        (∀ᵐ ω ∂coins, ∀ s, (findSink n).IsSolution s ((tree ω).run ((findSink n).answer s)) ∧
          ((tree ω).asked ((findSink n).answer s)).length ≤ cost s ω) → (∀ s, Measurable (cost s)) →
        ∃ s, .ofReal (n ^ ((1 / 16 - o n) * Real.logb 2 n)) ≤ ∫⁻ ω, cost s ω ∂coins := by
  obtain ⟨o, small, hard⟩ := sink_needs_expected_queries
  refine ⟨o, small, hard.mono fun n ⟨μ, needs⟩ Ω _ coins _ tree cost always measurable => ?_⟩
  obtain ⟨s, -, worst⟩ := μ.support.exists_max_image (fun s => ∫⁻ ω, cost s ω ∂coins) μ.support_nonempty
  have each : ∀ᵐ ω ∂coins, .ofReal (n ^ ((1 / 16 - o n) * Real.logb 2 n)) ≤
      ∑ x ∈ μ.support, .ofReal (μ.mass x) * (cost x ω : ℝ≥0∞) :=
    always.mono fun ω correct => by
      have := (needs (.pure (tree ω)) ((μ.ex_congr fun x => Law.pr_eq_one_iff.2 (by simpa using (correct x).1)).trans
        (μ.ex_const 1))).trans (μ.ex_mono (ψ := fun x => cost x ω) fun x => Nat.cast_le.2 (correct x).2)
      rw [μ.ex_eq_sum_support] at this
      refine (ofReal_le_ofReal this).trans_eq ?_
      rw [ofReal_sum_of_nonneg fun x _ => mul_nonneg (μ.mass_nonneg x) (Nat.cast_nonneg _)]
      exact sum_congr rfl fun x _ => by rw [ofReal_mul (μ.mass_nonneg x), ofReal_natCast]
  have cast (x) : Measurable fun ω => (cost x ω : ℝ≥0∞) := measurable_from_top.comp (measurable x)
  refine ⟨s, le_of_eq_of_le (by simp) ((lintegral_mono_ae each).trans ?_)⟩
  rw [lintegral_finsetSum _ fun x _ => (cast x).const_mul _]
  refine (sum_le_sum fun x hx => (lintegral_const_mul _ (cast x)).trans_le (mul_le_mul_right (worst x hx) _)).trans_eq ?_
  rw [← sum_mul, ← ofReal_sum_of_nonneg fun x _ => μ.mass_nonneg x, μ.sum_support_mass, ofReal_one, one_mul]

end Coins

/-! ## Unique sinks -/

/-- Reversing all edges in one direction keeps the sinks unique. -/
private theorem IsUniqueSinkOrientation.reverse {s : Outmap n} (uso : IsUniqueSinkOrientation s) (i : Fin n) :
    IsUniqueSinkOrientation fun v => symmDiff (s v) {i} where
  one_direction v j := by
    have := uso.one_direction v j
    by_cases same : j = i <;> simp [mem_symmDiff, same] at this ⊢ <;> tauto
  unique_sink free w := by
    have sinks (s : Outmap n) (free w) : (∃! v, v ∈ face free w ∧ ∀ u ∈ face free w, ¬Edge s v u) ↔
        ∃! v, v ∈ face free w ∧ ∀ j ∈ free, j ∉ s v := existsUnique_congr fun _ => and_congr_right sink_of_face_iff
    rw [sinks]
    by_cases hi : i ∈ free
    · -- Each of the two facets has one sink, and exactly one of them is the sink of the face.
      have facet (b) := (sinks s _ _).1 (uso.unique_sink (free.erase i) (Function.update w i b))
      choose a ha only using facet
      have side (v) (inside : v ∈ face free w) (rest : ∀ j ∈ free, j ≠ i → j ∉ s v) : v = a (v i) :=
        only _ v ⟨fun j hj => by
          by_cases same : j = i
          · simp [same]
          · rw [Function.update_of_ne same]; exact inside j fun h => hj (mem_erase.2 ⟨same, h⟩),
          fun j hj => rest j (mem_erase.1 hj).2 (mem_erase.1 hj).1⟩
      have at_i (b) : a b i = b := by simpa using (ha b).1 i (by simp)
      have inside (b) : a b ∈ face free w := fun j hj => by
        rw [(ha b).1 j fun h => hj (mem_erase.1 h).2, Function.update_of_ne (by rintro rfl; exact hj hi)]
      have rest (b) : ∀ j ∈ free, j ≠ i → j ∉ s (a b) := fun j hj ne => (ha b).2 j (mem_erase.2 ⟨ne, hj⟩)
      obtain ⟨z, ⟨hz, sink⟩, unique⟩ := (sinks s _ _).1 (uso.unique_sink free w)
      have hza := side z hz fun j hj _ => sink j hj
      have other : i ∈ s (a (!z i)) := by_contra fun out => by
        have := unique _ ⟨inside _, fun j hj => (em (j = i)).elim (fun same => by rwa [same]) (rest _ j hj)⟩
        simpa [at_i] using congrFun this i
      refine ⟨a (!z i), ⟨inside _, fun j hj => ?_⟩, fun v ⟨hv, sinkv⟩ => ?_⟩
      · by_cases same : j = i
        · simp [mem_symmDiff, same, other]
        · simp [mem_symmDiff, same, rest _ j hj same]
      · have hva := side v hv fun j hj ne => by simpa [mem_symmDiff, ne] using sinkv j hj
        have out : i ∈ s v := by simpa [mem_symmDiff] using sinkv i hi
        have : v i = !z i := Bool.eq_not.2 fun same => sink i hi (by rwa [hza, ← same, ← hva])
        rw [← this, ← hva]
    · refine (existsUnique_congr fun v => and_congr_right fun _ => forall₂_congr fun j hj => ?_).1
        ((sinks s _ _).1 (uso.unique_sink free w))
      have : j ≠ i := by rintro rfl; exact hi hj
      simp [mem_symmDiff, this]

/-- The criterion of Szabó and Welzl characterizes unique sink orientations. -/
theorem isUniqueSinkOrientation_iff {s : Outmap n} :
    IsUniqueSinkOrientation s ↔ ∀ u v, u ≠ v → ∃ i, u i ≠ v i ∧ (i ∈ s v ↔ i ∉ s u) := by
  refine ⟨fun uso u v ne => by_contra fun none => ne ?_, isUniqueSinkOrientation_of_criterion⟩
  have reversed (A : Finset (Fin n)) : IsUniqueSinkOrientation fun v => symmDiff (s v) A := by
    induction A using Finset.induction_on with
    | empty => simpa [← bot_eq_empty] using uso
    | insert i A hi ih =>
      convert ih.reverse i using 2
      rw [symmDiff_assoc]
      congr 1
      ext j
      by_cases same : j = i <;> simp [mem_symmDiff, same, hi]
  have hu : u ∈ face {i | u i ≠ v i} u := fun _ _ => rfl
  have hv : v ∈ face {i | u i ≠ v i} u := fun i hi => by simpa [eq_comm] using hi
  refine ((reversed (s u)).unique_sink {i | u i ≠ v i} u).unique ⟨hu, (sink_of_face_iff hu).2 (by simp)⟩
    ⟨hv, (sink_of_face_iff hv).2 fun i hi out => none ⟨i, by simpa using hi, ?_⟩⟩
  rw [mem_symmDiff] at out
  tauto

/-! ## Small cubes -/

/-- Figure 1, on the right. The secret 00 is a single block, and the decoy writes 10. The two upper vertices see only the
decoy, and the vertex 10 refuses it. -/
theorem square_with_refusals :
    let s : Script 2 := .block ⟨univ, ![false, false]⟩ fun heavy => if heavy then finish univ ![true, false] else .halt
    ∀ x y, s.target 1 ![x, y] = ![y, false] := by
  decide

/-- Figure 1, on the left. If every vertex but 00 had the decoy's target, then the edge between 00 and 10 would
have no direction. -/
theorem square_without_refusals :
    ¬IsUniqueSinkOrientation (n := 2) fun v => {i | (if v = ![false, false] then v else ![true, false]) i ≠ v i} :=
  fun uso => absurd (uso.one_direction ![false, false] 0) (by decide)

/-- Reading a vertex of the square as a binary number is completely unimodal. -/
theorem square_in_binary : IsCompletelyUnimodal (n := 2) fun v => (v 0).toNat + 2 * (v 1).toNat :=
  ⟨by decide, isUniqueSinkOrientation_of_criterion (by decide)⟩

/-- An injective function with local minima at 00 and 11 gives every edge one direction, and is not completely unimodal. -/
theorem square_with_two_sinks :
    let f : Vertex 2 → ℕ := fun v => if v 0 = v 1 then (v 0).toNat else 2 + (v 0).toNat
    f.Injective ∧ (∀ v i, i ∈ descent f v ↔ i ∉ descent f (neighbor v i)) ∧ ¬IsCompletelyUnimodal f := by
  intro f
  exact ⟨by decide, by decide, fun unimodal => absurd (isUniqueSinkOrientation_iff.1 unimodal.2) (by decide)⟩

/-- The cycle around the square gives every edge one direction, and has no sink. -/
theorem square_without_sink :
    let s : Outmap 2 := fun v => if v 0 = v 1 then {0} else {1}
    (∀ v i, i ∈ s v ↔ i ∉ s (neighbor v i)) ∧ ¬IsUniqueSinkOrientation s := by
  intro s
  exact ⟨by decide, fun uso => absurd (isUniqueSinkOrientation_iff.1 uso) (by decide)⟩

/-- The sink must be unique on every face. This function has one local minimum on the 3-cube and two on a square. -/
theorem cube_with_two_sinks_on_a_face :
    let f : Vertex 3 → ℕ := fun v =>
      if v 2 then (if v 0 = v 1 then 4 + (v 0).toNat else 6 + (v 0).toNat) else (v 0).toNat + 2 * (v 1).toNat
    f.Injective ∧ (∃! v, descent f v = ∅) ∧ ¬IsCompletelyUnimodal f := by
  intro f
  refine ⟨by decide, ⟨fun _ => false, by decide, by decide⟩, fun unimodal => ?_⟩
  exact absurd (isUniqueSinkOrientation_iff.1 unimodal.2 ![false, false, true] ![true, true, true]) (by decide)

/-- Acyclicity is a real restriction: the 3-cube has a unique sink orientation with a cycle of length six. -/
theorem exists_cyclic : ∃ s : Outmap 3, IsUniqueSinkOrientation s ∧ ¬IsAcyclic s := by
  let s : Outmap 3 := fun v => {i | v i ≠ (v (i + 1) && !v (i + 2))}
  refine ⟨s, isUniqueSinkOrientation_of_criterion (by decide), fun acyclic => acyclic ![true, false, false] ?_⟩
  have edge {v w} (i) (out : i ∈ s v) (rest : Relation.TransGen (Edge s) (neighbor v i) w) : Relation.TransGen (Edge s) v w :=
    .trans (.single ⟨i, out, rfl⟩) rest
  refine edge 2 ?_ (edge 0 ?_ (edge 1 ?_ (edge 2 ?_ (edge 0 ?_ (.single ⟨1, ?_⟩))))) <;> decide

/-! ## Large cubes -/

private theorem exp_neg_le (k : ℕ) : Real.exp (-(4 * k : ℕ) / 4) ≤ (2 / 5) ^ k := by
  have one : Real.exp (-1) ≤ 2 / 5 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  rw [show (-(4 * k : ℕ) / 4 : ℝ) = k * -1 by push_cast; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le one k

/-- Theorem 6.1 with P = 2²¹, h = 512 and L = 5. In dimension 2⁵², a randomized algorithm with n² queries fails more often than
not. -/
theorem quadratic_queries_fail (dimension : n = 2 ^ 52) : ∃ μ : Law (findSink n).Input,
    ∀ A : RandomizedInRounds (findSink n), A.AtMost (n ^ 2) (n ^ 2) → A.success μ < 1 / 2 := by
  obtain ⟨μ, bound, -⟩ :=
    explicit_bounds.1 (2 ^ 21) (4 * 128) 5 n (by norm_num) (by norm_num) (by rw [dimension]; norm_num)
  refine ⟨μ, fun A budget => (bound A _ _ budget (by rw [dimension]; norm_num)).trans_lt ?_⟩
  calc _ ≤ (((n ^ 2 : ℕ) : ℝ) + 1) * (((5 : ℕ) + 1) * n * (2 / 5) ^ 128) := by gcongr; exact exp_neg_le 128
    _ < 1 / 2 := by rw [dimension]; norm_num

/-- Theorem 6.1 with P = 2²², h = 1024 and L = 5. In dimension 2⁵⁴, so does a quantum algorithm. -/
theorem quadratic_quantum_queries_fail (dimension : n = 2 ^ 54) : ∃ μ : Law (findSink n).Input,
    ∀ A : QuantumInRounds (findSink n), A.queries ≤ n ^ 2 → A.rounds ≤ n ^ 2 → A.success μ < 1 / 2 := by
  obtain ⟨μ, -, bound⟩ :=
    explicit_bounds.1 (2 ^ 22) (4 * 256) 5 n (by norm_num) (by norm_num) (by rw [dimension]; norm_num)
  refine ⟨μ, fun A queries rounds => (bound A (rounds.trans_lt (by rw [dimension]; norm_num))).trans_lt ?_⟩
  calc _ ≤ (2 * ((n ^ 2 : ℕ) : ℝ) + 1) ^ 2 * (((5 : ℕ) + 1) * n * (2 / 5) ^ 256) := by gcongr; exact exp_neg_le 256
    _ < 1 / 2 := by rw [dimension]; norm_num

end UniqueSink
