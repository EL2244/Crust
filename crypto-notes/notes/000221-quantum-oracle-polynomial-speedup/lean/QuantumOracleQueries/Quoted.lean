import AaronsonAmbainis.Simulation
import QuantumOracleQueries.Fakes.Conditioning
import QuantumOracleQueries.Statements.PartII
import Shared.Cryptography.Ideal.Basic

/-!
# Section 5: the two quoted results

Both are proved in the project `aaronson-ambainis-proof`, for every finite product space, as `quantum_simulation` and
`thin_tails_from_squares`. Here they are restated for the fakes of a partial assignment.
-/

noncomputable section
namespace QuantumOracleQueries
open AaronsonAmbainis
open Cryptography (QueryAlg)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The fakes of `ρ` form a product space. -/
abbrev fakeSpace (ρ : List (X × Y)) : ProductSpace where
  Coord := X
  Value _ := Y
  marginal i := (unif Y).map fun y => reprogram ρ (fun _ => y) i

theorem law_fakeSpace (ρ : List (X × Y)) : (fakeSpace ρ).law = fake ρ := by
  rw [ProductSpace.law, Law.pi_map, fake, unif_fun]
  refine Law.map_congr _ fun G => funext fun i => ?_
  by_cases hi : i ∈ dom ρ
  · exact reprogram_of_mem hi _ _
  · rw [reprogram_of_notMem hi, reprogram_of_notMem hi]

/-- A decision tree does not depend on how its input is distributed. -/
theorem exists_uniform_tree {ρ : List (X × Y)} (tree : QueryTree (fakeSpace ρ) ℝ) :
    ∃ same : QueryTree (.uniform X Y) ℝ, ∀ H : X → Y, same.queries H = tree.queries H ∧ same.eval H = tree.eval H := by
  induction tree with
  | output b => exact ⟨.output b, fun _ => ⟨rfl, rfl⟩⟩
  | read S next ih =>
    choose same h using ih
    exact ⟨.read S same, fun H => ⟨congrArg (S.card + ·) (h _ H).1, (h _ H).2⟩⟩

/-- A shallow decision tree approximates the acceptance probability on all but exponentially few fakes. -/
theorem QuantumQueryAlgorithm.exists_tree (A : QuantumQueryAlgorithm X Y Bool) (ρ : List (X × Y)) {T k : ℕ} {ε : ℝ}
    (hT : 1 ≤ T) (few : A.queries ≤ T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hk : 1 ≤ k) :
    ∃ g : QueryAlg X Y ℝ, g.AtMost ⌊2 ^ 26 * T ^ 5 * k ^ 3 / ε ^ 3⌋₊ ∧ (∀ H, g.run H ∈ Set.Icc 0 1) ∧
      (fake ρ).pr (fun H => ε < |(A.run H).mass true - g.run H|) ≤ 3 / 2 ^ k := by
  obtain ⟨tree, depth, bounded, accurate⟩ :=
    (quantum_simulation (fakeSpace ρ) ⟨A.Answer, A.gate, A.gate_isUnitary⟩ A.algorithm T ε hT few hε hε1).2 k hk
  obtain ⟨same, h⟩ := exists_uniform_tree tree
  obtain ⟨g, cost, run⟩ := same.exists_queryAlg fun H => (Nat.cast_le.2 (h H).1.le).trans (depth H)
  have value (H : X → Y) : g.run H = tree.eval H := (run H).trans (h H).2
  have accept (H : X → Y) : (A.run H).mass true = A.algorithm.acceptance (A.oracle H) :=
    A.algorithm.pr_law (Shared.Quantum.isIsometry_controlled fun i => A.gate_isUnitary i (H i)) _
  refine ⟨g, cost, fun H => value H ▸ bounded H, ?_⟩
  simp only [value, accept, ← law_fakeSpace]
  exact accurate

/-- The same tree, without the queries whose answers are in `ρ` or have been seen before. -/
def prune {β : Type} : QueryAlg X Y β → List (X × Y) → QueryAlg X Y β
  | .ret b, _ => .ret b
  | .ask i next, ρ =>
      if i ∈ dom ρ then prune (next (reprogram ρ Classical.ofNonempty i)) ρ else .ask i fun y => prune (next y) (ρ ++ [(i, y)])

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem prune_spec {β : Type} (g : QueryAlg X Y β) (ρ : List (X × Y)) :
    (∀ D, g.AtMost D → (prune g ρ).AtMost D) ∧ ∀ H, (prune g ρ).run H = g.run (reprogram ρ H) ∧
      ((prune g ρ).asked H).Nodup ∧ ∀ i ∈ (prune g ρ).asked H, i ∉ dom ρ := by
  induction g generalizing ρ with
  | ret b => simp [prune]
  | ask i next ih =>
    rw [prune]
    split_ifs with read
    · refine ⟨fun D depth => ?_, fun H => ⟨?_, ((ih _ ρ).2 H).2⟩⟩
      · cases D with
        | zero => exact depth.elim
        | succ D => exact ((ih _ ρ).1 D (depth _)).mono D.le_succ
      · rw [((ih _ ρ).2 H).1, QueryAlg.run_ask, reprogram_of_mem read H Classical.ofNonempty]
    · refine ⟨fun D depth => ?_, fun H => ?_⟩
      · cases D with
        | zero => exact depth.elim
        | succ D => exact fun y => (ih y _).1 D (depth y)
      · obtain ⟨run, distinct, unread⟩ := (ih (H i) (ρ ++ [(i, H i)])).2 H
        simp only [dom_append, dom_cons, dom_nil, Finset.mem_union, Finset.mem_insert, not_or] at unread
        refine ⟨?_, List.nodup_cons.2 ⟨fun again => (unread i again).2.1 rfl, distinct⟩,
          List.forall_mem_cons.2 ⟨read, fun j hj => (unread j hj).1⟩⟩
        rw [QueryAlg.run_ask, run, QueryAlg.run_ask, reprogram_of_notMem read, reprogram_append, reprogram_cons, reprogram_nil,
          Function.update_eq_self]

/-- **Theorem 5.1.** The tree can be taken to query distinct positions, all of them unread. -/
theorem tree_on_unread : TreeOnUnread := by
  classical
  intro X Y _ _ _ _ A ρ T k ε hT few hε hε1 hk
  obtain ⟨g, depth, bounded, accurate⟩ := A.exists_tree ρ hT few hε hε1 hk
  obtain ⟨shallow, spec⟩ := prune_spec g ρ
  have twice (G : X → Y) : reprogram ρ (reprogram ρ G) = reprogram ρ G := reprogram_congr fun _ hi => reprogram_of_notMem hi G
  generalize ⌊2 ^ 26 * T ^ 5 * k ^ 3 / ε ^ 3⌋₊ = D at depth ⊢
  refine ⟨prune g ρ, shallow D depth, fun H => ⟨(spec H).2.1, fun i hi => mt List.mem_toFinset.2 ((spec H).2.2 i hi), ?_⟩,
    accurate.trans_eq' ?_⟩
  · rw [(spec H).1]
    exact bounded _
  rw [fake, Law.pr_map, Law.pr_map]
  exact Law.pr_congr _ fun G => by rw [(spec _).1, twice]

/-- A function has a median on the fakes of `ρ`. -/
theorem exists_median_on_fakes (f : (X → Y) → ℝ) (ρ : List (X × Y)) :
    ∃ μ : ℝ, 1 / 2 ≤ (fake ρ).pr (f · ≤ μ) ∧ 1 / 2 ≤ (fake ρ).pr (μ ≤ f ·) := by
  obtain ⟨_, below, above⟩ := exists_median (Ω := .uniform X Y) fun G => f (reprogram ρ G)
  rw [law_uniform] at below above
  exact ⟨_, below, above⟩

/-- **Proposition 5.2.** -/
theorem thin_tails_on_fakes : ThinTailsOnFakes := by
  intro X Y _ _ _ _ _ f W ρ L ε μ k hL hε hk nonneg total change light below above
  have median : IsMedian (Ω := .uniform X Y) (fun G => f (reprogram ρ G)) μ := by
    constructor <;> rw [law_uniform]
    exacts [below, above]
  have tails := thin_tails_from_squares (.uniform X Y) (fun G => f (reprogram ρ G))
    (fun G i => if i ∈ dom ρ then 0 else W (reprogram ρ G) i) L ε _ k hL ⟨fun G i => ?_, fun G => ?_⟩ (fun G G' => ?_) hε hk
    (fun i => ?_) median
  · rwa [law_uniform] at tails
  · split_ifs; exacts [le_rfl, nonneg _ i]
  · exact (total (reprogram ρ G)).trans' (Finset.sum_le_sum fun i _ => by split_ifs; exacts [nonneg _ i, le_rfl])
  · rw [← sq_abs, abs_sub_comm]
    refine (change _ _).trans_eq ((Finset.sum_filter ..).trans (Finset.sum_congr rfl fun i _ => ?_))
    by_cases hi : i ∈ dom ρ
    · simp [hi, reprogram_of_mem hi G G']
    · simp [hi, reprogram_of_notMem hi]
  · by_cases hi : i ∈ dom ρ
    · simp only [expectedWeight, hi, ite_true, Law.ex_const]; positivity
    · simpa only [expectedWeight, hi, ite_false, law_uniform, ex_fake] using light i (mt List.mem_toFinset.2 hi)

end QuantumOracleQueries
