import Bisection.Background.LocalRules
import Bisection.Transfer.Balance
import Bisection.Transfer.Rebalancing
import Bisection.Transfer.Trade

/-! # From the tree to any graph (Sections 3 and 6)

Unroll the graph into the tree (`Transfer/Cover.lean`), run the rule there, and trade the Gaussians at the lifts of each
vertex for one threshold (`Transfer/Threshold.lean`, `Transfer/Trade.lean`). The lifts of a vertex then agree, so the
tree rolls up. The halves are nearly equal (`Transfer/Balance.lean`), and moving a few vertices makes them exactly equal
(`Transfer/Rebalancing.lean`). -/

open Finset MeasureTheory

namespace Bisection

variable {V E : Type} [Fintype V] {G : Multigraph V E} {R : ℕ} {col : Rule}

/-! ## The transfer lemma -/

/-- The event that the vertex `v` of the tree is red, after the Gaussians above each vertex of `G` have been traded. -/
def tradedRed (col : Rule) (π : Cover G) (v : Vertex) : Set (V → ℝ) :=
  trade (fun s => π.vertex s.owner) {Z | col Z v = true}

theorem IsLocalRule.measurableSet_red (rule : IsLocalRule R col) (v : Vertex) : MeasurableSet {Z | col Z v = true} :=
  rule.measurable.eval (.singleton true)

/-- **The tree rolls up.** A deck transformation takes one lift of a vertex to any other. It only renames the Gaussians
above each vertex, and these have been traded away. -/
theorem IsLocalRule.lifts_agree (rule : IsLocalRule R col) {π π' : Cover G} {v v' : Vertex}
    (same : π'.vertex v' = π.vertex v) : tradedRed col π' v' = tradedRed col π v := by
  obtain ⟨γ, rfl, deck⟩ := π.exists_deck π' same
  simpa [tradedRed, rule.commutes, Function.comp_def (fun s : Site => π'.vertex s.owner), deck] using
    trade_comp (fun s => π'.vertex s.owner) (Site.map_injective γ) (rule.measurableSet_red v)

/-- Two colors differ if either is red without the other. -/
theorem measureReal_ne {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {f g : Ω → Bool}
    (hf : Measurable f) (hg : Measurable g) : P.real {ω | f ω ≠ g ω} =
      P.real ({ω | f ω = true} \ {ω | g ω = true}) + P.real ({ω | g ω = true} \ {ω | f ω = true}) := by
  refine .trans ?_ (measureReal_symmDiff_eq (hf (.singleton true)) (hg (.singleton true)))
  exact congrArg _ (Set.ext fun ω => by cases hf : f ω <;> simp [hf, Set.mem_symmDiff])

/-- **Lemma 6.2.** A vertex takes the color that its lifts have after the trades. -/
theorem transfer : Transfer := by
  classical
  intro R col rule V E _ _ G cubic
  choose π above using exists_cover cubic
  have red := rule.measurableSet_red
  have measurable (w : V) : Measurable fun U => decide (U ∈ tradedRed col (π w) root) :=
    (measurableSet_trade _ (red root)).mem.decide
  refine ⟨fun U w => U ∈ tradedRed col (π w) root, Measurable.of_eval measurable,
    fun w => ?_, fun e => ?_, fun w => ?_⟩
  · -- (a) The trades keep probabilities.
    simp only [decide_eq_true_eq]
    exact uniforms_trade _ (red root)
  · -- (b) The edge has a lift, which the trades make no more likely to be cut.
    obtain ⟨i, lift⟩ := (π (G.tail e)).exists_step (.inl e) (above _).symm
    rw [← (same_everywhere R col rule).2 _ _ (root.adj_step i), measureReal_ne _ (measurable _) (measurable _),
      measureReal_ne _ rule.measurable.eval rule.measurable.eval]
    simp only [decide_eq_true_eq, Set.ofPred_mem_eq, rule.lifts_agree ((above (G.head e)).trans lift.symm)]
    exact add_le_add (uniforms_trade_diff_le _ (red _) (red _)) (uniforms_trade_diff_le _ (red _) (red _))
  · -- (c) The rule reads only variables above the ball around `w`.
    refine fun U U' agree => decide_eq_decide.2 (dependsOn_trade _ (A := {Z | col Z root = true})
      (fun _ _ same => congrArg (· = true) (rule.dependsOn root same)) ?_).to_iff
    rintro _ ⟨s, near, rfl⟩
    exact agree _ (by simpa only [above] using ((π w).image_ball root R).le ⟨s.owner, near, rfl⟩)

/-! ## Bisections -/

variable [Fintype E]

theorem HasBisection.mono {k k' : ℝ} (h : HasBisection G k) (le : k ≤ k') : HasBisection G k' :=
  h.imp fun _ ⟨half, cut⟩ => ⟨half, cut.trans le⟩

/-- **Theorem 6.4.** Take expectations in the rebalancing lemma. -/
theorem bisection_from_rule : BisectionFromRule := by
  classical
  intro R col rule V E _ _ G cubic
  obtain ⟨col', measurable, red, cut, radius⟩ := transfer R col rule V E G cubic
  obtain ⟨μ, law⟩ := exists_law (uniforms V) measurable
  have cuts : (μ.ex fun c => #(G.cut (reds c))) ≤ 3 / 2 * cutProbability col * Fintype.card V := by
    have edges : (Fintype.card E : ℝ) = 3 / 2 * Fintype.card V := by
      linarith [show (3 * Fintype.card V : ℝ) = 2 * Fintype.card E from mod_cast three_mul_card_vertices cubic]
    have cutEdges (c : V → Bool) : G.cut (reds c) = ({e | c (G.tail e) ≠ c (G.head e)} : Finset E) := by
      ext e
      cases h : c (G.tail e) <;> simp [reds, h]
    simp only [cutEdges, Law.ex_card_filter, law]
    exact (sum_le_sum fun e _ => cut e).trans_eq (by simp [edges]; ring)
  have independent (w w' : V) (far : ¬G.toSimpleGraph.edist w w' ≤ (2 * R : ℕ)) :
      (μ.pr fun c => c w = true ∧ c w' = true) = redProbability col * redProbability col := by
    have colors : ProbabilityTheory.IndepFun (col' · w) (col' · w') (uniforms V) := by
      rw [show uniforms V = _ from (Measure.infinitePi_eq_pi fun _ => uniform).symm]
      refine indepFun_of_dependsOn _ measurable.eval measurable.eval (radius w) (radius w') <|
        Set.disjoint_left.2 fun x near near' => far ?_
      rw [two_mul, Nat.cast_add]
      exact SimpleGraph.edist_triangle.trans (add_le_add near (SimpleGraph.edist_comm.trans_le near'))
    have product := congrArg ENNReal.toReal (colors.measure_inter_preimage_eq_mul {true} {true} trivial trivial)
    exact (law _).trans ((product.trans ENNReal.toReal_mul).trans (congrArg₂ _ (red w) (red w')))
  have balanced := ex_imbalance_le cubic μ (fun w => (law _).trans (red w)) independent
  obtain ⟨c, good⟩ := μ.exists_le_ex fun c => #(G.cut (reds c)) + |(#(reds c) : ℝ) - Fintype.card V / 2|
  rw [Law.ex_add] at good
  exact (rebalancing V E G cubic (reds c)).mono (by rw [bias]; linarith)

/-- A rule that beats `c` by `1 / 2 ^ k` gives `c N` from `N = 2 ^ (2R + 2k + 4)` on, where the error term of
Theorem 6.4 is at most `N / 2 ^ k`. -/
theorem IsLocalRule.hasBisection (rule : IsLocalRule R col) {c : ℝ} {k n : ℕ}
    (room : 3 / 2 * cutProbability col + bias col + (1 / 2) ^ k ≤ c) (hn : 2 * (R + k + 2) ≤ n)
    (cubic : G.IsRegularOfDegree 3) (large : 2 ^ n ≤ Fintype.card V) : HasBisection G (c * Fintype.card V) := by
  refine (bisection_from_rule R col rule V E G cubic).mono ?_
  generalize Fintype.card V = N at large
  have root_large : (2 : ℝ) ^ (R + k + 2) ≤ √N := Real.le_sqrt_of_sq_le <| by
    rw [← pow_mul']
    exact_mod_cast (Nat.pow_le_pow_right two_pos hn).trans large
  have one : (1 : ℝ) ≤ 2 ^ R * √N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ((one_le_pow₀ one_le_two).trans root_large)
  have error : 2 ^ R * √N + 2 ≤ (1 / 2 : ℝ) ^ k * N := calc
    _ ≤ 4 * (2 ^ R * √N) := by linarith
    _ = (1 / 2) ^ k * (2 ^ (R + k + 2) * √N) := by rw [one_div_pow]; field_simp; ring
    _ ≤ (1 / 2) ^ k * (√N * √N) := by gcongr
    _ = (1 / 2 : ℝ) ^ k * N := by rw [Real.mul_self_sqrt N.cast_nonneg]
  linarith [mul_le_mul_of_nonneg_right room (N.cast_nonneg : (0 : ℝ) ≤ N)]

/-- **The tree is the worst case,** because the error term of Theorem 6.4 is `o(N)`. -/
theorem tree_is_worst_case : TreeIsWorstCase := by
  intro R col rule c beats
  obtain ⟨k, room⟩ := exists_pow_lt_of_lt_one (sub_pos.2 beats) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, fun V E _ _ G => rule.hasBisection (k := k) (by linarith) le_rfl⟩

/-- **Theorem 1.1 follows from Proposition 7.1,** whose rule has `3ν/2 + ε ≤ 0.12019`. -/
theorem GoodRuleExists.smallBisections : GoodRuleExists → SmallBisections :=
  fun ⟨_, rule, cut, bias⟩ _ _ _ _ _ => rule.hasBisection (k := 17) (by norm_num at cut bias ⊢; linarith) (by norm_num)

end Bisection
