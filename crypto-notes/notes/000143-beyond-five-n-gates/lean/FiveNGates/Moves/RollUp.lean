import FiveNGates.Background.Covers
import FiveNGates.Moves.OnTree
import FiveNGates.RandomCuts

/-!
# From the tree back to the graph (Lemma 9.6, Step 1)

We unroll the graph into the tree, together with the kinds of its vertices, and make the moves there. The result is no
longer a local rule, since it depends on the kinds. But it commutes with the deck transformations, and that is all that
the proof of the transfer lemma needs. This proof *trades* the Gaussians above each vertex of the graph for one uniform
variable. A trade keeps the probability of each event, and does not raise the probability that one event happens without
another.
-/

noncomputable section

namespace FiveNGates

open Finset MeasureTheory
open Bisection hiding Vertex

variable {V E : Type} {G : Multigraph V E}

/-- The vertex of the graph that lies below a variable. -/
def below (π : Cover G) (s : Site ⊕ Node) : V := π.vertex (s.elim Site.owner id)

namespace RandomPicture

variable {r : ℕ} (Q : RandomPicture r) (kind : V → Kind) (ς : Bool) (π : Cover G) (v : Node)

/-- The vertex `v` is red after the moves of party `ς`: the red party holds it, or the blue party does not. Wherever
nothing is moved, these are the same event, and so they are still the same after the trades. -/
def red : Set Sample := {Z | (Q.of Z).Holds (kind ∘ π.vertex) ς v ↔ ς}

theorem measurableSet_red : MeasurableSet (Q.red kind ς π v) := ((Q.measurable_holds _ ς v).iff measurable_const).setOf

/-- All lifts of a half-edge have the same gain, since a deck transformation takes one to another. -/
theorem exists_gain [Fintype E] (cubic : G.IsRegularOfDegree 3) :
    ∃ gain : E ⊕ E → ℝ, ∀ (π : Cover G) v i, gain (π.half v i) = Q.gain (kind ∘ π.vertex) ς v (v.step i) := by
  choose π' v' i' lift using exists_half cubic
  refine ⟨fun h => Q.gain (kind ∘ (π' h).vertex) ς (v' h) ((v' h).step (i' h)), fun π v i => ?_⟩
  obtain ⟨γ, start, step, deck⟩ := exists_deck_of_half (lift (π.half v i))
  rw [Q.gain_shift (kind := kind ∘ π.vertex) (kind' := kind ∘ (π' (π.half v i)).vertex) ς
    fun u => congrArg kind (deck u), start, step]

variable [Fintype V]

/-- Party `ς` holds the vertex `v` of the tree after the trades, if the uniform variables are `U`. -/
def HoldsTraded (U : V → ℝ) : Prop := U ∈ trade (below π) (Q.red kind ς π v) ↔ ς

variable {π v} in
/-- **The tree rolls up.** A deck transformation only renames the variables above each vertex, and these have been
traded away. So the lifts of a vertex agree. -/
theorem lifts_agree {π' : Cover G} {v' : Node} (same : π'.vertex v' = π.vertex v) :
    Q.HoldsTraded kind ς π' v' = Q.HoldsTraded kind ς π v := by
  obtain ⟨γ, rfl, deck⟩ := π.exists_deck π' same
  have sites : below π' ∘ Sum.map (Site.map γ) γ = below π := funext fun s => by cases s <;> simp [below, deck]
  have keeps (u) : (kind ∘ π'.vertex) (γ u) = (kind ∘ π.vertex) u := congrArg kind (deck u)
  unfold HoldsTraded
  rw [← sites, ← trade_comp _ (shift_injective γ) (Q.measurableSet_red kind ς π v)]
  simp only [red, ← Q.holds_shift ς keeps]
  rfl

/-- The radius stays the same. -/
theorem holdsTraded_local : DependsOn (Q.HoldsTraded kind ς π v) {w | G.toSimpleGraph.edist (π.vertex v) w ≤ r} := by
  have before : DependsOn (· ∈ Q.red kind ς π v) (near r v) :=
    fun _ _ h => congrArg (· ↔ ς = true) (Q.holds_local _ ς v h)
  refine fun U U' same => congrArg (· ↔ ς = true) (dependsOn_trade _ before ?_)
  rintro _ ⟨s, near, rfl⟩
  exact same _ ((π.image_ball v r).le ⟨_, near, rfl⟩)

/-- The probability `p_v` is the same as on the tree. -/
theorem real_holdsTraded : (uniforms V).real {U | Q.HoldsTraded kind ς π v U} = Q.holds (kind ∘ π.vertex) ς v := by
  have measurable := Q.measurableSet_red kind ς π v
  have traded := uniforms_trade (below π) measurable
  cases ς
  · have complement := probReal_compl_eq_one_sub (μ := uniforms V) (measurableSet_trade (below π) measurable)
    rw [traded, ← probReal_compl_eq_one_sub measurable] at complement
    simpa [HoldsTraded, red, Set.compl_def, holds, prob] using complement
  · simpa [HoldsTraded, red, holds, prob] using traded

/-- A party sends no more often than on the tree. -/
theorem real_sendsTraded_le (u : Node) :
    (uniforms V).real {U | Q.HoldsTraded kind ς π u U ∧ ¬Q.HoldsTraded kind ς π v U} ≤
      prob fun Z => (Q.of Z).Holds (kind ∘ π.vertex) ς u ∧ ¬(Q.of Z).Holds (kind ∘ π.vertex) ς v := by
  have traded (u v) :=
    uniforms_trade_diff_le (below π) (Q.measurableSet_red kind ς π u) (Q.measurableSet_red kind ς π v)
  have diff {α : Type} (A B : Set α) : A \ B = {x | x ∈ A ∧ x ∉ B} := rfl
  cases ς
  · simpa [HoldsTraded, red, diff, prob, and_comm] using traded v u
  · simpa [HoldsTraded, red, diff, prob] using traded u v

variable {kind π v} in
/-- The two regions overlap only in XOR gates and forks. -/
theorem exists_not_holdsTraded (other : kind (π.vertex v) = .other) (U : V → ℝ) : ∃ ς, ¬Q.HoldsTraded kind ς π v U := by
  have agree : Q.red kind false π v = Q.red kind true π v := by
    simp [red, Picture.holds_of_other (kind := kind ∘ π.vertex) (v := v) other]
  simp [HoldsTraded, agree, em]

/-- **Step 1.** Random regions of the graph that are held as often as those of the tree, and cut no more often. -/
theorem exists_regions [Fintype E] (cubic : G.IsRegularOfDegree 3) : ∃ X : RandomRegions V (3 * 2 ^ r),
    (∀ R ∈ X.law.support, ∀ w, kind w = .other → ∃ ς, w ∉ R ς) ∧
    (∀ ς (π : Cover G) v, X.holds ς (π.vertex v) = Q.holds (kind ∘ π.vertex) ς v) ∧
    ∀ ς (π : Cover G) u v, tree.Adj u v → X.sends ς (π.vertex u) (π.vertex v) ≤ Q.charge (kind ∘ π.vertex) ς u v := by
  choose π above using exists_cover cubic
  let X : RandomRegions V (3 * 2 ^ r) := {
    region := fun U ς => {w | Q.HoldsTraded kind ς (π w) root U}
    measurable := fun ς w => (measurableSet_trade _ (Q.measurableSet_red kind ς (π w) root)).mem.iff measurable_const
    reads := fun v => {w | G.toSimpleGraph.edist v w ≤ r}
    dependsOn := fun ς w => by simpa only [above, Set.mem_ofPred_eq] using Q.holdsTraded_local kind ς (π w) root
    few := sum_near_le cubic r }
  have mem (U ς) (π' : Cover G) (v) : (π'.vertex v ∈ X.region U ς) = Q.HoldsTraded kind ς π' v U :=
    congrFun (Q.lifts_agree kind ς (above _)) U
  refine ⟨X, X.of_mem_support fun U w other => Q.exists_not_holdsTraded (by rwa [above]) U,
    fun ς π v => ?_, fun ς π u v adj => ?_⟩
  · simp only [RandomRegions.holds, X.pr_law, mem, real_holdsTraded]
  · simp only [RandomRegions.sends, X.pr_law, mem]
    exact (Q.real_sendsTraded_le kind ς π v u).trans (Q.prob_sends_le _ ς adj)

end RandomPicture

end FiveNGates
