import ConcreteGap.Cut.Transfer.Symmetry
import ConcreteGap.Cut.Transfer.Majority

/-!
# From the tree to every cubic graph

A monotone rule on the tree gives a random cut of every finite cubic graph, whatever its short cycles.

1. The Markov field is replaced by a moving average with the same covariances (`Field/`, `Transfer/Votes`).
2. The graph is unrolled into the tree, where each Gaussian of the graph has many independent copies. These are traded for a
   single one (`Transfer/Symmetrization`). Colors then differ no more often than before (`Transfer/Invariance`), and the two
   ends of an edge agree about its color (`Transfer/Symmetry`).
3. If all Gaussians are lowered, the colors at a typical vertex are restored by a much shorter shift (`Field/MovingAverage`).
   By the isoperimetric inequality (`Gaussian/Isoperimetry`) this survives the trade, and by the heat flow (`Gaussian/Holder`)
   it gives concentration (`Transfer/Concentration`).

The moving average matches the covariances exactly, so unlike in the paper no part of `c` is lost in the first step.
-/

noncomputable section
namespace ConcreteGap
open MeasureTheory Matrix Gaussian CubicGraph

variable {F : MarkovField} {R : ℕ} {c Λ : ℝ}

namespace MovingAverage
variable (K : MovingAverage F R Λ) (rule : MonotoneRule R) {V : Type} [Fintype V] [DecidableEq V] (G : CubicGraph V)

open Classical in
/-- The colors of `G`, as a function of one Gaussian for each block. -/
def colors (z : K.Names V → ℝ) (v : V) : FourColors :=
  (decide (symmetrize (K.block G v) (Majority (rule.CenterEdge K.row)) z),
    fun i => decide (symmetrize (K.block G v) (rule.CenterEdge K.row i) z))

theorem measurable_colors : Measurable (K.colors rule G) :=
  have fair := rule.isFair_centerEdge K.row
  Measurable.of_eval fun _ => (measurable_symmetrize _ (isFair_majority fair).measurable).decide.prodMk
    (Measurable.of_eval fun i => (measurable_symmetrize _ (fair i).measurable).decide)

/-- Negating the Gaussians exchanges the two colors. -/
theorem colors_neg : ∀ᵐ z ∂stdGaussian (K.Names V),
    ∀ v, K.colors rule G (-z) v = (!(K.colors rule G z v).1, fun i => !(K.colors rule G z v).2 i) := by
  classical
  have fair := rule.isFair_centerEdge K.row
  have flips {ψ : (K.Names V → ℝ) → Prop} (fair : IsFair ψ) : ∀ᵐ z ∂stdGaussian _, decide (ψ (-z)) = !decide (ψ z) :=
    fair.not_both.mono fun z _ => by have := fair.either z; grind
  refine Filter.eventually_all.2 fun v => ?_
  filter_upwards [flips ((isFair_majority fair).symmetrize (K.block G v)),
    Filter.eventually_all.2 fun i => flips ((fair i).symmetrize (K.block G v))] with z vertex edges
  exact Prod.ext vertex (funext edges)

/-- The short shifts on the tree survive symmetrization. -/
theorem hasShortShifts_colors : HasShortShifts Λ (K.colors rule G) := by
  have fair := rule.isFair_centerEdge K.row
  have le {z z' : K.Names V → ℝ} {v : V}
      (vertex : symmetrize (K.block G v) (Majority (rule.CenterEdge K.row)) z →
        symmetrize (K.block G v) (Majority (rule.CenterEdge K.row)) z')
      (edges : ∀ i, symmetrize (K.block G v) (rule.CenterEdge K.row i) z →
        symmetrize (K.block G v) (rule.CenterEdge K.row i) z') :
      K.colors rule G z v ≤ K.colors rule G z' v :=
    ⟨Bool.le_iff_imp.2 (by simpa [colors] using vertex), fun i => Bool.le_iff_imp.2 (by simpa [colors] using edges i)⟩
  refine ⟨fun z z' h v => le (monotone_symmetrize _ (isFair_majority fair).measurable h)
    fun i => monotone_symmetrize _ (fair i).measurable h, fun u u0 => ?_⟩
  obtain ⟨h, price, makesUp⟩ := K.exists_shifts rule G u u0
  refine ⟨fun v => blockNorms (K.block G v) (h v), by simpa only [blockNorms_dot_self] using price, fun v z s s0 => ?_⟩
  have shift {ψ : (K.Local → ℝ) → Prop} (mψ : Measurable ψ) (keeps) :=
    symmetrize_shift (K.block G v) mψ (u := s • u) (h := s • h v) (z := z + s • u) (z' := z + s • blockNorms (K.block G v) (h v))
      (fun b => mul_nonneg s0 (u0 b)) keeps fun b => by simp [blockNorms_smul _ s0]
  exact le (shift (isFair_majority fair).measurable fun x x' near => Majority.mono (makesUp v s x x' s0 near))
    fun i => shift (fair i).measurable fun x x' near => makesUp v s x x' s0 near i

end MovingAverage

/-- **A rule on the tree gives a random cut of every cubic graph.** -/
theorem randomCuts_of_rule (has : F.HasRule R c) (average : F.HasMovingAverage R Λ) : RandomCuts c Λ := by
  obtain ⟨valid, ⟨K⟩⟩ := average
  intro V _ G
  let _ := Classical.decEq V
  obtain ⟨rule, good⟩ := has.exists_rule valid K.row_dot_row
  have fair := rule.isFair_centerEdge K.row
  obtain ⟨bichromatic, edges, vertex⟩ := measure_three fair (K.measure_pair rule)
  have measurable := K.measurable_colors rule G
  obtain ⟨μ, law⟩ := exists_isLawOf measurable
  refine ⟨μ, fun x mem h => ?_, Law.ext' fun f => ?_, fun v => ?_, fun v i j => ?_, fun v i => ?_,
    (K.hasShortShifts_colors rule G).concentrated (by linarith [K.two_le]) measurable law⟩
  · obtain ⟨z, rfl⟩ : ∃ z, K.colors rule G z = x := by
      by_contra! never
      simp [Law.support, Law.mass, law.pr_eq measurable, never] at mem
    simp only [MovingAverage.colors]
    rw [K.symmetrize_mate]
  · rw [Law.ex_map, law, law]
    conv_rhs => rw [← stdGaussian_map_neg]
    rw [integral_map (by fun_prop) ((measurable_of_finite f).fun_comp measurable).aestronglyMeasurable]
    exact integral_congr_ae ((K.colors_neg rule G).mono fun z flips => congrArg f (funext flips).symm)
  all_goals simp only [law.pr_eq measurable, MovingAverage.colors, ne_eq, decide_eq_decide]
  · linarith [measure_disagree_le (K.block G v) fun i => (fair i).measurable]
  · linarith [measure_differ_le (K.block G v) (fair i).measurable (fair j).measurable, edges i j]
  · linarith [measure_differ_le (K.block G v) (fair i).measurable (isFair_majority fair).measurable, vertex i]

end ConcreteGap
