import Bisection.Rule.Field
import Bisection.Rule.Smoothing

/-! # An integral recursion (Section 7.2)

The labels on the two sides of an edge are correlated, but only through the fields on its two arcs. So the law of the
labels in a branch is recorded as a function of these two numbers. Lemma 7.3 has two formulas for it, `edge_formula` and
`vertex_formula`. Both come from `IsDensity.glue`, which joins two independent branches.

The paper's `D_h` and `P_h` are linear in `h`, and here they are measures on the labels of a branch. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Bisection

local notation "X" => branchField
local notation "𝟙[" A "]" => Set.indicator A fun _ => (1 : ℝ≥0∞)

/-- The labels in a branch with the variables `ω`, if the field on the arc that enters it is `y`. -/
def branchLabels (ω : BranchSite → ℝ) (y : ℝ) : Branch
  | [] => labelOf (X (behind ω false) + X (behind ω true) + y + σ * ω .top)
  | b :: p => branchLabels (behind ω b) (β * (X (behind ω !b) + y) + τ * ω (.down b)) p

/-- The `D` of (7.4). It is `φ 1 x` times the law of the labels in a branch, given that the field is `x` on the arc that
leaves the branch and `y` on the arc that enters it. -/
def branchD (x y : ℝ) : Measure Branch :=
  ((gaussians BranchSite).withDensity fun ω => φₑ τ (x - β * (X (behind ω false) + X (behind ω true)))).map
    (branchLabels · y)

/-- The `P` of (7.4). In place of the field on the entering arc, it is given the sum `z` on the two arcs behind that. -/
def branchP (x z : ℝ) : Measure Branch := (volume.withDensity fun y => φₑ τ (y - β * z)).bind (branchD x)

/-! ## The labels in a branch -/

/-- Almost surely, the labels in a branch are functions of its own variables and of the field on the entering arc. -/
theorem ae_branch_idealLabels : ∀ᵐ Z ∂gaussians Site, ∀ (u : Vertex) (i : Fin 3),
    branch (idealLabels Z) u i = branchLabels (branchVariables Z u i) (idealField Z (u.step i) i) := by
  filter_upwards [ae_idealField_eq] with Z recursion u i
  funext p
  induction p generalizing u i with
  | nil =>
    have rotate (f : Fin 3 → ℝ) : ∑ j, f j = f (i + 1) + f (i + 2) + f i := by
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    rw [branch_nil, idealLabels, labelsOf, rotate]
    rfl
  | cons b p ih =>
    have others (f : Fin 3 → ℝ) : f (otherLetter i b + 1) + f (otherLetter i b + 2) = f (otherLetter i !b) + f i := by
      fin_cases i <;> cases b <;> first | rfl | exact add_comm _ _
    have below := ih (u.step (otherLetter i b)) (otherLetter i b)
    rw [Vertex.step_step, recursion, others fun j => idealField Z (u.step j) j] at below
    cases b <;> exact below

@[fun_prop] theorem measurable_branchLabels {Ω : Type} [MeasurableSpace Ω] {ω : Ω → BranchSite → ℝ} {y : Ω → ℝ}
    (hω : Measurable ω) (hy : Measurable y) : Measurable fun a => branchLabels (ω a) (y a) := by
  refine Measurable.of_eval fun p => ?_
  induction p generalizing ω y with
  | nil => exact measurable_labelOf.fun_comp (by fun_prop)
  | cons b p ih =>
    simp only [branchLabels]
    exact ih (by fun_prop) (by fun_prop)

/-! ## `D` and `P` as integrals -/

variable {A B : Set Branch}

theorem branchD_apply (hA : MeasurableSet A) (x y : ℝ) : branchD x y A =
    ∫⁻ ω, φₑ τ (x - β * (X (behind ω false) + X (behind ω true))) * 𝟙[A] (branchLabels ω y) ∂gaussians _ := by
  have labels : Measurable (branchLabels · y) := by fun_prop
  rw [branchD, Measure.map_apply labels hA, withDensity_apply _ (labels hA), ← lintegral_indicator (labels hA)]
  refine lintegral_congr fun ω => ?_
  by_cases h : branchLabels ω y ∈ A <;> simp [h]

theorem measurable_branchD (hA : MeasurableSet A) {Ω : Type} [MeasurableSpace Ω] {x y : Ω → ℝ}
    (hx : Measurable x := by fun_prop) (hy : Measurable y := by fun_prop) :
    Measurable fun a => branchD (x a) (y a) A := by
  simp only [branchD_apply hA]
  fun_prop

theorem branchP_apply (hA : MeasurableSet A) (x z : ℝ) : branchP x z A = ∫⁻ y, φₑ τ (y - β * z) * branchD x y A := by
  have each (B : Set Branch) (hB : MeasurableSet B) : Measurable (branchD x · B) := measurable_branchD hB
  rw [branchP, Measure.bind_apply hA (Measure.measurable_of_measurable_coe _ each).aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (each A hA)

theorem branchP_eq_gaussianMean (hA : MeasurableSet A) (x z : ℝ) :
    branchP x z A = gaussianMean (β * z) τ (branchD x · A) :=
  (branchP_apply hA x z).trans (gaussianMean_eq_lintegral τ_pos (measurable_branchD hA)).symm

/-- The total mass of `D` is the density of the field on the arc that leaves the branch. -/
theorem branchD_univ (x y : ℝ) : branchD x y Set.univ = φₑ 1 x := by
  have positive : 0 < 1 - τ ^ 2 := by norm_num [τ]
  rw [← gaussianMean_φₑ (Real.sqrt_pos.2 positive) τ_pos (by rw [Real.sq_sqrt positive.le]; ring)]
  simpa [branchD_apply .univ, gaussianMean] using lintegral_comp_gaussian
    (hasLaw_gather measurable_branchField hasLaw_branchField) (G := fun w => φₑ τ (x - w)) (by fun_prop)

theorem branchP_univ (x z : ℝ) : branchP x z Set.univ = φₑ 1 x := by
  simp only [branchP_eq_gaussianMean .univ, branchD_univ, gaussianMean_const]

instance (x y : ℝ) : IsFiniteMeasure (branchD x y) := ⟨branchD_univ x y ▸ ENNReal.ofReal_lt_top⟩

instance (x z : ℝ) : IsFiniteMeasure (branchP x z) := ⟨branchP_univ x z ▸ ENNReal.ofReal_lt_top⟩

/-- The three variables at the top of a branch add Gaussian noise to the field `w` at the top vertex and to the fields
`y'` and `y''` on the arcs to its children. -/
theorem branchD_eq_split (hA : MeasurableSet A) (x y : ℝ) : branchD x y A =
    ∫⁻ ω', ∫⁻ ω'', (φₑ τ (x - β * (X ω' + X ω'')) *
      gaussianMean (X ω' + X ω'' + y) σ fun w =>
      gaussianMean (β * (X ω'' + y)) τ fun y' =>
      gaussianMean (β * (X ω' + y)) τ fun y'' =>
        𝟙[A] (.join (labelOf w) (branchLabels ω' y') (branchLabels ω'' y''))) ∂gaussians _ ∂gaussians _ := by
  have finite (a : ℝ) : φₑ τ a ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [gaussianMean, ← lintegral_const_mul' _ _ (finite _)]
  rw [← lintegral_split_branch (by fun_prop), branchD_apply hA]
  refine lintegral_congr fun ω => congrArg (_ * 𝟙[A] ·) (funext fun p => ?_)
  rcases p with _ | ⟨_ | _, p⟩ <;> rfl

theorem ofReal_labelProbability (l : Label) (s : ℝ) :
    .ofReal (labelProbability l s) = gaussianMean s σ fun w => 𝟙[{l}] (labelOf w) := by
  have event : MeasurableSet {w | labelOf (s + σ * w) = l} := by measurable_set
  rw [labelProbability, ofReal_measureReal, ← one_mul (stdNormal _), ← lintegral_indicator_const event]
  rfl

/-! ## Conditioning on the field -/

/-- For each value of the parameter `y`, the number `K x y` is `φ 1 x` times the mean of `h ω y`, given that the field
on the arc that leaves the branch is `x`. -/
structure IsDensity (h : (BranchSite → ℝ) → ℝ → ℝ≥0∞) (K : ℝ → ℝ → ℝ≥0∞) : Prop where
  measurable : Measurable fun p : (BranchSite → ℝ) × ℝ => h p.1 p.2
  measurable_density : Measurable fun p : ℝ × ℝ => K p.1 p.2
  mean : ∀ y (F : ℝ → ℝ≥0∞), Measurable F → ∫⁻ ω, F (X ω) * h ω y ∂gaussians _ = ∫⁻ x, F x * K x y

/-- `D` has the meaning that the paper gives it. The labels do not read the noise on the arc that leaves the branch, so
that variable can be integrated first. -/
theorem isDensity_branchD (hA : MeasurableSet A) :
    IsDensity (fun ω y => 𝟙[A] (branchLabels ω y)) fun x y => branchD x y A := by
  refine ⟨by fun_prop, measurable_branchD hA, fun y F hF => ?_⟩
  have unread (ω : BranchSite → ℝ) (z : ℝ) : branchLabels (Function.update ω .up z) y = branchLabels ω y := by
    funext p
    cases p <;> simp [branchLabels]
  calc _ = ∫⁻ ω, F (β * (X (behind ω false) + X (behind ω true)) + τ * ω .up) * 𝟙[A] (branchLabels ω y) ∂gaussians _ :=
        lintegral_congr_ae (ae_branchField_eq.mono fun ω recursion => congrArg (F · * _) recursion)
    _ = ∫⁻ ω, gaussianMean (β * (X (behind ω false) + X (behind ω true))) τ (F · * 𝟙[A] (branchLabels ω y))
        ∂gaussians _ := by
        rw [lintegral_gaussians_update BranchSite.up (by fun_prop)]
        simp [gaussianMean, unread]
    _ = _ := by
        simp (disch := fun_prop) only [gaussianMean_eq_lintegral τ_pos, branchD_apply hA, ← lintegral_const_mul]
        rw [lintegral_lintegral_swap (by fun_prop)]
        exact lintegral_congr fun x => lintegral_congr fun ω => mul_left_comm _ _ _

variable {h h' : (BranchSite → ℝ) → ℝ → ℝ≥0∞} {K K' : ℝ → ℝ → ℝ≥0∞}

/-- The parameter may be drawn from a Gaussian. -/
theorem IsDensity.smooth (density : IsDensity h K) {m : ℝ → ℝ} (hm : Measurable m) (s : ℝ) :
    IsDensity (fun ω z => gaussianMean (m z) s (h ω)) fun x z => gaussianMean (m z) s (K x) := by
  obtain ⟨mh, mK, mean⟩ := density
  refine ⟨by fun_prop, by fun_prop, fun z F hF => ?_⟩
  simp (disch := fun_prop) only [gaussianMean, ← lintegral_const_mul]
  rw [lintegral_lintegral_swap (by fun_prop), lintegral_lintegral_swap (μ := volume) (by fun_prop)]
  exact lintegral_congr fun w => mean _ F hF

/-- Two independent branches, each of which reads the field of the other, remain independent given the two fields. -/
theorem IsDensity.glue (first : IsDensity h K) (second : IsDensity h' K') (W : ℝ → ℝ → ℝ≥0∞)
    (hW : Measurable fun p : ℝ × ℝ => W p.1 p.2) :
    ∫⁻ ω, ∫⁻ ω', W (X ω) (X ω') * h ω (X ω') * h' ω' (X ω) ∂gaussians _ ∂gaussians _ =
      ∫⁻ x, ∫⁻ x', W x x' * K x x' * K' x' x := by
  obtain ⟨mh, mK, mean⟩ := first
  obtain ⟨mh', mK', mean'⟩ := second
  calc _ = ∫⁻ ω, (∫⁻ x', W (X ω) x' * h ω x' * K' x' (X ω)) ∂gaussians _ :=
        lintegral_congr fun ω => mean' _ (fun x' => W (X ω) x' * h ω x') (by fun_prop)
    _ = ∫⁻ x', (∫⁻ ω, W (X ω) x' * h ω x' * K' x' (X ω) ∂gaussians _) := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x', ∫⁻ x, W x x' * K x x' * K' x' x := lintegral_congr fun x' => by
        simpa only [mul_right_comm _ (K' _ _)] using mean x' (fun x => W x x' * K' x' x) (by fun_prop)
    _ = _ := lintegral_lintegral_swap (by fun_prop)

/-! ## Lemma 7.3 -/

/-- **Equation (7.5):** the joint law of the labels on the two sides of an edge. -/
theorem edge_formula (hA : MeasurableSet A) (hB : MeasurableSet B) (u : Vertex) (i : Fin 3) :
    gaussians Site {Z | branch (idealLabels Z) u i ∈ A ∧ branch (idealLabels Z) (u.step i) i ∈ B} =
      ∫⁻ x, ∫⁻ y, branchD x y A * branchD y x B := by
  have glued := (isDensity_branchD hA).glue (isDensity_branchD hB) (fun _ _ => 1) measurable_const
  simp only [one_mul] at glued
  rw [← glued, ← lintegral_both_branches u i (by fun_prop), ← one_mul (gaussians Site _),
    ← lintegral_indicator_const (by measurable_set)]
  refine lintegral_congr_ae (ae_branch_idealLabels.mono fun Z labels => ?_)
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, labels, idealField, Vertex.step_step, ite_zero_mul_ite_zero,
    one_mul]

/-- **Equation (7.6):** the law of the labels in a branch, from those in the two branches behind its top vertex. -/
theorem vertex_formula (hA : MeasurableSet A) (hB : MeasurableSet B) (l : Label) (x y : ℝ) :
    branchD x y (Branch.node l A B) = ∫⁻ x', ∫⁻ x'', φₑ τ (x - β * (x' + x'')) *
      .ofReal (labelProbability l (x' + x'' + y)) * branchP x' (x'' + y) A * branchP x'' (x' + y) B := by
  have hl := MeasurableSet.singleton l
  have factors (l' : Label) (t' t'' : Branch) :
      𝟙[Branch.node l A B] (.join l' t' t'') = 𝟙[{l}] l' * 𝟙[A] t' * 𝟙[B] t'' := by
    have : Branch.join l' t' t'' ∈ Branch.node l A B ↔ l' = l ∧ t' ∈ A ∧ t'' ∈ B := .rfl
    classical
    simp only [Set.indicator_apply, this, ite_zero_mul_ite_zero, one_mul, Set.mem_singleton_iff, and_assoc]
  have shift : Measurable fun z => β * (z + y) := by fun_prop
  simp only [branchP_eq_gaussianMean hA, branchP_eq_gaussianMean hB, ofReal_labelProbability]
  rw [branchD_eq_split (Branch.measurableSet_node l hA hB)]
  refine .trans ?_
    (((isDensity_branchD hA).smooth shift τ).glue ((isDensity_branchD hB).smooth shift τ) _ (by fun_prop))
  simp (disch := fun_prop) only [factors, gaussianMean_const_mul, gaussianMean_mul_const]
  simp only [mul_assoc]

end Bisection
