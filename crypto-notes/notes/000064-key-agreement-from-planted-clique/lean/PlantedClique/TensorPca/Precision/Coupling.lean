import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Mixture

/-!
# Comparing an experiment in real numbers with a finite one

If the outcome of an experiment `μ` in real numbers is rounded by a random map `K`, the result is the finite law
`μ.mixture K`. This file has the rules for rearranging such laws, and for comparing them with an experiment that is
finite from the start. To do so we couple the first draws of the two experiments (`Coupled`), and then compare what
follows them (`Coupled.close`).
-/

noncomputable section

namespace PlantedClique

open Finset MeasureTheory

variable {Ω X X' Y Y' ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [Fintype ι]

/-! ## Finite laws that depend measurably on a parameter -/

/-- A law depends measurably on a parameter if all its means do. -/
instance : MeasurableSpace (Law Y) := .comap Law.ex inferInstance

theorem measurable_law_iff {K : Ω → Law Y} : Measurable K ↔ ∀ φ, Measurable fun ω => (K ω).ex φ :=
  measurable_comap_iff.trans measurable_pi_iff

@[fun_prop] theorem measurable_law_map {K : Ω → Law Y} (hK : Measurable K) (f : Y → Y') :
    Measurable fun ω => (K ω).map f :=
  measurable_law_iff.2 fun _ => measurable_law_iff.1 hK _

@[fun_prop] theorem measurable_law_bind [Finite Y] {K : Ω → Law Y} {L : Ω → Y → Law Y'} (hK : Measurable K)
    (hL : ∀ y, Measurable fun ω => L ω y) : Measurable fun ω => (K ω).bind (L ω) := by
  have := Fintype.ofFinite Y
  refine measurable_law_iff.2 fun φ => ?_
  have mass (y) : Measurable fun ω => (K ω).mass y := measurable_law_iff.1 hK _
  have rest (y) := measurable_law_iff.1 (hL y) φ
  simp only [Law.ex_bind, Law.ex_eq_sum_mass (α := Y)]
  fun_prop

@[fun_prop] theorem measurable_law_prod [Finite Y] {K : Ω → Law Y} {L : Ω → Law Y'} (hK : Measurable K)
    (hL : Measurable L) : Measurable fun ω => (K ω).prod (L ω) :=
  measurable_law_bind hK fun _ => measurable_law_map hL _

@[fun_prop] theorem measurable_law_pi [Finite Y] {K : Ω → ι → Law Y} (hK : ∀ i, Measurable fun ω => K ω i) :
    Measurable fun ω => Law.pi (K ω) := by
  have := Fintype.ofFinite (ι → Y)
  have mass (i y) : Measurable fun ω => (K ω i).mass y := measurable_law_iff.1 (hK i) _
  refine measurable_law_iff.2 fun φ => ?_
  simp only [Law.ex_eq_sum_mass, Law.mass_pi]
  fun_prop

namespace Random

/-! ## Rearranging a mixture -/

section

variable [Finite Y] [Finite Y'] {K : X → Law Y}

theorem ex_mixture_of_measurable (μ : Random X) (hK : Measurable K) (φ : Y → ℝ) :
    (μ.mixture K).ex φ = μ.ex fun x => (K x).ex φ :=
  μ.ex_mixture φ (measurable_law_iff.1 hK)

private theorem integrable_ex (μ : Random X) (hK : Measurable K) (φ : Y → ℝ) :
    Integrable (fun x => (K x).ex φ) μ.toMeasure :=
  have ⟨_, bound⟩ := Finite.exists_le fun y => |φ y|
  .of_bounded (measurable_law_iff.1 hK φ) fun x => (K x).abs_ex_le_const bound

@[fun_prop] theorem measurable_mixture {μ : Ω → Random X} {K : Ω → X → Law Y} (hμ : Measurable μ)
    (hK : Measurable fun p : Ω × X => K p.1 p.2) : Measurable fun ω => (μ ω).mixture (K ω) := by
  have each (ω) : Measurable (K ω) := hK.comp measurable_prodMk_left
  refine measurable_law_iff.2 fun φ => ?_
  simp only [fun ω => (μ ω).ex_mixture_of_measurable (each ω)]
  exact measurable_ex hμ (measurable_law_iff.1 hK φ)

theorem pure_mixture (x : X) (hK : Measurable K := by fun_prop) : (Random.pure x).mixture K = K x :=
  Law.ext' fun φ => (ex_mixture_of_measurable _ hK φ).trans (ex_pure x (measurable_law_iff.1 hK φ))

theorem bind_mixture (μ : Random Ω) {f : Ω → Random X} (hf : Measurable f := by fun_prop)
    (hK : Measurable K := by fun_prop) : (μ.bind f).mixture K = μ.mixture fun ω => (f ω).mixture K := by
  refine Law.ext' fun φ => ?_
  rw [ex_mixture_of_measurable μ (by fun_prop)]
  simp only [ex_mixture_of_measurable _ hK, μ.ex_bind (integrable_ex _ hK φ) hf (measurable_law_iff.1 hK φ)]

theorem map_mixture (μ : Random Ω) {f : Ω → X} (hf : Measurable f := by fun_prop) (hK : Measurable K := by fun_prop) :
    (μ.map f).mixture K = μ.mixture fun ω => K (f ω) := by
  simp only [map, μ.bind_mixture (measurable_pure hf) hK, pure_mixture _ hK]

theorem mixture_map (μ : Random X) (f : Y → Y') (hK : Measurable K := by fun_prop) :
    (μ.mixture fun x => (K x).map f) = (μ.mixture K).map f :=
  Law.ext' fun φ => by
    simp only [ex_mixture_of_measurable _ (measurable_law_map hK f), Law.ex_map, ex_mixture_of_measurable _ hK]

/-- A finite draw that does not depend on the real one can be made first. -/
theorem mixture_comm (μ : Random X) (ν : Law Y') {K : X → Y' → Law Y}
    (hK : ∀ y, Measurable fun x => K x y := by fun_prop) :
    (μ.mixture fun x => ν.bind (K x)) = ν.bind fun y => μ.mixture fun x => K x y := by
  refine Law.ext' fun φ => ?_
  simp only [ex_mixture_of_measurable _ (measurable_law_bind measurable_const hK), Law.ex_bind,
    ex_mixture_of_measurable _ (hK _), law_ex_comm ν fun y _ => μ.integrable_ex (hK y) φ]

/-- Independent outcomes stay independent if each is rounded separately. -/
theorem pi_mixture (μ : ι → Random X) (hK : Measurable K := by fun_prop) :
    ((pi μ).mixture fun x => Law.pi fun i => K (x i)) = Law.pi fun i => (μ i).mixture K := by
  refine Law.ext_mass fun y => ?_
  have each (i) : ((μ i).mixture K).mass (y i) = (μ i).ex fun x => (K x).mass (y i) := ex_mixture_of_measurable _ hK _
  refine (ex_mixture_of_measurable _ (by fun_prop) _).trans (?_ : (pi μ).ex (fun x => Law.mass _ y) = _)
  simp only [Law.mass_pi, each]
  exact integral_fintype_prod_eq_prod fun i x => (K x).mass (y i)

end

end Random

/-! ## Couplings -/

/-- The two experiments can be coupled so that their outcomes are related by `R`, except with probability `δ`. We use
the dual form of this statement, in which no joint distribution has to be constructed: if `F x ≤ G y` for all related
outcomes, with `|F| ≤ 1` and `0 ≤ G`, then the mean of `F` exceeds that of `G` by at most `δ`. -/
def Coupled (δ : ℝ) (R : X → Y → Prop) (μ : Random X) (ν : Law Y) : Prop :=
  ∀ (F : X → ℝ) (G : Y → ℝ), Measurable F → (∀ x, |F x| ≤ 1) → (∀ y, 0 ≤ G y) → (∀ x y, R x y → F x ≤ G y) →
    μ.ex F ≤ ν.ex G + δ

namespace Coupled

variable {δ δ' : ℝ} {R S : X → Y → Prop} {R' : X' → Y' → Prop} {μ : Random X} {ν : Law Y}

theorem nonneg (h : Coupled δ R μ ν) : 0 ≤ δ := by
  simpa using h (fun _ => 0) (fun _ => 0) measurable_const (by simp) (by simp) (by simp)

theorem mono (h : Coupled δ R μ ν) (le : δ ≤ δ') (imp : ∀ x y, R x y → S x y) : Coupled δ' S μ ν :=
  fun F G hF bounded nonneg related => by linarith [h F G hF bounded nonneg fun x y r => related x y (imp x y r)]

/-- An experiment is coupled with its own rounding. -/
theorem mixture [Finite Y] (μ : Random X) {K : X → Law Y} (hK : Measurable K := by fun_prop) :
    Coupled 0 (fun x y => y ∈ (K x).support) μ (μ.mixture K) := fun F G hF bounded _ related => by
  rw [add_zero, μ.ex_mixture_of_measurable hK]
  exact integral_mono (.of_bounded hF bounded) (μ.integrable_ex hK G) fun x => (K x).const_le_ex_support (related x)

/-- The relation may also say anything that is likely in the real experiment. -/
theorem and (h : Coupled δ R μ ν) {good : X → Prop} (likely : μ.pr (¬good ·) ≤ δ')
    (measurable : Measurable good := by fun_prop) : Coupled (δ + δ') (fun x y => R x y ∧ good x) μ ν := by
  intro F G hF bounded nonneg related
  have usual : ∫ x in {x | good x}, F x ∂μ ≤ ν.ex G + δ := by
    rw [← integral_indicator measurable.setOf]
    exact h _ G (hF.indicator measurable.setOf) (fun x => (norm_indicator_le_norm_self F x).trans (bounded x)) nonneg
      fun x y r => Set.indicator_apply_le' (fun ok => related x y ⟨r, ok⟩) fun _ => nonneg y
  have rare : |μ.ex F - ∫ x in {x | good x}, F x ∂μ| ≤ μ.pr (¬good ·) * 1 :=
    norm_integral_sub_setIntegral_le (.of_forall bounded) measurable.setOf (.of_bounded hF bounded)
  linarith [le_of_abs_le rare]

/-- The real experiment computes a value, and the finite one draws an approximation of it. -/
theorem map_bind (h : Coupled δ R μ ν) {f : X → X'} {g : Y → Law Y'}
    (step : ∀ x y, R x y → ∀ y' ∈ (g y).support, R' (f x) y') (hf : Measurable f := by fun_prop) :
    Coupled δ R' (μ.map f) (ν.bind g) := fun F G hF bounded nonneg related => by
  rw [μ.ex_map hf hF]
  exact h _ _ (hF.fun_comp hf) (fun _ => bounded _) (fun y => (g y).ex_nonneg G nonneg) fun x y r =>
    (g y).const_le_ex_support fun y' mem => related _ _ (step x y r y' mem)

/-- Both experiments compute a value. -/
theorem map (h : Coupled δ R μ ν) {f : X → X'} {g : Y → Y'} (step : ∀ x y, R x y → R' (f x) (g y))
    (hf : Measurable f := by fun_prop) : Coupled δ R' (μ.map f) (ν.map g) :=
  h.map_bind (by simpa [Law.support_pure] using step) hf

/-- Two independent draws are coupled separately. -/
theorem prod {μ' : Random X'} {ν' : Law Y'} (h : Coupled δ R μ ν) (h' : Coupled δ' R' μ' ν') :
    Coupled (δ + δ') (fun x y => R x.1 y.1 ∧ R' x.2 y.2) (μ.prod μ') (ν.prod ν') := by
  intro F G hF bounded nonneg related
  have both := h (fun x => μ'.ex fun x' => F (x, x')) (fun y => (ν'.ex fun y' => G (y, y')) + δ') (by fun_prop)
    (fun _ => μ'.abs_ex_le_const fun _ => bounded _) (fun _ => add_nonneg (ν'.ex_nonneg _ fun _ => nonneg _) h'.nonneg)
    fun x y r => h' _ _ (by fun_prop) (fun _ => bounded _) (fun _ => nonneg _) fun _ _ r' => related _ _ ⟨r, r'⟩
  rw [Law.ex_add, Law.ex_const] at both
  rw [Random.ex_prod (.of_bounded hF bounded), Law.ex_prod]
  linarith

/-- Independent samples are coupled one after another. -/
theorem iid (h : Coupled δ R μ ν) (ι : Type) [Fintype ι] :
    Coupled (Fintype.card ι * δ) (fun x y => ∀ i, R (x i) (y i)) (μ.iid ι) (ν.iid ι) := by
  classical
  suffices part : ∀ T : Finset ι, Coupled (#T * δ) (fun x y => ∀ i ∈ T, R (x i) (y i)) (μ.iid ι) (ν.iid ι) by
    simpa using part univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro F G hF bounded _ related
    rw [card_empty, Nat.cast_zero, zero_mul, add_zero]
    exact Law.const_le_ex _ fun y => (integral_mono (.of_bounded hF bounded) (integrable_const _)
      fun x => related x y (by simp)).trans_eq (Random.ex_const _ _)
  | insert i T fresh ih =>
    -- Drawing the sample `i` afresh changes neither experiment, and the fresh samples can be coupled separately.
    have real : (((μ.iid ι).prod μ).map fun p => Function.update p.1 i p.2) = μ.iid ι :=
      Random.ext ((Random.toMeasure_map _).trans (Measure.pi_map_update (fun _ => μ.toMeasure) i))
    have finite : (((ν.iid ι).prod ν).map fun p => Function.update p.1 i p.2) = ν.iid ι :=
      Law.ext' fun φ => (Law.ex_pi_update (fun _ => ν) i φ).symm
    rw [← real, ← finite, card_insert_of_notMem fresh, Nat.cast_succ, add_one_mul]
    exact (ih.prod h).map (by grind)

/-- If whatever follows is close for related outcomes, then the whole experiments are close. -/
theorem close [Finite Y'] (h : Coupled δ R μ ν) {K : X → Law Y'} {L : Y → Law Y'} (nonneg : 0 ≤ δ')
    (step : ∀ x y, R x y → Close δ' (K x) (L y)) (hK : Measurable K := by fun_prop) :
    Close (δ + δ') (μ.mixture K) (ν.bind L) := by
  refine close_of_pr_le fun E => ?_
  calc (μ.mixture K).pr E = μ.ex fun x => (K x).pr E := μ.ex_mixture_of_measurable hK _
    _ ≤ (ν.ex fun y => (L y).pr E + δ') + δ :=
        h _ _ (measurable_law_iff.1 hK _) (fun x => (abs_of_nonneg ((K x).pr_nonneg E)).trans_le ((K x).pr_le_one E))
          (fun y => add_nonneg ((L y).pr_nonneg E) nonneg) fun x y r => (step x y r).pr_le E
    _ = (ν.bind L).pr E + (δ + δ') := by rw [Law.ex_add, Law.ex_const, Law.pr_bind]; ring

end Coupled

end PlantedClique
