import ConcreteGap.Cut.Rule.Lattice

/-!
# The sums are lower bounds

The Markov field is grown from independent Gaussians. We integrate over these one vertex at a time, and compare the result
with the sums over the lattice, first for a branch and then for the three branches at the center.
-/

noncomputable section
namespace ConcreteGap.Messages
open MeasureTheory Real MarkovField
open ENNReal (ofReal)
open scoped ENNReal

/-! ## Integrating over a few coordinates at a time -/

section Coordinates
variable {Ω X α β : Type} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

@[fun_prop] theorem measurable_sumElim {x : Ω → α → X} {y : Ω → β → X} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => Sum.elim (x a) (y a) :=
  Measurable.of_eval fun | .inl _ => hx.eval | .inr _ => hy.eval

@[fun_prop] theorem measurable_vecCons {n : ℕ} {x : Ω → X} {y : Ω → Fin n → X} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => Matrix.vecCons (x a) (y a) :=
  Measurable.of_eval (Fin.cases hx fun _ => hy.eval)

theorem lintegral_sumElim [Fintype α] [Fintype β] {F : (α ⊕ β → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂stdGaussian _ = ∫⁻ x, ∫⁻ y, F (Sum.elim x y) ∂stdGaussian β ∂stdGaussian α := by
  have join : Measurable fun p : (α → ℝ) × (β → ℝ) => Sum.elim p.1 p.2 := measurable_sumElim measurable_fst measurable_snd
  rw [← stdGaussian_map_sumElim, lintegral_map hF join]
  exact lintegral_prod _ (hF.comp join).aemeasurable

theorem lintegral_vecCons {n : ℕ} {F : (Fin (n + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂Measure.pi (fun _ => ν) = ∫⁻ a, ∫⁻ ξ, F (Matrix.vecCons a ξ) ∂Measure.pi (fun _ => ν) ∂ν := by
  have join := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  rw [← join.lintegral_comp hF, lintegral_prod _ (hF.fun_comp join.measurable).aemeasurable]
  exact lintegral_congr fun a => lintegral_congr fun ξ => congrArg F (Fin.insertNth_zero' a ξ)

theorem lintegral_three {F : (Fin 3 → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂Measure.pi (fun _ => ν) = ∫⁻ a, ∫⁻ b, ∫⁻ c, F ![a, b, c] ∂ν ∂ν ∂ν := by
  have cons {n : ℕ} (a : X) : Measurable fun ξ : Fin n → X => Matrix.vecCons a ξ :=
    measurable_vecCons measurable_const measurable_id'
  refine (lintegral_vecCons hF).trans (lintegral_congr fun a => ?_)
  refine (lintegral_vecCons (hF.fun_comp (cons a))).trans (lintegral_congr fun b => ?_)
  refine (lintegral_vecCons ((hF.fun_comp (cons a)).fun_comp (cons b))).trans (lintegral_congr fun c => ?_)
  have empty (ξ : Fin 0 → X) : F (Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c ξ))) = F ![a, b, c] := by
    rw [Subsingleton.elim ξ ![]]
  exact (lintegral_congr empty).trans (by simp)

end Coordinates

/-! ## One branch -/

theorem measurable_node {Ω : Type} [MeasurableSpace Ω] {y : Ω → ℝ} {l r : Ω → Branch} (hy : Measurable y)
    (hl : Measurable l) (hr : Measurable r) : Measurable fun a => Branch.node (y a) (l a) (r a) :=
  Measurable.of_eval fun | [] => hy | false :: _ => hl.eval | true :: _ => hr.eval

theorem measurable_grow (F : MarkovField) (n : ℕ) {Ω : Type} [MeasurableSpace Ω] {z z₀ : Ω → ℝ} {ξ : Ω → Noise n → ℝ}
    (hz : Measurable z) (hz₀ : Measurable z₀) (hξ : Measurable ξ) : Measurable fun a => F.grow n (z a) (z₀ a) (ξ a) := by
  induction n generalizing z z₀ with
  | zero => exact Measurable.of_eval fun _ => hz.add (measurable_const.mul hξ.eval)
  | succ n ih =>
    have child {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
        Measurable fun a => F.child (z a) (z₀ a) (u a) (v a) := by unfold MarkovField.child; fun_prop
    exact measurable_node (hz.add (measurable_const.mul hξ.eval))
      (ih (child hξ.eval hξ.eval) hz (Measurable.of_eval fun _ => hξ.eval))
      (ih (child hξ.eval hξ.eval.neg) hz (Measurable.of_eval fun _ => hξ.eval))

namespace Lattice
variable (L : Lattice)

/-- The message of a branch that is grown from the Gaussians `ξ`. -/
def message (Us : List Round) (n : ℕ) (z z₀ : ℝ) (ξ : Noise n → ℝ) : ℤ := run L.h L.N Us (L.grow n z z₀ ξ)

/-- The sum of `g` over the messages of the three neighbors of a vertex with the value `z`. -/
def star (Us : List Round) (z : ℝ) (g : ℤ → ℤ → ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  L.points.sum fun z₀ => L.points.sum fun z₁ => L.points.sum fun z₂ =>
    ofReal (bell L.vEdge (z₀ - L.ρ 1 * z)) * L.density z z₀ z₁ z₂ *
      (L.law Us z₀ z).sum fun n₀ => (L.law Us z₁ z).sum fun n₁ => (L.law Us z₂ z).sum fun n₂ => g n₀ n₁ n₂

/-- The sum of `Φ` over the type of the center and the three messages that it receives. -/
def center (Us : List Round) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  L.points.sum fun z => ofReal (bell 1 z) * ∑' τ, typeChance L.h L.σ τ z * L.star Us z (Φ τ)

variable {L} {Us : List Round} {n : ℕ}

@[fun_prop] theorem measurable_message {Ω : Type} [MeasurableSpace Ω] {z z₀ : Ω → ℝ} {ξ : Ω → Noise n → ℝ}
    (hz : Measurable z) (hz₀ : Measurable z₀) (hξ : Measurable ξ) :
    Measurable fun a => L.message Us n (z a) (z₀ a) (ξ a) :=
  (measurable_run _ _ _).comp (measurable_grow _ n hz hz₀ hξ)

theorem measurable_sample (R : ℕ) : Measurable (L.sample R) := by
  refine Measurable.of_eval fun | none => by unfold sample; fun_prop | some (i, w) => ?_
  have values : Measurable fun ξ : Fin 5 ⊕ Fin 3 × Noise R → ℝ =>
      L.neighbors (ξ (.inl 0)) (ξ (.inl 2)) (ξ (.inl 3)) (ξ (.inl 4)) := by
    unfold neighbors child
    exact measurable_vecCons (by fun_prop) (measurable_vecCons (by fun_prop) (measurable_vecCons (by fun_prop)
      measurable_const))
  exact (measurable_grow _ R (values.eval (a := i)) (by fun_prop) (by fun_prop)).eval

namespace Fine
variable (fine : L.Fine)
include fine

/-- The values at the two children have the joint density `density`. -/
theorem lintegral_children (z z₀ : ℝ) {Ψ : ℝ → ℝ → ℝ≥0∞} (hΨ : Measurable fun p : ℝ × ℝ => Ψ p.1 p.2) :
    ∫⁻ a, ∫⁻ b, Ψ (L.child z z₀ a b) (L.child z z₀ a (-b)) ∂stdNormal ∂stdNormal =
      ∫⁻ z₁, ∫⁻ z₂, L.density z z₀ z₁ z₂ * Ψ z₁ z₂ := by
  have comp {Ω : Type} [MeasurableSpace Ω] {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
      Measurable fun x => Ψ (u x) (v x) := hΨ.comp (hu.prodMk hv)
  have twice : √(4 * L.vMean) = 2 * L.σMean := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]; rfl
  simp only [child, density]
  generalize L.b₁ * z - L.b₂ * z₀ = m
  calc _ = ∫⁻ a, ∫⁻ z₁, ofReal (bell L.vDiff (z₁ - (m + L.σMean * a))) * Ψ z₁ (2 * m - z₁ + 2 * L.σMean * a) ∂volume
          ∂stdNormal := by
        refine lintegral_congr fun a => ?_
        rw [← lintegral_affine fine.vDiff_pos _ (comp (by fun_prop) (by fun_prop))]
        exact lintegral_congr fun b => congrArg _ (by rw [show √L.vDiff = L.σDiff from rfl]; ring)
    _ = _ := by
        refine (lintegral_lintegral_swap (Measurable.aemeasurable ?_)).trans (lintegral_congr fun z₁ => ?_)
        · exact .fun_mul (by fun_prop) (comp (by fun_prop) (by fun_prop))
        have substitute := lintegral_affine (mul_pos four_pos fine.vMean_pos) (2 * m - z₁)
          (f := fun z₂ => ofReal (bell L.vDiff ((z₁ - z₂) / 2)) * Ψ z₁ z₂)
          (.fun_mul (by fun_prop) (comp (by fun_prop) (by fun_prop)))
        rw [twice] at substitute
        refine (lintegral_congr fun a => ?_).trans (substitute.trans (lintegral_congr fun z₂ => ?_))
        · rw [show (z₁ - (2 * m - z₁ + 2 * L.σMean * a)) / 2 = z₁ - (m + L.σMean * a) by ring]
        · rw [mul_assoc, show z₂ - (2 * m - z₁) = z₁ + z₂ - 2 * m by ring]

/-- A lower bound for the law of one message gives one for the messages of two siblings. -/
theorem children_le_lintegral
    (below : ∀ z z₀ f, (L.law Us z z₀).sum f ≤ ∫⁻ ξ, f (L.message Us n z z₀ ξ) ∂stdGaussian _) (z z₀ : ℝ)
    (g : ℤ → ℤ → ℝ≥0∞) :
    ((L.children (L.law Us) z z₀).sum fun p => g p.1 p.2) ≤ ∫⁻ a, ∫⁻ b, ∫⁻ ξ₁, ∫⁻ ξ₂,
      g (L.message Us n (L.child z z₀ a b) z ξ₁) (L.message Us n (L.child z z₀ a (-b)) z ξ₂)
        ∂stdGaussian _ ∂stdGaussian _ ∂stdNormal ∂stdNormal := by
  rw [fine.lintegral_children z z₀ (Ψ := fun z₁ z₂ => ∫⁻ ξ₁, ∫⁻ ξ₂,
    g (L.message Us n z₁ z ξ₁) (L.message Us n z₂ z ξ₂) ∂stdGaussian _ ∂stdGaussian _)]
  · exact (fine.children_le Us z z₀ _).trans <| lintegral_mono fun z₁ => lintegral_mono fun z₂ =>
      mul_le_mul' le_rfl ((below z₁ z _).trans (lintegral_mono fun ξ₁ => below z₂ z _))
  · iterate 2 apply Measurable.lintegral_prod_right
    exact measurable_of_two_integers g (by fun_prop) (by fun_prop)

/-- **The sums bound the law of a message from below.** -/
theorem law_le (deep : Us.length ≤ n + 1) (z z₀ : ℝ) (f : ℤ → ℝ≥0∞) :
    (L.law Us z z₀).sum f ≤ ∫⁻ ξ, f (L.message Us n z z₀ ξ) ∂stdGaussian _ := by
  induction Us generalizing n z z₀ f with
  | nil => simp [law, message, run]
  | cons U Us ih =>
    have step {k : ℕ} (deep : Us.length ≤ k + 1) : (L.law (U :: Us) z z₀).sum f ≤
        ∑' τ, typeChance L.h L.σ τ z * ∫⁻ a, ∫⁻ b, ∫⁻ ξ₁, ∫⁻ ξ₂, f (U.message L.N τ
          (L.message Us k (L.child z z₀ a b) z ξ₁ + L.message Us k (L.child z z₀ a (-b)) z ξ₂))
          ∂stdGaussian _ ∂stdGaussian _ ∂stdNormal ∂stdNormal := by
      rw [sum_law_cons]
      refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl ?_
      split
      · exact fine.children_le_lintegral (ih deep) z z₀ fun n₁ n₂ => f (U.message L.N τ (n₁ + n₂))
      · next pinned => simp only [Round.message, ite_eq_right pinned, lintegral_const, measure_univ, mul_one, le_refl]
    simp only [← lintegral_typeOf fine.h_pos fine.σ_pos] at step
    cases n with
    | zero =>
      obtain rfl : Us = [] := by simpa using deep
      refine (step (k := 0) (Nat.zero_le _)).trans (le_of_eq ?_)
      simp only [message, run, lintegral_const, measure_univ, mul_one]
      rw [← stdGaussian_map_eval (ι := Noise 0) ()]
      exact lintegral_map ((Measurable.of_discrete (f := fun τ => f (U.message L.N τ (0 + 0)))).fun_comp (by fun_prop))
        (measurable_pi_apply _)
    | succ n =>
      refine (step (k := n) (by simpa using deep)).trans (le_of_eq (Eq.symm ?_))
      have all : Measurable fun ξ : Fin 3 ⊕ Noise n ⊕ Noise n → ℝ => f (L.message (U :: Us) (n + 1) z z₀ ξ) :=
        Measurable.of_discrete.fun_comp (measurable_message (n := n + 1) measurable_const measurable_const measurable_id)
      refine (lintegral_sumElim all).trans <|
        (lintegral_three (Measurable.lintegral_prod_right (all.fun_comp (measurable_sumElim measurable_fst measurable_snd)))).trans ?_
      exact lintegral_congr fun w => lintegral_congr fun a => lintegral_congr fun b =>
        lintegral_sumElim (all.fun_comp (measurable_sumElim measurable_const measurable_id'))

/-- The same for the three messages that a vertex receives. -/
theorem star_le (deep : Us.length ≤ n + 1) (z : ℝ) (g : ℤ → ℤ → ℤ → ℝ≥0∞) :
    L.star Us z g ≤ ∫⁻ z₀, ofReal (bell L.vEdge (z₀ - L.ρ 1 * z)) * ∫⁻ a, ∫⁻ b, ∫⁻ ξ₁, ∫⁻ ξ₂, ∫⁻ ξ₀,
      g (L.message Us n z₀ z ξ₀) (L.message Us n (L.child z z₀ a b) z ξ₁) (L.message Us n (L.child z z₀ a (-b)) z ξ₂)
        ∂stdGaussian _ ∂stdGaussian _ ∂stdGaussian _ ∂stdNormal ∂stdNormal := by
  have edge : Mixture (1 / L.vEdge) fun z₀ => ofReal (bell L.vEdge (z₀ - L.ρ 1 * z)) :=
    (Mixture.ofBell fine.vEdge_pos 1 fun _ => by ring).mono (by rw [one_pow])
  refine (fine.sum_le_lintegral (.sum _ fun z₁ => .sum _ fun z₂ =>
    fine.smooth_mul_law (edge.mul (fine.density_in_parent z z₁ z₂)) Us z _)).trans (lintegral_mono fun z₀ => ?_)
  simp only [mul_assoc, Weighting.sum_const_mul, (L.law Us z₀ z).sum_comm]
  refine mul_le_mul' le_rfl <| (fine.children_le_lintegral (fine.law_le deep) z z₀
    fun n₁ n₂ => (L.law Us z₀ z).sum fun n₀ => g n₀ n₁ n₂).trans ?_
  exact lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun ξ₁ => lintegral_mono fun ξ₂ =>
    fine.law_le deep z₀ z _

theorem smooth_center (Us : List Round) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) :
    Smooth L.h L.σ L.precision fun z => ofReal (bell 1 z) * ∑' τ, typeChance L.h L.σ τ z * L.star Us z (Φ τ) := by
  have edge := fine.vEdge_pos
  have total : L.precision = 1 ^ 2 / 1 + ((-L.ρ 1) ^ 2 / L.vEdge + L.b₁ ^ 2 / L.vMean +
      (L.b₂ ^ 2 / L.vMean + (L.b₂ ^ 2 / L.vMean + (L.b₂ ^ 2 / L.vMean + 0)))) := by
    rw [precision, show (-L.ρ 1) ^ 2 = 1 - L.vEdge by rw [vEdge]; ring, sub_div, div_self edge.ne']
    ring
  rw [total]
  refine (Smooth.types fun τ => ?_).mul (.ofBell one_pos 1 fun _ => by ring)
  exact .sum _ fun z₀ => .sum _ fun z₁ => .sum _ fun z₂ =>
    ((Mixture.ofBell edge (-L.ρ 1) fun _ => by ring).mul (fine.density_in_vertex z₀ z₁ z₂)).mul <|
      fine.law_in_parent Us z₀ fun n₀ => fine.law_in_parent Us z₁ fun n₁ => fine.law_in_parent Us z₂ fun n₂ =>
        .const le_rfl (Φ τ n₀ n₁ n₂)

/-- **The sums bound from below the mean of anything that the center can compute.** -/
theorem center_le (deep : Us.length ≤ n + 1) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) :
    L.center Us Φ ≤ ∫⁻ ξ, Φ (typeOf L.h (L.sample n ξ none)) (run L.h L.N Us (farBranch (L.sample n ξ) 0))
      (run L.h L.N Us (farBranch (L.sample n ξ) 1)) (run L.h L.N Us (farBranch (L.sample n ξ) 2)) ∂stdGaussian _ := by
  set F := fun ξ => Φ (typeOf L.h (L.sample n ξ none)) (run L.h L.N Us (farBranch (L.sample n ξ) 0))
    (run L.h L.N Us (farBranch (L.sample n ξ) 1)) (run L.h L.N Us (farBranch (L.sample n ξ) 2))
  have branch (i : Fin 3) : Measurable fun ξ => run L.h L.N Us (farBranch (L.sample n ξ) i) :=
    (measurable_run _ _ _).fun_comp (Measurable.of_eval fun _ => (measurable_sample n).eval)
  have hF : Measurable F := (((measurable_typeOf L.h).fun_comp ((measurable_sample (L := L) n).eval (a := none))).select
    fun τ => measurable_of_integers (Φ τ) (branch 0) (branch 1) (branch 2) :)
  -- Given the five Gaussians at the center, the three branches are independent.
  let G (x : Fin 5 → ℝ) := ∫⁻ y, F (Sum.elim x y) ∂stdGaussian _
  have hG : Measurable G := Measurable.lintegral_prod_right (hF.fun_comp (measurable_sumElim measurable_fst measurable_snd))
  have branches (x : Fin 5 → ℝ) : G x = ∫⁻ ξ₁, ∫⁻ ξ₂, ∫⁻ ξ₀, F (Sum.elim x fun p => ![ξ₁, ξ₂, ξ₀] (p.1 + 2) p.2)
      ∂stdGaussian _ ∂stdGaussian _ ∂stdGaussian _ := by
    have hx : Measurable fun y => F (Sum.elim x y) := hF.fun_comp (measurable_sumElim measurable_const measurable_id')
    simp only [G, stdGaussian]
    rw [← Measure.pi_map_uncurry, lintegral_map hx (by fun_prop),
      ← Measure.pi_map_comp (ν := Measure.pi fun _ : Noise n => stdNormal) (e := fun i : Fin 3 => i + 2) (by decide),
      lintegral_map (hx.fun_comp (by fun_prop)) (by fun_prop), lintegral_three (hx.fun_comp (by fun_prop))]
  have cons {k : ℕ} (a : ℝ) : Measurable fun ξ : Fin k → ℝ => Matrix.vecCons a ξ :=
    measurable_vecCons measurable_const measurable_id'
  have value := lintegral_affine one_pos 0 (Measurable.lintegral_prod_right (ν := stdGaussian (Fin 4))
    (f := fun z x => G (Matrix.vecCons z x)) (hG.fun_comp (measurable_vecCons measurable_fst measurable_snd)))
  simp only [sqrt_one, one_mul, zero_add, sub_zero] at value
  refine (fine.sum_le_lintegral (fine.smooth_center Us Φ)).trans <|
    le_of_le_of_eq (lintegral_mono fun z => mul_le_mul' le_rfl ?_)
      ((lintegral_sumElim hF).trans ((lintegral_vecCons hG).trans value)).symm
  rw [← lintegral_typeOf fine.h_pos fine.σ_pos]
  refine le_of_le_of_eq (lintegral_mono fun w => ?_) (lintegral_vecCons (hG.fun_comp (cons z))).symm
  refine (fine.star_le deep z _).trans (le_of_eq ?_)
  rw [← lintegral_affine fine.vEdge_pos]
  · refine Eq.symm ((lintegral_three ((hG.fun_comp (cons z)).fun_comp (cons w))).trans ?_)
    exact lintegral_congr fun e => lintegral_congr fun a => lintegral_congr fun b => branches _
  · iterate 5 apply Measurable.lintegral_prod_right
    unfold child
    exact measurable_of_integers _ (by fun_prop) (by fun_prop) (by fun_prop)

end Fine
end Lattice
end ConcreteGap.Messages
