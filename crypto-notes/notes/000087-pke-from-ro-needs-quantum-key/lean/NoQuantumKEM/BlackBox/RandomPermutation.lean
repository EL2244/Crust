import NoQuantumKEM.BlackBox.Degree
import Shared.Probability.Basic

/-!
# A random permutation of the strings of each length

There are infinitely many lengths, but each argument about an experiment concerns only finitely many of them. So we fix
the function on the other lengths and draw it afresh on those few. That leaves a finite probability space.
-/

noncomputable section
namespace NoQuantumKEM
open Function MeasureTheory Shared.Quantum
open ProbabilityTheory (uniformOn)

variable {a b d : ℕ} {f : LengthPreserving → ℝ}

/-! ## Redrawing the function on some lengths -/

/-- A length-preserving function on the strings that are shorter than `b`. -/
abbrev OnLengthsBelow (b : ℕ) : Type := ∀ ℓ : Fin b, BitString ℓ → BitString ℓ

/-- The function that is `g` on the lengths `a ≤ ℓ < b`, and `F` on the others. -/
def onLengths (a : ℕ) (F : LengthPreserving) (g : OnLengthsBelow b) : LengthPreserving :=
  fun ℓ => if h : a ≤ ℓ ∧ ℓ < b then g ⟨ℓ, h.2⟩ else F ℓ

/-- `F`, redrawn independently from `ν ℓ` on each length `a ≤ ℓ < b`. -/
def redrawLengths (ν : ∀ ℓ, Law (BitString ℓ → BitString ℓ)) (a b : ℕ) (F : LengthPreserving) : Law LengthPreserving :=
  (Law.pi fun ℓ : Fin b => ν ℓ).map (onLengths a F)

abbrev uniformFunction (ℓ : ℕ) : Law (BitString ℓ → BitString ℓ) := unif _

abbrev uniformPermutation (ℓ : ℕ) : Law (BitString ℓ → BitString ℓ) := law fun π : Equiv.Perm (BitString ℓ) => ⇑π

theorem ex_redrawLengths_succ (ν : ∀ ℓ, Law (BitString ℓ → BitString ℓ)) (κ : ℕ) (F : LengthPreserving)
    (f : LengthPreserving → ℝ) : (redrawLengths ν κ (κ + 1) F).ex f = (ν κ).ex fun g => f (update F κ g) := by
  refine .trans ?_ (Law.ex_pi_apply (fun ℓ : Fin (κ + 1) => ν ℓ) ⟨κ, κ.lt_succ_self⟩ fun g => f (update F κ g))
  refine Law.ex_congr (Law.pi fun ℓ : Fin (κ + 1) => ν ℓ) fun g => congrArg f (funext fun ℓ => ?_)
  obtain rfl | ne := eq_or_ne ℓ κ
  · rw [update_self]
    exact dite_eq_left ⟨le_rfl, Nat.lt_succ_self _⟩
  · rw [update_of_ne ne]
    exact dite_eq_right (by omega)

/-! ## The product measure -/

instance {ℓ : ℕ} : IsProbabilityMeasure (uniformOn {π : BitString ℓ → BitString ℓ | π.Bijective}) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨id, bijective_id⟩

instance isProbabilityMeasure_randomPermutation : IsProbabilityMeasure randomPermutation :=
  inferInstanceAs (IsProbabilityMeasure (.infinitePi _))

theorem ae_isPermutation : ∀ᵐ F ∂randomPermutation, IsPermutation F := ae_all_iff.2 fun ℓ =>
  (measurePreserving_eval_infinitePi _ ℓ).quasiMeasurePreserving.ae (ProbabilityTheory.ae_cond_mem .of_discrete)

theorem mass_uniformPermutation {ℓ : ℕ} (g : BitString ℓ → BitString ℓ) :
    (uniformPermutation ℓ).mass g = (uniformOn {π | π.Bijective} {g}).toReal := by
  let toFun : Equiv.Perm (BitString ℓ) ↪ (BitString ℓ → BitString ℓ) := ⟨_, DFunLike.coe_injective⟩
  have all : {π : BitString ℓ → BitString ℓ | π.Bijective} = Finset.univ.map toFun := Set.ext fun π =>
    ⟨fun h => Finset.mem_map_of_mem toFun (Finset.mem_univ (.ofBijective π h)),
      fun h => (Finset.mem_map.1 h).elim fun σ hσ => hσ.2 ▸ σ.bijective⟩
  rw [all, ← Finset.coe_singleton, ProbabilityTheory.uniformOn_apply_finset, ← Finset.filter_mem_eq_inter,
    Finset.filter_map]
  exact (pr_unif _ (toFun · = g)).trans (by simp)

/-- A mean that involves only the lengths below `b` is a finite average. -/
theorem integral_lengthsBelow (φ : OnLengthsBelow b → ℝ) :
    ∫ F, φ (F ·) ∂randomPermutation = (Law.pi fun ℓ : Fin b => uniformPermutation ℓ).ex φ := by
  rw [← integral_map (φ := fun (F : LengthPreserving) (ℓ : Fin b) => F ℓ) (Measurable.aemeasurable (by fun_prop))
    .of_discrete, randomPermutation, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    integral_fintype .of_finite, Law.ex_eq_sum_mass]
  simp only [Measure.real, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod, Law.mass_pi,
    mass_uniformPermutation, smul_eq_mul]

/-- Take some coordinates from one sample of a product measure and the rest from another. The result is a sample too. -/
theorem measurePreserving_piecewise {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (fresh : ι → Prop) [DecidablePred fresh] :
    MeasurePreserving (fun p i => if fresh i then p.2 i else p.1 i) ((Measure.infinitePi μ).prod (.infinitePi μ))
      (.infinitePi μ) := by
  let mix (p : (∀ i, Ω i) × ∀ i, Ω i) (i : ι) := if fresh i then p.2 i else p.1 i
  have measurable : Measurable mix := Measurable.of_eval fun i => by unfold mix; split_ifs <;> fun_prop
  refine ⟨measurable, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  have box : mix ⁻¹' Set.pi s t = Set.pi (s.filter (¬fresh ·)) t ×ˢ Set.pi (s.filter fresh) t := by
    ext p
    simp only [mix, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_filter]
    grind
  rw [Measure.map_apply measurable (.pi s.countable_toSet fun i _ => ht i), box, Measure.prod_prod,
    Measure.infinitePi_pi μ fun i _ => ht i, Measure.infinitePi_pi μ fun i _ => ht i,
    Finset.prod_filter_not_mul_prod_filter]

/-! ## Experiments of low degree -/

/-- Such an experiment sees only finitely many values of `F`. -/
theorem ProbOfDegree.measurable (h : ProbOfDegree d f) : Measurable f := by
  obtain ⟨-, -, degree⟩ := h
  induction degree with
  | @reads f S _ reads =>
    have factors : f.FactorsThrough fun F (x : S) => values F x := fun F F' same =>
      reads F F' fun x hx => congrFun same ⟨x, hx⟩
    obtain ⟨φ, rfl⟩ := (factorsThrough_iff f).1 factors
    exact Measurable.of_discrete.comp (by fun_prop)
  | add _ _ left right => exact left.add right

theorem ProbOfDegree.abs_le_one (h : ProbOfDegree d f) (F : LengthPreserving) : |f F| ≤ 1 :=
  (abs_of_nonneg (h.nonneg F)).trans_le (h.le_one F)

theorem ProbOfDegree.integrable (h : ProbOfDegree d f) : Integrable f randomPermutation :=
  .of_bound h.measurable.aestronglyMeasurable 1 (.of_forall h.abs_le_one)

/-- To bound a mean, we may condition on the function at all the lengths outside `a ≤ ℓ < b`. -/
theorem integral_le_of_redrawLengths (integrable : Integrable f randomPermutation) (a b : ℕ) {c : ℝ}
    (h : ∀ F, (redrawLengths uniformPermutation a b F).ex f ≤ c) : ∫ F, f F ∂randomPermutation ≤ c := by
  have redraw : MeasurePreserving (fun p => onLengths a p.1 fun ℓ : Fin b => p.2 ℓ)
      (randomPermutation.prod randomPermutation) randomPermutation :=
    measurePreserving_piecewise _ fun ℓ => a ≤ ℓ ∧ ℓ < b
  have both := redraw.integrable_comp_of_integrable integrable
  calc _ = ∫ F, ∫ G, f (onLengths a F fun ℓ : Fin b => G ℓ) ∂randomPermutation ∂randomPermutation :=
        (redraw.hasLaw.integral_comp integrable.1).symm.trans (integral_prod _ both)
    _ ≤ ∫ _, c ∂randomPermutation := integral_mono both.integral_prod_left (integrable_const c) fun F =>
        (integral_lengthsBelow fun g => f (onLengths a F g)).trans_le (h F)
    _ = c := by simp

end NoQuantumKEM
