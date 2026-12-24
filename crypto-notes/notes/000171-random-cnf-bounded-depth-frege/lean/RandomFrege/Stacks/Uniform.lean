import RandomFrege.Stacks.Points
import Shared.Probability.Basic
/-!
# A uniform point

`Pr E` is the probability of `E` at a point all of whose bits are independent and uniform. The proof uses two facts about
it: the top bits are uniform (`Pr_topBits`), and popping leaves no trace (`Pr_pop`).
-/
noncomputable section
namespace RandomFrege
open Finset MeasureTheory ProbabilityTheory

/-- The law of a uniform point. -/
abbrev uniformPoint (V : Type) : Measure (Point V) := .infinitePi fun _ => .infinitePi fun _ => uniformOn .univ

variable {V α : Type} {E F G : Point V → Prop}

/-- The probability that a uniform point has the property `E` (its outer measure, if `E` is not measurable). -/
def Pr (E : Point V → Prop) : ℝ := (uniformPoint V).real {x | E x}

theorem Pr_nonneg (E : Point V → Prop) : 0 ≤ Pr E := measureReal_nonneg

theorem Pr_congr (h : ∀ x, E x ↔ F x) : Pr E = Pr F := by simp only [Pr, h]

theorem Pr_eq_zero (h : ∀ x, ¬ E x) : Pr E = 0 := by simp [Pr, h]

theorem exists_not_of_Pr_lt_one (h : Pr E < 1) : ∃ x, ¬ E x := not_forall.1 fun all => by simp [Pr, all] at h

theorem Pr_mono (h : ∀ x, E x → F x) : Pr E ≤ Pr F := measureReal_mono h

theorem Pr_le_add (h : ∀ x, E x → F x ∨ G x) : Pr E ≤ Pr F + Pr G :=
  (Pr_mono h).trans (measureReal_union_le {x | F x} {x | G x})

/-! ## Expected numbers -/

/-- The expected number of elements `u` of `U` with `W x u`. -/
def meanSize (U : Finset α) (W : Point V → α → Prop) : ℝ := ∑ u ∈ U, Pr fun x => W x u

variable {U : Finset α} {W : Point V → α → Prop} {w : ℕ}

/-- The union bound. -/
theorem Pr_le_meanSize (h : ∀ x, E x → ∃ u ∈ U, W x u) : Pr E ≤ meanSize U W :=
  le_trans (measureReal_mono (fun x hx => by simpa using h x hx) (measure_ne_top _ _))
    (measureReal_biUnion_finset_le U fun u => {x | W x u})

section
variable [∀ x u, Decidable (W x u)] (hW : ∀ u, Measurable (W · u))
include hW

theorem integral_card_filter : Integrable (fun x => (#{u ∈ U | W x u} : ℝ)) (uniformPoint V) ∧
    ∫ x, (#{u ∈ U | W x u} : ℝ) ∂uniformPoint V = meanSize U W := by
  have count (x) : (#{u ∈ U | W x u} : ℝ) = ∑ u ∈ U, {x | W x u}.indicator 1 x := by simp [Set.indicator_apply]
  have each (u) (_ : u ∈ U) : Integrable ({x | W x u}.indicator (1 : Point V → ℝ)) (uniformPoint V) :=
    (integrable_const 1).indicator (measurableSet_setOfPred.2 (hW u))
  simp only [count]
  exact ⟨integrable_finsetSum U each, (integral_finsetSum U each).trans
    (sum_congr rfl fun u _ => integral_indicator_one (measurableSet_setOfPred.2 (hW u)))⟩

/-- Markov's inequality. -/
theorem mul_Pr_le_meanSize (h : ∀ x, E x → w ≤ #{u ∈ U | W x u}) : w * Pr E ≤ meanSize U W := by
  obtain ⟨integrable, mean⟩ := integral_card_filter (U := U) hW
  rw [← mean]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => Nat.cast_nonneg _) integrable w)
  exact mul_le_mul_of_nonneg_left (Pr_mono fun x hx => Nat.cast_le.2 (h x hx)) w.cast_nonneg

theorem meanSize_le (h : ∀ x, #{u ∈ U | W x u} ≤ w) : meanSize U W ≤ w := by
  obtain ⟨integrable, mean⟩ := integral_card_filter (U := U) hW
  simpa [mean] using integral_mono integrable (integrable_const (w : ℝ)) fun x => Nat.cast_le.2 (h x)

end

theorem meanSize_mem_le {W : Point V → Finset α} (hW : Measurable W) (h : ∀ x, #(W x) ≤ w) :
    meanSize U (fun x u => u ∈ W x) ≤ w := by
  classical
  exact meanSize_le (measurable_finset_iff.1 hW) fun x => (card_le_card fun u hu => (mem_filter.1 hu).2).trans (h x)

/-! ## Reading bits and popping them -/

/-- The bits in distinct positions are uniform. -/
theorem Pr_bits [Fintype α] [DecidableEq α] (f : α → V × ℕ) (distinct : f.Injective) (E : (α → Bool) → Prop) :
    Pr (fun x => E fun a => x (f a).1 (f a).2) = (unif _).pr E := by
  classical
  have uniform : (uniformPoint V).map (fun x a => x (f a).1 (f a).2) = uniformOn .univ := by
    rw [← Set.pi_univ .univ, uniformOn_pi, ← Measure.infinitePi_eq_pi,
      ← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => uniformOn (.univ : Set Bool)) distinct,
      ← Measure.infinitePi_map_curry_symm fun (_ : V) (_ : ℕ) => uniformOn (.univ : Set Bool),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  calc _ = (uniformOn .univ).real {y | E y} := by rw [← uniform, map_measureReal_apply (by fun_prop) .of_discrete]; rfl
    _ = _ := by rw [← coe_filter_univ, ← coe_univ, Measure.real, uniformOn_apply_finset]; simp [pr_unif]

variable [Fintype V] [DecidableEq V]

/-- **The top bits are uniform.** -/
theorem Pr_topBits (h : ℕ) (E : (V × Fin h → Bool) → Prop) : Pr (fun x => E (topBits h x)) = (unif _).pr E :=
  Pr_bits (Prod.map id Fin.val) (Function.injective_id.prodMap Fin.val_injective) E

omit [Fintype V] in
/-- The popped point is uniform, -/
theorem map_pop (A : Finset V) : (uniformPoint V).map (pop A) = uniformPoint V := by
  refine (Measure.infinitePi_map_pi _ (f := fun v (s : Stack) j => s (if v ∈ A then j + 1 else j)) (by fun_prop)).trans ?_
  exact congrArg _ (funext fun v => Measure.map_infinitePi_infinitePi_of_inj fun i j => by grind)

omit [Fintype V] in
/-- and independent of the bits that were popped, because it consists of the other bits. -/
theorem indepFun_pop (A : Finset V) : IndepFun (fun x (v : A) => x v 0) (pop A) (uniformPoint V) := by
  have bits : iIndepFun (fun (p : V × ℕ) x => x p.1 p.2) (uniformPoint V) :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ (b : Bool) => b) _ fun _ _ => measurable_id
  have split := indep_iSup_of_disjoint (fun _ => Measurable.comap_le (by fun_prop)) bits.iIndep
    (disjoint_compl_right (a := {p : V × ℕ | p.1 ∈ A ∧ p.2 = 0}))
  refine indep_of_indep_of_le split ?_ ?_ <;>
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  · exact fun v => le_iSup₂_of_le (v.1, 0) ⟨v.2, rfl⟩ le_rfl
  · exact fun v j => le_iSup₂_of_le (v, if v ∈ A then j + 1 else j) (by simp +contextual) le_rfl

/-- **Popping leaves no trace.** -/
theorem Pr_pop (A : Finset V) (a : V → Bool) (E : Point V → Prop) :
    Pr (fun x => (∀ v ∈ A, x v 0 = a v) ∧ E (pop A x)) = Pr E / 2 ^ #A := by
  -- The popped bits and the popped point determine the point, so `E` need not even be measurable.
  have split : MeasurableEmbedding fun x : Point V => (fun v : A => x v 0, pop A x) :=
    Measurable.measurableEmbedding (by fun_prop) fun x y same => by
      obtain ⟨top, rest⟩ := Prod.mk.inj same
      have pushed := congrArg (push A (y · 0)) rest
      rwa [push_pop subset_rfl fun v hv => congrFun top ⟨v, hv⟩, push_pop subset_rfl fun _ _ => rfl, Finset.sdiff_self,
        pop_empty, pop_empty] at pushed
  calc _ = ((uniformPoint V).map fun x => (fun v : A => x v 0, pop A x)).real ({fun v : A => a v} ×ˢ {x | E x}) := by
        rw [Measure.real, split.map_apply]
        exact Pr_congr fun x => by simp [funext_iff]
    _ = Pr (fun x => (fun v : A => x v.1 0) = fun v : A => a v) * Pr E := by
        rw [(indepFun_pop A).map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), map_pop,
          measureReal_prod_prod, map_measureReal_apply (by fun_prop) .of_discrete]
        rfl
    _ = _ := by
        rw [Pr_bits (fun v : A => (v.1, 0)) (fun _ _ => by simp) (· = fun v : A => a v), pr_unif_eq]
        simp [div_eq_inv_mul]

end RandomFrege
