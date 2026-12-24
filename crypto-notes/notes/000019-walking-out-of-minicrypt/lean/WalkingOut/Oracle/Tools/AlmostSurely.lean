import Mathlib
import Shared.Probability.Basic

/-!
# Infinitely many independent uniform choices

The oracle has a random forest for every length, so its distribution is an infinite product measure. Each event that we
bound depends on finitely many lengths, and its probability is that of a finite experiment.
-/

noncomputable section
namespace WalkingOut.Oracle
open Filter Function MeasureTheory ProbabilityTheory
variable {Ω : ℕ → Type} [∀ ℓ, Finite (Ω ℓ)] [∀ ℓ, Nonempty (Ω ℓ)] [∀ ℓ, MeasurableSpace (Ω ℓ)]
  [∀ ℓ, MeasurableSingletonClass (Ω ℓ)]

variable (Ω) in
/-- Independent uniform elements, one for each length. -/
def uniformProduct : Measure (∀ ℓ, Ω ℓ) := Measure.infinitePi fun _ => uniformOn Set.univ

instance : IsProbabilityMeasure (uniformProduct Ω) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- The elements at finitely many lengths are jointly uniform. -/
theorem uniformProduct_restrict (s : Finset ℕ) (E : (∀ ℓ : s, Ω ℓ) → Prop) :
    (uniformProduct Ω).real {x | E (s.restrict x)} = (unif (∀ ℓ : s, Ω ℓ)).pr E := by
  classical
  have (ℓ : ℕ) := Fintype.ofFinite (Ω ℓ)
  have marginal : (uniformProduct Ω).real {x | E (s.restrict x)} =
      (Measure.pi fun ℓ : s => uniformOn (Set.univ : Set (Ω ℓ))).real ({y | E y} : Finset _) := by
    rw [Finset.coe_filter_univ]
    exact congrArg ENNReal.toReal (Measure.infinitePi_cylinder _ (S := {y | E y}) .of_discrete)
  rw [marginal, ← sum_measureReal_singleton, Law.pr_eq_sum]
  exact Finset.sum_congr rfl fun y _ => by simp [Measure.real, mass_unif, uniformOn_univ]

/-- An event that depends on finitely many lengths can be bounded over one of them, with the others given. -/
theorem uniformProduct_le_of_update {E : (∀ ℓ, Ω ℓ) → Prop} {d ℓ : ℕ} {ε : ℝ} (lt : ℓ < d)
    (finite : ∀ x y, (∀ i < d, x i = y i) → E x → E y) (bound : ∀ x, ((unif (Ω ℓ)).pr fun a => E (update x ℓ a)) ≤ ε) :
    (uniformProduct Ω).real {x | E x} ≤ ε := by
  let extend := updateFinset (Classical.arbitrary (∀ ℓ, Ω ℓ)) (Finset.range d)
  calc (uniformProduct Ω).real {x | E x}
    _ ≤ (uniformProduct Ω).real {x | E (extend ((Finset.range d).restrict x))} :=
      measureReal_mono fun x => finite x _ fun i lt => by simp [extend, updateFinset, lt]
    _ = (unif _).pr fun y => E (extend y) := uniformProduct_restrict _ fun y => E (extend y)
    _ ≤ ε := by
      rw [unif_pi, Law.pr_pi_update _ ⟨ℓ, Finset.mem_range.2 lt⟩]
      refine Law.ex_le_const _ fun y => (Law.pr_mono _ fun a => finite _ _ fun i lt => ?_).trans (bound (extend y))
      obtain rfl | ne := eq_or_ne i ℓ <;> simp [extend, updateFinset, *]

/-- **The Borel–Cantelli lemma,** for properties that fail with probability at most `1 / n²`. -/
theorem ae_eventually_of_le_inv_sq {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → X → Prop}
    (rare : ∀ᶠ n : ℕ in atTop, μ.real {x | ¬A n x} ≤ 1 / (n : ℝ) ^ 2) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, A n x := by
  have summable : Summable fun n => μ.real {x | ¬A n x} :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).of_norm_bounded_eventually_nat
      (rare.mono fun n le => by rwa [Real.norm_of_nonneg measureReal_nonneg])
  simpa using ae_eventually_notMem (μ := μ) (s := fun n => {x | ¬A n x}) (by simpa using summable.tsum_ofReal_ne_top)

end WalkingOut.Oracle
