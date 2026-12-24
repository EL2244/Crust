import NumberPartitioning.Background.Digits
import Shared.Probability.Measure.Pi

/-! # Uniform real numbers

The success probability of a circuit is an honest integral, and the leading digits of uniform reals are uniform. -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography MeasureTheory Set
variable {N t s : ℕ}

instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure (uniformList N) := by unfold uniformList; infer_instance

/-- The probability that `A`, on the list `a`, returns signs of an allowed kind with discrepancy at most `δ`. -/
abbrev success (A : (Fin N → Str t) → Law (Fin N → Coeff 1)) (allowed : (Fin N → Coeff 1) → Prop) (δ : ℝ)
    (a : Fin N → ℝ) : ℝ :=
  (A fun i => leadingDigits t (a i)).pr fun x => allowed x ∧ |combination x a| ≤ δ

theorem measurable_success {allowed : (Fin N → Coeff 1) → Prop} (A : (Fin N → Str t) → Law (Fin N → Coeff 1)) (δ : ℝ) :
    Measurable (success A allowed δ) := by
  classical
  have read : Measurable fun (a : Fin N → ℝ) i => leadingDigits t (a i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (Measurable.of_discrete (f := fun n : ℕ => ((n % 2 : ℕ) : F2))).comp (.nat_floor (by fun_prop))
  refine read.select (f := fun d a => (A d).pr fun x => allowed x ∧ |combination x a| ≤ δ) fun d => ?_
  simp only [Law.pr_eq, Law.ex_eq_sum_mass]
  refine Finset.measurable_fun_sum _ fun x _ => measurable_const.mul (.ite_prop ?_ measurable_const measurable_const)
  unfold combination
  exact measurable_const.and (.le' (by fun_prop) measurable_const)

theorem integrable_success {allowed : (Fin N → Coeff 1) → Prop} (A : (Fin N → Str t) → Law (Fin N → Coeff 1)) (δ : ℝ) :
    Integrable (success A allowed δ) (uniformList N) :=
  .of_bounded (measurable_success A δ) fun _ => (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _)

theorem CanPartition.mono {t' s' : ℕ} {δ δ' p p' : ℝ} (h : CanPartition N t s δ p) (ht : t ≤ t') (hs : s ≤ s') (hδ : δ ≤ δ')
    (hp : p' ≤ p) : CanPartition N t' s' δ' p' := by
  obtain ⟨A, size, succeeds⟩ := h
  refine ⟨_, hasQCirc_more_digits (size.mono hs) ht, hp.trans (succeeds.trans ?_)⟩
  exact integral_mono (integrable_success A δ) (integrable_success (fun d => A fun i j => d i (j.castLE ht)) δ') fun a =>
    Law.pr_mono _ fun x hx => ⟨hx.1, hx.2.trans hδ⟩

/-- The numbers `⌊G a⌋` are uniform. So a lower bound for `f` in terms of them gives a lower bound for its integral. -/
theorem ex_le_integral {G : ℕ} [NeZero G] {φ : (Fin N → ZMod G) → ℝ} {f : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (uniformList N)) (nonneg : ∀ a, 0 ≤ f a)
    (le : ∀ (A : Fin N → ZMod G) (a : Fin N → ℝ), (∀ i, a i ∈ Icc 0 1) → (∀ i, ⌊G * a i⌋₊ = (A i).val) → φ A ≤ f a) :
    (unif (Fin N → ZMod G)).ex φ ≤ ∫ a, f a ∂uniformList N := by
  have G_pos : (0 : ℝ) < G := Nat.cast_pos.2 (NeZero.pos G)
  let side (A : ZMod G) : Set ℝ := Ico (A.val / G) ((A.val + 1) / G)
  let cell (A : Fin N → ZMod G) : Set (Fin N → ℝ) := univ.pi fun i => side (A i)
  have inside (A : ZMod G) : side A ⊆ Icc 0 1 := fun a ha =>
    ⟨le_trans (by positivity) ha.1, ha.2.le.trans ((div_le_one G_pos).2 (by exact_mod_cast A.val_lt))⟩
  have floor {A : ZMod G} {a : ℝ} (ha : a ∈ side A) : ⌊G * a⌋₊ = A.val :=
    (Nat.floor_eq_iff (mul_nonneg G_pos.le (inside A ha).1)).2 ⟨(div_le_iff₀' G_pos).1 ha.1, (lt_div_iff₀' G_pos).1 ha.2⟩
  have measurable (A : Fin N → ZMod G) : MeasurableSet (cell A) := .univ_pi fun _ => measurableSet_Ico
  have length (A : ZMod G) : volume.restrict (Icc 0 1) (side A) = ENNReal.ofReal (1 / G) := by
    rw [Measure.restrict_eq_self _ (inside A), Real.volume_Ico, ← sub_div, add_sub_cancel_left]
  have size (A : Fin N → ZMod G) : (uniformList N).real (cell A) = (unif _).mass A := by
    simp [measureReal_def, uniformList, cell, Measure.pi_pi, length, mass_unif]
  have step (A : Fin N → ZMod G) (_ : A ∈ Finset.univ) : Integrable ((cell A).indicator fun _ => φ A) (uniformList N) :=
    (integrable_const _).indicator (measurable A)
  calc (unif (Fin N → ZMod G)).ex φ = ∫ a, ∑ A, (cell A).indicator (fun _ => φ A) a ∂uniformList N := by
        rw [integral_finsetSum _ step, Law.ex_eq_sum_mass]
        exact Finset.sum_congr rfl fun A _ => by rw [integral_indicator_const _ (measurable A), size, smul_eq_mul]
    _ ≤ _ := integral_mono (integrable_finsetSum _ step) hf fun a => ?_
  by_cases covered : ∃ A, a ∈ cell A
  · obtain ⟨A, mem⟩ := covered
    have unique (A') (mem' : a ∈ cell A') : A' = A :=
      funext fun i => ZMod.val_injective G ((floor (mem' i trivial)).symm.trans (floor (mem i trivial)))
    rw [Finset.sum_eq_single_of_mem A (Finset.mem_univ A) fun A' _ ne => indicator_of_notMem (mt (unique A') ne) _,
      indicator_of_mem mem]
    exact le A a (fun i => inside _ (mem i trivial)) fun i => floor (mem i trivial)
  · exact (Finset.sum_eq_zero fun A _ => indicator_of_notMem (not_exists.1 covered A) _).trans_le (nonneg a)

end NumberPartitioning
