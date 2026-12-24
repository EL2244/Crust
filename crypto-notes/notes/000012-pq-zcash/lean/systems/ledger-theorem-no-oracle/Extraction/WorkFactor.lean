import Extraction.Signers
import Extraction.Uncut
/-! The work-factor lemma on any probability space, and from levels to the work factors of cut finders. -/
open Finset BigOperators Classical MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
section
variable {Ω α : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [Fintype α] [MeasurableSpace α]
  [DiscreteMeasurableSpace α]
/-- The law of a finite-valued random variable. -/
noncomputable def lawOf (f : Ω → α) (hf : Measurable f) : Law α where
  w a := P.real (f ⁻¹' {a})
  nonneg _ := measureReal_nonneg
  total := by rw [sum_measureReal_preimage_singleton _ fun a _ => hf (measurableSet_singleton a)]; simp
theorem lawOf_P (f : Ω → α) (hf : Measurable f) (A : α → Prop) : (lawOf P f hf).P A = P.real {ω | A (f ω)} := by
  have := sum_measureReal_preimage_singleton (μ := P) (univ.filter A) fun a _ => hf (measurableSet_singleton a)
  rw [sum_filter] at this
  simp only [Law.P, Law.E, lawOf, ind, mul_ite, mul_one, mul_zero, this]
  congr 1; ext; simp
theorem lawOf_pi {ι : Type} [Fintype ι] [DecidableEq ι] (f : Ω → α) (hf : Measurable f) (A : (ι → α) → Prop) :
    (Law.pi fun _ => lawOf P f hf).P A = (Measure.pi fun _ : ι => P).real {v | A fun i => f (v i)} := by
  rw [← lawOf_P _ (fun (v : ι → Ω) i => f (v i)) (by fun_prop)]
  refine sum_congr rfl fun u _ => congrArg (· * _) ?_
  have : (fun (v : ι → Ω) i => f (v i)) ⁻¹' {u} = Set.univ.pi fun i => f ⁻¹' {u i} := by ext; simp [funext_iff]
  simp only [Law.pi, lawOf, this, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
end

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ok : Ω → Prop) (time : Ω → ℕ)
/-- Success of F[n], over m independent outcomes of F. -/
noncomputable def succ (m n : ℕ) : ℝ := (Measure.pi fun _ : Fin m => P).real {v | Within ok time n (List.ofFn v)}

theorem tails_general (hok : Measurable ok) (ht : Measurable time) (t1 : ∀ ω, 1 ≤ time ω) (θ : ℝ) (θ0 : 0 ≤ θ)
    (hθ : ∫⁻ ω, time ω ∂P ≤ .ofReal θ) (m : ℕ) : ∃ μ : Law (Fin (m + 1) × Prop), μ.P (·.2) = P.real {ω | ok ω} ∧
      μ.E (fun a => ((a.1.val + 1 : ℕ) : ℝ)) ≤ θ ∧
      ∀ k, ∀ n ≤ m, μ.Ex k (fun l => ind (Within (·.2) (·.1.val + 1) n l)) = succ P ok time k n := by
  let c : ℕ × Prop → Fin (m + 1) × Prop := fun z => (⟨min (z.1 - 1) m, by omega⟩, z.2)
  let f : Ω → Fin (m + 1) × Prop := fun ω => c (time ω, ok ω)
  have hf : Measurable f := (Measurable.of_discrete (f := c)).comp (ht.prodMk hok)
  refine ⟨lawOf P f hf, lawOf_P P f hf _, ?_, fun k n hn => ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff θ0]
    refine le_trans (le_trans (le_of_eq ?_) (lintegral_mono (f := fun ω => (((f ω).1.val + 1 : ℕ) : ENNReal)) fun ω => ?_)) hθ
    · rw [← lintegral_map (f := fun a : Fin (m + 1) × Prop => ((a.1.val + 1 : ℕ) : ENNReal)) Measurable.of_discrete hf,
        lintegral_fintype, Law.E, ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (Law.nonneg _ _) (Nat.cast_nonneg _)]
      refine sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_mul (Law.nonneg _ _), ENNReal.ofReal_natCast, mul_comm, Measure.map_apply hf (measurableSet_singleton a)]
      exact congrArg _ (ofReal_measureReal (measure_ne_top _ _))
    · have := t1 ω
      exact Nat.cast_le.mpr (show min (time ω - 1) m + 1 ≤ time ω by omega)
  · have key : ∀ l : List Ω, ∀ n ≤ m, Within (·.2) (·.1.val + 1) n (l.map f) ↔ Within ok time n l := fun l => by
      induction l with
      | nil => intro _ _; rfl
      | cons a l ih =>
        intro n hn
        have := t1 a
        by_cases h : time a ≤ n
        · have e : (f a).1.val + 1 = time a := show min (time a - 1) m + 1 = time a by omega
          simp only [List.map_cons, Within, e, ih _ ((Nat.sub_le _ _).trans hn)]; rfl
        · exact iff_of_false (fun w => h (by have : min (time a - 1) m + 1 ≤ n := w.1; omega)) fun w => h w.1
    refine (lawOf_pi P f hf fun v => Within (·.2) (·.1.val + 1) n (List.ofFn v)).trans (congrArg _ (Set.ext fun v => ?_))
    exact (iff_of_eq (congrArg _ (List.map_ofFn (f := v) (g := f)).symm)).trans (key _ n hn)

/-- The work-factor lemma for any outcome space. In its second part the two parts of the program are independent, so it fails with the
product of their failure probabilities. -/
theorem level_general (hok : Measurable ok) (ht : Measurable time) (t1 : ∀ ω, 1 ≤ time ω) (θ : ℝ) (θ0 : 0 ≤ θ)
    (hθ : ∫⁻ ω, time ω ∂P ≤ .ofReal θ) :
    (∀ (m : ℕ) (ψ : ℕ → ℝ), (∀ n < m, succ P ok time m n ≤ ψ n) → P.real {ω | ok ω} * ∑ n ∈ range m, max 0 (1 - ψ n) ≤ θ) ∧
    ∀ L : ℕ, (Law.uniform (Fin (L + 1))).E (fun n =>
        1 - (1 - succ P ok time (L + 1) (L - n)) * (1 - succ P ok time (L + 1) n)) ≤ 1 / 2 →
      P.real {ω | ok ω} * ((L + 1) / √2) ≤ θ := by
  refine ⟨fun m ψ h => ?_, fun L h => ?_⟩
  · obtain ⟨μ, h1, h2, h3⟩ := tails_general P ok time hok ht t1 θ θ0 hθ m
    exact h1 ▸ (curve_to_work μ _ _ (fun _ => Nat.le_add_left _ _) m ψ fun n hn => (h3 m n hn.le).trans_le (h n hn)).trans h2
  · obtain ⟨μ, h1, h2, h3⟩ := tails_general P ok time hok ht t1 θ θ0 hθ L
    refine h1 ▸ (level_one μ _ _ (fun _ => Nat.le_add_left _ _) L ((Law.E_congr _ fun n => ?_).trans_le h)).trans h2
    have e : ∀ p q : Prop, ind (p ∨ q) = 1 - (1 - ind p) * (1 - ind q) := by
      intro p q; by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
    simp only [e, Law.Ex_sub, Law.Ex_const, Law.Ex_mul, mul_comm (1 - ind _) (1 - μ.Ex _ _)]
    rw [h3 _ _ (Nat.sub_le _ _), h3 _ _ (Nat.lt_succ_iff.mp n.2)]

/-- If success · W ≤ time for every cut, or for all long cuts, W is a work factor in the two senses used here. -/
theorem work_of_cuts {W : ℝ} (W0 : 0 < W) {s t : ℕ → ℝ} :
    ((∀ n, s n * W ≤ t n) → WorkFactor W s t) ∧ ((∀ᶠ n in Filter.atTop, s n * W ≤ t n) → LimitWork W s t) :=
  ⟨fun h _ hθ n => (le_div_iff₀ W0).mpr ((h n).trans (hθ n)), fun h _ hθ _ hη => h.mono fun n h =>
    ((le_div_iff₀ W0).mpr (h.trans (hθ n))).trans (le_add_of_nonneg_right hη.le)⟩
end TapeTheorems
