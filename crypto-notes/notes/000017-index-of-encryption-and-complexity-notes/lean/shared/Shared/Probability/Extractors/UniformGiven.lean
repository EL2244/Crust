import Shared.Probability.Extractors.Definitions
import Shared.Probability.Basic
import Shared.Probability.Distance

/-!
# Rules for variables that are almost uniform given others

Everything follows from one description: `A` is `ε`-close to uniform given `Z` if no test, chosen with knowledge of
`Z`, is passed by `A` with probability more than `ε` above its density.
-/

noncomputable section

variable {Ω Ω' β β' γ ζ ζ' : Type*} [Finite β] [Nonempty β] [Finite β'] [Nonempty β']

open Classical in
/-- The test function of a set: its indicator minus its density. -/
def testFunction (T : β → Prop) (b : β) : ℝ := (if T b then 1 else 0) - (unif β).pr T

theorem abs_testFunction_le (T : β → Prop) (b : β) : |testFunction T b| ≤ 1 := by
  have := (unif β).pr_nonneg T
  have := (unif β).pr_le_one T
  rw [testFunction, abs_le]
  split_ifs <;> constructor <;> linarith

theorem testFunction_le_one (T : β → Prop) (b : β) : testFunction T b ≤ 1 :=
  (le_abs_self _).trans (abs_testFunction_le T b)

theorem testFunction_not (T : β → Prop) (b : β) : testFunction (fun b => ¬T b) b = -testFunction T b := by
  by_cases h : T b <;> simp [testFunction, Law.pr_not, h]

namespace Law

variable {μ : Law Ω} {A A' : Ω → β} {Z : Ω → ζ} {Z' : Ω → ζ'} {ε δ : ℝ}

theorem ex_testFunction (μ : Law Ω) (T : Ω → β → Prop) (A : Ω → β) :
    (μ.ex fun ω => testFunction (T ω) (A ω)) = (μ.pr fun ω => T ω (A ω)) - μ.ex fun ω => (unif β).pr (T ω) :=
  μ.ex_sub _ _

theorem uniformGiven_iff :
    μ.UniformGiven A Z ε ↔ ∀ T : ζ → β → Prop, (μ.ex fun ω => testFunction (T (Z ω)) (A ω)) ≤ ε := by
  simp only [ex_testFunction, sub_le_iff_le_add']
  refine ⟨fun h T => ?_, fun h => close_of_pr_le fun E => ?_⟩
  · simpa only [pr_map, pr_prod', ex_map] using Close.pr_le h fun w => T w.2 w.1
  · simpa only [pr_map, pr_prod', ex_map] using h fun z b => E (b, z)

theorem uniformGiven_one (μ : Law Ω) (A : Ω → β) (Z : Ω → ζ) : μ.UniformGiven A Z 1 := close_one _ _

namespace UniformGiven

theorem mono (h : μ.UniformGiven A Z ε) (le : ε ≤ δ) : μ.UniformGiven A Z δ := Close.mono h le

theorem nonneg (h : μ.UniformGiven A Z ε) : 0 ≤ ε := Close.nonneg h

/-- In the mean of a function with values in `[0, 1]`, the variable can be replaced by a uniform one. -/
theorem abs_ex_sub_le (h : μ.UniformGiven A Z ε) (φ : ζ → β → ℝ) (h0 : ∀ z b, 0 ≤ φ z b) (h1 : ∀ z b, φ z b ≤ 1) :
    |(μ.ex fun ω => φ (Z ω) (A ω)) - μ.ex fun ω => (unif β).ex (φ (Z ω))| ≤ ε := by
  simpa only [ex_prod', ex_map] using
    Close.abs_ex_sub_le h (φ := fun w => φ w.2 w.1) (fun _ => h0 _ _) fun _ => h1 _ _

theorem abs_test_le (h : μ.UniformGiven A Z ε) (T : ζ → β → Prop) :
    |μ.ex fun ω => testFunction (T (Z ω)) (A ω)| ≤ ε := by
  simpa only [ex_testFunction, pr_map, pr_prod', ex_map] using h fun w => T w.2 w.1

/-- Data processing: what is given may be replaced by a function of it. -/
theorem comp (h : μ.UniformGiven A Z ε) (f : ζ → ζ') : μ.UniformGiven A (fun ω => f (Z ω)) ε :=
  uniformGiven_iff.2 fun T => uniformGiven_iff.1 h fun z => T (f z)

/-- Data processing, for a variable `Z'` that is determined by `Z`. -/
theorem of_determined (h : μ.UniformGiven A Z ε)
    (hZ : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Z ω = Z ω' → Z' ω = Z' ω') : μ.UniformGiven A Z' ε := by
  refine uniformGiven_iff.2 fun T => le_trans (μ.ex_congr_support fun ω hω => ?_).le
    (uniformGiven_iff.1 h fun z b => ∃ ω ∈ μ.support, Z ω = z ∧ T (Z' ω) b)
  refine congrArg (testFunction · (A ω)) (funext fun b => propext ?_)
  exact ⟨fun hb => ⟨ω, hω, rfl, hb⟩, fun ⟨ω', hω', e, hb⟩ => hZ ω' hω' ω hω e ▸ hb⟩

theorem congr (h : μ.UniformGiven A Z ε) (hA : ∀ ω ∈ μ.support, A' ω = A ω) : μ.UniformGiven A' Z ε :=
  uniformGiven_iff.2 fun T =>
    le_trans (μ.ex_congr_support fun ω hω => by rw [hA ω hω]).le (uniformGiven_iff.1 h T)

/-- A map that preserves the uniform law, such as a shift or taking a prefix, may be applied to the variable. The map
may depend on what is given. -/
theorem map (h : μ.UniformGiven A Z ε) (f : ζ → β → β') (hf : ∀ z, law (f z) = unif β') :
    μ.UniformGiven (fun ω => f (Z ω) (A ω)) Z ε := by
  refine uniformGiven_iff.2 fun T => le_trans (le_of_eq ?_) (uniformGiven_iff.1 h fun z b => T z (f z b))
  simp only [ex_testFunction, fun z => pr_unif_comp (hf z) (T z)]

end UniformGiven

theorem uniformGiven_map {ν : Law Ω'} (f : Ω' → Ω) :
    (ν.map f).UniformGiven A Z ε ↔ ν.UniformGiven (fun ω => A (f ω)) (fun ω => Z (f ω)) ε := by
  simp only [UniformGiven, map_map]

/-- Averaging over the values of a variable `G` that is also given. -/
theorem uniformGiven_of_cond (G : Ω → γ) (e : γ → ℝ)
    (h : ∀ g, 0 < μ.pr (G · = g) → (μ.cond (G · = g)).UniformGiven A Z (e g)) :
    μ.UniformGiven A (fun ω => (G ω, Z ω)) (μ.ex fun ω => e (G ω)) := by
  refine uniformGiven_iff.2 fun T => ?_
  rw [← μ.ex_ex_cond G fun g ω => testFunction (T (g, Z ω)) (A ω), ex_map]
  exact μ.ex_mono_support fun ω hω => uniformGiven_iff.1 (h _ (pr_fiber_pos G hω)) fun z => T (G ω, z)

section prod

variable {ν : Law Ω'} {A : Ω → Ω' → β} {Z : Ω → Ω' → ζ}

/-- Averaging over an independent variable that is also given. -/
theorem uniformGiven_prod (e : Ω' → ℝ) (h : ∀ y, μ.UniformGiven (A · y) (Z · y) (e y)) :
    (μ.prod ν).UniformGiven (fun w => A w.1 w.2) (fun w => (w.2, Z w.1 w.2)) (ν.ex e) := by
  refine uniformGiven_iff.2 fun T => ?_
  rw [ex_prod']
  exact ν.ex_mono fun y => uniformGiven_iff.1 (h y) fun z => T (y, z)

/-- It is enough to have a bound for most values of the independent variable. -/
theorem uniformGiven_prod_of_bad (bad : Ω' → Prop) (nonneg : 0 ≤ ε)
    (h : ∀ y, ¬bad y → μ.UniformGiven (A · y) (Z · y) ε) :
    (μ.prod ν).UniformGiven (fun w => A w.1 w.2) (fun w => (w.2, Z w.1 w.2)) (ε + ν.pr bad) := by
  refine uniformGiven_iff.2 fun T => ?_
  rw [ex_prod']
  exact ν.ex_le_add_pr nonneg (fun y => μ.ex_le_const fun _ => testFunction_le_one _ _)
    fun y hy => uniformGiven_iff.1 (h y hy) fun z => T (y, z)

/-- Conversely, by Markov's inequality, a bound on average gives a bound for most values. -/
theorem UniformGiven.pr_not_le (h : (μ.prod ν).UniformGiven (fun w => A w.1 w.2) (fun w => (w.2, Z w.1 w.2)) ε)
    (hδ : 0 < δ) : (ν.pr fun y => ¬μ.UniformGiven (A · y) (Z · y) δ) ≤ ε / δ := by
  classical
  have test (y : Ω') : ∃ T : ζ → β → Prop, (if ¬μ.UniformGiven (A · y) (Z · y) δ then 1 else 0) * δ ≤
      μ.ex fun x => testFunction (T (Z x y)) (A x y) := by
    by_cases hy : μ.UniformGiven (A · y) (Z · y) δ
    · exact ⟨fun _ _ => False, by simp [hy, testFunction]⟩
    · obtain ⟨T, hT⟩ := not_forall.1 (mt uniformGiven_iff.2 hy)
      exact ⟨T, by rw [ite_eq_left hy, one_mul]; exact (not_le.1 hT).le⟩
  choose T hT using test
  rw [le_div_iff₀ hδ, pr_eq, ← ex_mul_const]
  exact (ν.ex_mono hT).trans (by simpa only [ex_prod'] using uniformGiven_iff.1 h fun w => T w.1 w.2)

end prod

end Law
