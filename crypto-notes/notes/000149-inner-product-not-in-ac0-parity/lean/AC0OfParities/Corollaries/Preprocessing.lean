import AC0OfParities.SmallAdvantage
import AC0OfParities.Granularity
import Shared.Complexity.Boolean.Smolensky
import Shared.Probability.Distance

/-!
# Inner product with preprocessing (Corollary 8.1)

Inner product is almost balanced, so distinguishing its two values is no easier than guessing it. If both vectors are preprocessed
linearly, the circuit reads parities and Theorem 1.2(c) applies. If `x` is preprocessed in `AC⁰[2]`, Razborov's polynomials stand
in for the preprocessing on almost all inputs, and case (ii) of Theorem 7.1 applies. For several outputs, one more AND gate
tests for each possible value.
-/

namespace AC0OfParities

open Complexity Filter

/-! ## Distinguishing and guessing -/

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω]

/-- The distinguishing advantage is at most twice the advantage plus the bias of `f`. -/
theorem distinguishingAdvantage_le (C f : Ω → ZMod 2) :
    distinguishingAdvantage C f ≤ 2 * advantage C f + |(unif Ω).ex fun z => bitSign (f z)| := by
  have zeros : (unif Ω).pr (f · = 0) = 1 - (unif Ω).pr (f · = 1) := by
    rw [← Law.pr_not]
    exact Law.pr_congr _ fun z => by generalize f z = b; revert b; decide
  have correlation : ((unif Ω).ex fun z => bitSign (C z) * bitSign (f z)) = ((unif Ω).ex fun z => bitSign (f z)) +
      2 * (((unif Ω).pr fun z => f z = 1 ∧ C z = 1) - (unif Ω).pr fun z => f z = 0 ∧ C z = 1) := by
    simp only [Law.pr, ← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_congr _ fun z => ?_
    obtain hC | hC := bit_cases (C z) <;> obtain hf | hf := bit_cases (f z) <;> norm_num [hC, hf]
  rw [← Law.pr_mul_pr_cond, ← Law.pr_mul_pr_cond, zeros] at correlation
  rw [distinguishingAdvantage, advantage_eq, correlation, Law.ex_bitSign]
  generalize (unif Ω).cond (f · = 1) = μ, (unif Ω).cond (f · = 0) = ν, (unif Ω).pr (f · = 1) = p
  have : |μ.pr (C · = 1) + ν.pr (C · = 1) - 1| ≤ 1 := abs_le.2
    ⟨by linarith [μ.pr_nonneg (C · = 1), ν.pr_nonneg (C · = 1)], by linarith [μ.pr_le_one (C · = 1), ν.pr_le_one (C · = 1)]⟩
  generalize μ.pr (C · = 1) = a, ν.pr (C · = 1) = b at this ⊢
  calc |a - b| = |1 - 2 * p + 2 * (p * a - (1 - p) * b) + (1 - 2 * p) * (a + b - 1)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans <|
      add_le_add (by linarith) (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) this)

/-- Changing the guess on a few points changes the advantage little. -/
theorem advantage_le_add_pr {C C' : Ω → ZMod 2} {bad : Ω → Prop} (same : ∀ z, ¬bad z → C' z = C z) (f : Ω → ZMod 2) :
    advantage C f ≤ advantage C' f + (unif Ω).pr bad := by
  have le : ((unif Ω).pr fun z => C z = f z) ≤ ((unif Ω).pr fun z => C' z = f z) + (unif Ω).pr bad :=
    Law.pr_le_add _ fun z eq => or_iff_not_imp_right.2 fun good => (same z good).trans eq
  have ge : ((unif Ω).pr fun z => C' z = f z) ≤ ((unif Ω).pr fun z => C z = f z) + (unif Ω).pr bad :=
    Law.pr_le_add _ fun z eq => or_iff_not_imp_right.2 fun good => (same z good).symm.trans eq
  obtain ⟨lower, upper⟩ := abs_le.1 (le_refl (advantage C' f))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

/-- The bias of inner product is one of its Fourier coefficients. -/
theorem bias_IP (m : ℕ) : ((unif _).ex fun z => bitSign (IP m z)) = 1 / 2 ^ m := by
  rw [← Cube.coeffAt_zero, coeffAt_sign_IP]
  simp [IP]

/-- So an exponentially small advantage for inner product gives an exponentially small distinguishing advantage. -/
theorem eventually_distinguishingAdvantage_le {β γ : ℝ} (hβγ : β < γ) (pos : 0 < γ) (hγ : γ < 1) : ∀ᶠ m : ℕ in atTop,
    ∀ C, advantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ γ) → distinguishingAdvantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ β) := by
  have absorb : ∀ᶠ m : ℕ in atTop, 4 * 2 ^ (-(m : ℝ) ^ γ) ≤ (2 : ℝ) ^ (-(m : ℝ) ^ β) ∧
      2 * (1 / 2) ^ m ≤ (2 : ℝ) ^ (-(m : ℝ) ^ β) := by growth
  filter_upwards [absorb] with m ⟨guess, bias⟩ C hC
  have := distinguishingAdvantage_le C (IP m)
  rw [bias_IP, abs_of_pos (by positivity), ← one_div_pow] at this
  linarith

/-! ## Linear preprocessing -/

theorem linear_preprocessing : LinearPreprocessing := by
  intro h k β hβ
  obtain ⟨γ, above, below⟩ := exists_between (max_lt hβ (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨hβγ, hγ⟩ := max_lt_iff.1 above
  filter_upwards [polynomial_size_advantage h k γ below, eventually_distinguishingAdvantage_le hβγ hγ (by linarith)]
    with m small distinguish n n' g g' hg hg' C hC
  refine distinguish C (small C (hC.mono_inputs ?_))
  rintro _ ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hasDegreeLE_apply v, rename_mem_parities (hg i) _, rename_mem_parities (hg' i) _]

/-! ## Preprocessing one vector in `AC⁰[2]` -/

/-- A circuit may be given other inputs. Where they agree with the old ones, its output is the same. -/
theorem HasCircuit.replace_inputs {Ω : Type} {A A' : Set (Ω → ZMod 2)} {C : Ω → ZMod 2} {s h : ℕ} (hC : HasCircuit A C s h)
    {bad : Ω → Prop} (close : ∀ a ∈ A, ∃ a' ∈ A', ∀ z, ¬bad z → a' z = a z) :
    ∃ C', HasCircuit A' C' s h ∧ ∀ z, ¬bad z → C' z = C z := by
  obtain ⟨G, hG, eq⟩ := hC
  choose new mem same using fun a : A => close a.1 a.2
  refine ⟨fun z => ofBool (G fun a => toBool (new a z)), ⟨_, hG.rename fun a => ⟨new a, mem a⟩, by simp⟩, fun z good => ?_⟩
  simp only [same _ z good, eq, ofBool_toBool]

/-- Razborov's approximation: on most inputs, all outputs of an `AC⁰[2]` circuit are polynomials of low degree. -/
theorem exists_polynomials_close {V W : Type} {g : (V → ZMod 2) → W → ZMod 2} {ℓ h : ℕ} (hℓ : 1 ≤ ℓ)
    (hg : MapInSizeDepth (.andOrMod 2) (fun x i => toBool (g (ofBool ∘ x) i)) (2 ^ ℓ) h) (ν : Law (V → ZMod 2)) :
    ∃ p : (V → ZMod 2) → W → ZMod 2, (∀ i, (p · i) ∈ polynomials V ((2 * ℓ) ^ h)) ∧ (ν.pr fun x => p x ≠ g x) ≤ 1 / 2 ^ ℓ := by
  obtain ⟨μ, degree, error⟩ := hg.razborov_smolensky (t := 2 * ℓ) (by omega)
  let onBits (G : (V → Bool) → W → Bool) (x : V → ZMod 2) (i : W) : ZMod 2 := ofBool (G (toBool ∘ x) i)
  obtain ⟨G, mem, best⟩ := μ.exists_mem_le_ex fun G => ν.pr fun x => onBits G x ≠ g x
  refine ⟨onBits G, fun i => ?_, best.trans ((μ.ex_comm ν _).trans_le (ν.ex_le_const fun x => ?_))⟩
  · exact (HasDegreeLEIn.comp_affine (g := (toBool ∘ ·)) (degree G mem i) fun v =>
      (hasDegreeLE_apply v).congr fun x => (ofBool_toBool (x v)).symm).mono (by simp)
  · refine le_trans ?_ ((error (toBool ∘ x)).trans_eq ?_)
    · refine μ.pr_mono (E := fun G => onBits G x ≠ g x) fun G ne eq => ne ?_
      simp only [onBits, eq]
      simp [Function.comp_def]
    · push_cast
      rw [pow_mul']
      field_simp

/-- The bound `3 / 2 ^ ℓ` in the proof of Corollary 8.1. -/
theorem advantage_preprocessed_le {m n n' ℓ h : ℕ} {g : (Fin m → ZMod 2) → Fin n → ZMod 2}
    {g' : (Fin m → ZMod 2) → Fin n' → ZMod 2} {C : (Fin m ⊕ Fin m → ZMod 2) → ZMod 2} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (large : 100 * (10 * (ℓ : ℝ) ^ 2) ^ (2 * h) * ℓ ≤ 2 * m / (((2 * ℓ) ^ h : ℕ) : ℝ) ^ 2)
    (hg : MapInSizeDepth (.andOrMod 2) (fun x i => toBool (g (ofBool ∘ x) i)) (2 ^ ℓ) h) (hg' : ∀ i, (g' · i) ∈ parities _)
    (hC : HasCircuit (preprocessedBits g g') C (2 ^ ℓ) h) : advantage C (IP m) ≤ 3 / 2 ^ ℓ := by
  have hD : 1 ≤ (2 * ℓ) ^ h := Nat.pow_pos (by omega)
  obtain ⟨p, degree, error⟩ := exists_polynomials_close hℓ hg (law fun z : Fin m ⊕ Fin m → ZMod 2 => z ∘ .inl)
  obtain ⟨C', hC', same⟩ := hC.replace_inputs (A' := splitPolynomials m ((2 * ℓ) ^ h) 1)
    (bad := fun z => p (z ∘ .inl) ≠ g (z ∘ .inl)) <| by
    rintro _ ((⟨i | i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨_, ⟨_, (hasDegreeLE_apply i).mono hD, _, HasDegreeLEIn.const 0, rfl⟩, by simp⟩
    · exact ⟨_, ⟨_, HasDegreeLEIn.const 0, _, hasDegreeLE_apply i, rfl⟩, by simp⟩
    · exact ⟨_, ⟨_, degree i, _, HasDegreeLEIn.const 0, rfl⟩, fun z good => by simp [not_not.1 good]⟩
    · exact ⟨_, ⟨_, HasDegreeLEIn.const 0, _, hg' i, rfl⟩, by simp⟩
  calc advantage C (IP m) ≤ _ := advantage_le_add_pr same _
    _ ≤ 2 / 2 ^ ℓ + 1 / 2 ^ ℓ := add_le_add ((hard_for_split_polynomials m _ hm hD).advantage_le hℓ large hC') error
    _ = 3 / 2 ^ ℓ := by ring

/-- **Corollary 8.1.** Take `ℓ = m ^ (1 / (6h + 2))`, rounded down. -/
theorem one_sided_preprocessing : OneSidedPreprocessing := by
  intro h
  obtain ⟨γ, hγ, eq⟩ : ∃ γ : ℝ, 0 < γ ∧ γ * (6 * h + 2) = 1 :=
    ⟨1 / (6 * h + 2), by positivity, one_div_mul_cancel (by positivity)⟩
  refine ⟨γ / 3, by linarith, fun k => ?_⟩
  have size : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ ⌊(m : ℝ) ^ γ⌋₊ ∧ m ^ k ≤ 2 ^ ⌊(m : ℝ) ^ γ⌋₊ := by growth
  have large : ∀ᶠ m : ℕ in atTop, 100 * (10 * (⌊(m : ℝ) ^ γ⌋₊ : ℝ) ^ 2) ^ (2 * h) * ⌊(m : ℝ) ^ γ⌋₊ ≤
      2 * m / (((2 * ⌊(m : ℝ) ^ γ⌋₊) ^ h : ℕ) : ℝ) ^ 2 := by growth
  have small : ∀ᶠ m : ℕ in atTop, 3 * (1 / 2) ^ ⌊(m : ℝ) ^ γ⌋₊ ≤ (2 : ℝ) ^ (-(m : ℝ) ^ (γ / 2)) := by growth
  have distinguish := eventually_distinguishingAdvantage_le (β := γ / 3) (by linarith) (half_pos hγ)
    (by linarith [mul_nonneg hγ.le h.cast_nonneg])
  filter_upwards [size, large, small, distinguish] with m ⟨hm, hℓ, size⟩ large small distinguish n n' g g' hg hg' C hC
  rw [one_div_pow, mul_one_div] at small
  exact distinguish C ((advantage_preprocessed_le hm hℓ large (hg.mono size le_rfl) hg' (hC.mono size le_rfl)).trans small)

/-! ## Several outputs -/

section
variable {Ω : Type} {A : Set (Ω → ZMod 2)} {l s h : ℕ} {C : Ω → Fin l → ZMod 2}

/-- One more gate tests whether the outputs have the value `v`. -/
theorem hasCircuit_outputs_eq (hC : ∀ i, HasCircuit A (C · i) s h) (v : Fin l → ZMod 2) :
    HasCircuit A (fun z => if C z = v then 1 else 0) (l * s + 1) (h + 1) := by
  choose G hG eq using hC
  refine ⟨_, ((inSizeDepth_forall (fun i => toBool (v i)) false).comp
    (MapInSizeDepth.pi (F := fun x i => G i x) hG)).mono (by simp) le_rfl, fun z => ?_⟩
  have inj : ∀ a b, toBool a = toBool b ↔ a = b := by decide
  simp only [eq, inj, ← funext_iff, Bool.false_xor]
  by_cases same : C z = v <;> simp [same, toBool]

/-- Summing over the possible outputs loses a factor `2 ^ l`. -/
theorem statDist_lawGiven_le [Finite Ω] [Nonempty Ω] {f : Ω → ZMod 2} {ε : ℝ} (hC : ∀ i, HasCircuit A (C · i) s h)
    (small : ∀ C', HasCircuit A C' (l * s + 1) (h + 1) → distinguishingAdvantage C' f ≤ ε) :
    statDist (lawGiven C f 1) (lawGiven C f 0) ≤ 2 ^ l * ε / 2 := by
  have each (v) : |(lawGiven C f 1).mass v - (lawGiven C f 0).mass v| ≤ ε := by
    simpa [distinguishingAdvantage, lawGiven, Law.mass] using small _ (hasCircuit_outputs_eq hC v)
  rw [statDist_eq_half_sum]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun v _ => each v).trans_eq ?_) zero_le_two
  simp

end

/-- A bound `2 ^ (-m ^ γ)` for one output can afford this loss for `m ^ β` outputs, if `β < γ`. -/
theorem eventually_outputs_le (k : ℕ) {β γ : ℝ} (hβγ : β < γ) (pos : 0 < γ) (hβ : β ≤ 1) : ∀ᶠ m : ℕ in atTop,
    ∀ l : ℕ, l ≤ (m : ℝ) ^ β →
      l * m ^ k + 1 ≤ m ^ (k + 2) ∧ (2 : ℝ) ^ l * 2 ^ (-(m : ℝ) ^ γ) / 2 ≤ 2 ^ (-(m : ℝ) ^ β) := by
  have gap : ∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) ^ β ≤ (m : ℝ) ^ γ := by growth
  have size : ∀ᶠ m : ℕ in atTop, m * m ^ k + 1 ≤ m ^ (k + 2) := by growth
  filter_upwards [gap, size, eventually_ge_atTop 1] with m gap size hm l few
  have linear : (l : ℝ) ≤ m :=
    few.trans ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hm) hβ).trans_eq (Real.rpow_one _))
  refine ⟨(Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.cast_le.1 linear))).trans size, (half_le_self (by positivity)).trans ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem linear_preprocessing_many_outputs : LinearPreprocessingManyOutputs := by
  intro h k β hβ
  obtain ⟨γ, above, below⟩ := exists_between (max_lt hβ (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨hβγ, hγ⟩ := max_lt_iff.1 above
  filter_upwards [linear_preprocessing (h + 1) (k + 2) γ below, eventually_outputs_le k hβγ hγ (by linarith)]
    with m one many n n' g g' hg hg' l few C hC
  exact (statDist_lawGiven_le hC fun C' hC' => one n n' g g' hg hg' C' (hC'.mono (many l few).1 le_rfl)).trans (many l few).2

theorem one_sided_preprocessing_many_outputs : OneSidedPreprocessingManyOutputs := by
  intro h
  obtain ⟨γ, pos, one⟩ := one_sided_preprocessing (h + 1)
  refine ⟨min (γ / 2) 1, lt_min (half_pos pos) one_pos, fun k => ?_⟩
  filter_upwards [one (k + 2), eventually_ge_atTop 1,
    eventually_outputs_le k ((min_le_left _ _).trans_lt (half_lt_self pos)) pos (min_le_right _ _)]
    with m one hm many n n' g g' hg hg' l few C hC
  have hg := hg.mono (Nat.pow_le_pow_right hm (Nat.le_add_right k 2)) h.le_succ
  exact (statDist_lawGiven_le hC fun C' hC' => one n n' g g' hg hg' C' (hC'.mono (many l few).1 le_rfl)).trans (many l few).2

end AC0OfParities
