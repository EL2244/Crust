import Foundations.Prob.Uniform

/-! Independent Bernoulli bits whose rate is a real number. -/

noncomputable section

namespace Pke

/-- A real number of the interval `[0, 1]`. -/
abbrev Rate : Type := Set.Icc (0 : ℝ) 1

/-- The probability that a Bernoulli bit of rate `η` takes the value `b`. -/
def bernoulliMass (η : ℝ) (b : F2) : ℝ := if b = 1 then η else 1 - η

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The law of a family of independent bits over `ι`, each equal to 1 with probability `η`. -/
noncomputable def bernoulli (ι : Type) [Fintype ι] [DecidableEq ι] (η : Rate) : Law (ι → F2) where
  ex := ∑ e : ι → F2, (∏ i, bernoulliMass η (e i)) • LinearMap.proj e
  ex_nonneg φ h := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun e _ => mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (h e)
    unfold bernoulliMass
    split_ifs <;> linarith [η.2.1, η.2.2]
  ex_one := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_one]
    rw [← Fintype.prod_sum fun _ b => bernoulliMass η b]
    simp [F2.sum_univ, bernoulliMass]

theorem ex_bernoulli (η : Rate) (φ : (ι → F2) → ℝ) :
    (bernoulli ι η).ex φ = ∑ e : ι → F2, (∏ i, bernoulliMass η (e i)) * φ e := by
  simp [bernoulli]

theorem pr_bernoulli (η : Rate) (x : ι → F2) : (bernoulli ι η).pr (· = x) = ∏ i, bernoulliMass η (x i) := by
  rw [Law.pr_eq, ex_bernoulli]
  simp

/-- Independent samples of a bit equal to 1 with probability `η` follow the Bernoulli law of rate `η`. -/
theorem law_eq_bernoulli {Ω : Type} [Fintype Ω] [Nonempty Ω] {X : Ω → F2} {η : Rate}
    (h : ((unif Ω).pr fun ω => X ω = 1) = η) : (law fun (c : ι → Ω) i => X (c i)) = bernoulli ι η := by
  have mass (b : F2) : bernoulliMass η b = (∑ ω, if X ω = b then 1 else 0) / Fintype.card Ω := by
    rw [← Fintype.expect_eq_sum_div_card, ← ex_unif, ← Law.pr_eq, bernoulliMass, ← h, ← Law.pr_not]
    rcases F2.eq_zero_or_one b with rfl | rfl
    · simp [F2.ne_one_iff]
    · simp
  refine Law.ext_pr fun x => ?_
  simp only [pr_bernoulli, mass, Finset.prod_div_distrib, Fintype.prod_sum, Finset.prod_boole]
  rw [pr_law, Law.pr_eq, ex_unif, Fintype.expect_eq_sum_div_card]
  simp [funext_iff]

/-- Adding two independent Bernoulli vectors gives a Bernoulli vector again. -/
theorem bernoulli_add {η δ η' : Rate} (h : η'.1 = η * (1 - δ) + (1 - η) * δ) :
    bernoulli ι η' = (bernoulli ι δ).bind fun e' => (bernoulli ι η).map fun e => e + e' := by
  refine Law.ext_pr fun x => ?_
  simp only [Law.pr_bind, Law.pr_map, ← eq_sub_iff_add_eq, pr_bernoulli, ex_bernoulli, ← Finset.prod_mul_distrib,
    Pi.sub_apply]
  rw [← Fintype.prod_sum fun i b => bernoulliMass δ b * bernoulliMass η (x i - b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_one (x i) with e | e <;> simp [e, bernoulliMass, F2.sum_univ, h] <;> ring

/-- Adding independent Bernoulli noise raises the rate `η` to any rate between `η` and `1 / 2`. -/
theorem exists_bernoulli_add {η η' : Rate} (le : η.1 ≤ η') (half : η'.1 ≤ 1 / 2) :
    ∃ δ, bernoulli ι η' = (bernoulli ι δ).bind fun e' => (bernoulli ι η).map fun e => e + e' := by
  rcases le.eq_or_lt with e | lt
  · exact ⟨⟨0, le_rfl, zero_le_one⟩, bernoulli_add (by simp [e])⟩
  have pos : 0 < 1 - 2 * η.1 := by linarith
  refine ⟨⟨(η' - η) / (1 - 2 * η), div_nonneg (sub_nonneg.2 le) pos.le, (div_le_one pos).2 ?_⟩, bernoulli_add ?_⟩
  · linarith [η.2.1]
  · linarith [div_mul_cancel₀ (η'.1 - η) pos.ne']

end Pke
