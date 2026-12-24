import OrDegree.Growth.Prediction

/-!
# Lemma 4.3: where escape is likely, prediction is easy

Whenever `R` allows an escape from `x`, it offers a route of at most `k` flips. The vector at the end of the route, divided
by `ρ` for each flip, is an estimate of `vₓ`. Two independent routes overlap little, so the average of the estimates
over `R` is a short vector of `V_B` that correlates well with `vₓ`.
-/

noncomputable section

namespace OrDegree

open Finset RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t η : ℝ} {k : ℕ} {B : Set (ι → Bool)}

/-- A minimal route to a support of degree `k` flips at most `k` coordinates. In coordinates centered at `x`, it is a minimal
monomial of the polynomial. -/
theorem exists_short_route (hB : IsSupport k B) {x : ι → Bool} {R : Finset ι} (hx : x ∈ cylinder B R) :
    ∃ S ⊆ R, #S ≤ k ∧ flipOn x S ∈ B := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨y, hy, agree⟩ := hx
  obtain ⟨P, degree, centered⟩ := Multilinear.exists_eval_eq <|
    hQ.comp_affine (g := fun (z : ι → Bool) i => xor (x i) (z i)) fun i =>
      hasCubeDegreeLE_comp_apply (fun b => if xor (x i) b then 1 else 0) i
  have value (T : Finset ι) : Q (flipOn x T) = ∑ S with S ⊆ T, P.coeff S := by
    rw [← P.eval_indicator, centered]
    rfl
  obtain ⟨T, inside, rfl⟩ := exists_flipOn_eq agree
  rw [Function.mem_support, value] at hy
  obtain ⟨W, hW, monomial⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨S, sub, minimal⟩ := exists_minimal_le_of_wellFoundedLT (P.coeff · ≠ 0) W monomial
  refine ⟨S, sub.trans ((mem_filter.1 hW).2.trans inside), degree S (P.mem_monomials.2 minimal.prop), ?_⟩
  rw [Function.mem_support, value, sum_eq_single_of_mem S (by simp)]
  · exact minimal.prop
  · exact fun S' hS' ne => not_not.1 (minimal.not_prop_of_lt (lt_of_le_of_ne (mem_filter.1 hS').2 ne))

/-- The estimate of `vₓ` along the route `S`. -/
def estimate (t : ℝ) (x : ι → Bool) (S : Finset ι) : EuclideanSpace ℝ (Finset ι) :=
  (correlation t ^ #S)⁻¹ • pointVec t (flipOn x S)

theorem correlation_pos (h0 : 0 < t) (h1 : t < 1) : 0 < correlation t := div_pos (sub_pos.2 h1) (by positivity)

theorem one_le_inv_correlation_sq (h0 : 0 < t) (h1 : t < 1) : 1 ≤ (correlation t ^ 2)⁻¹ := by
  have pos := correlation_pos h0 h1
  exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ pos.le ((div_le_one (by positivity)).2 (by linarith)))

/-- Each coordinate that two routes share multiplies the inner product of their estimates by `1 / ρ²`. -/
theorem inner_estimate (h0 : 0 < t) (h1 : t < 1) (x : ι → Bool) (S S' : Finset ι) :
    ⟪estimate t x S, estimate t x S'⟫ = (correlation t ^ 2)⁻¹ ^ #(S ∩ S') := by
  have ne := (correlation_pos h0 h1).ne'
  have distance : #S + #S' = hammingDist (flipOn x S) (flipOn x S') + 2 * #(S ∩ S') := by
    have differ : ({i | flipOn x S i ≠ flipOn x S' i} : Finset ι) = (S ∪ S') \ (S ∩ S') := by
      ext i
      by_cases h : i ∈ S <;> simp [flipOn, h]
    rw [hammingDist, differ, two_mul, ← add_assoc, card_sdiff_add_card_eq_card inter_subset_union,
      card_union_add_card_inter]
  rw [estimate, estimate, real_inner_smul_left, real_inner_smul_right, inner_pointVec h0, ← mul_assoc, ← mul_inv,
    ← pow_add, distance, pow_add, pow_mul, inv_pow]
  field_simp

/-- The second moment method: if random vectors `z` of `V` have mean inner product `σ` with `v`, and two independent ones
have mean inner product at most `σ β` with each other, then `σ ≤ β ‖Π v‖²`. -/
theorem le_mul_norm_starProjection_sq {α Ω : Type} [Fintype α] {V : Submodule ℝ (EuclideanSpace ℝ α)} (ν : Law Ω)
    {z : Ω → EuclideanSpace ℝ α} {v : EuclideanSpace ℝ α} {σ β : ℝ} (hβ : 0 ≤ β) (mem : ∀ ω, z ω ∈ V)
    (first : (ν.ex fun ω => ⟪z ω, v⟫) = σ) (second : (ν.ex fun ω => ν.ex fun ω' => ⟪z ω, z ω'⟫) ≤ σ * β) :
    σ ≤ β * ‖V.starProjection v‖ ^ 2 := by
  let u := ∑ ω ∈ ν.support, ν.mass ω • z ω
  have mean (w) : ⟪u, w⟫ = ν.ex fun ω => ⟪z ω, w⟫ := by
    simp only [u, ν.ex_eq_sum_support, sum_inner, real_inner_smul_left]
  have short : ‖u‖ ^ 2 ≤ σ * β := by
    rw [← real_inner_self_eq_norm_sq, mean]
    exact (ν.ex_congr fun ω => by simp only [← real_inner_comm (z ω), mean]).trans_le second
  have cauchy := sq_inner_le_of_mem (V.sum_mem fun ω _ => V.smul_mem _ (mem ω) : u ∈ V) v
  rw [mean v, first] at cauchy
  nlinarith [mul_le_mul_of_nonneg_left short (sq_nonneg ‖V.starProjection v‖),
    mul_nonneg hβ (sq_nonneg ‖V.starProjection v‖)]

/-- **Lemma 4.3.** The chance of reaching `B` from `x` is at most `βᵏ g(x)`, where `β = 1 + η (1 / ρ² - 1)`. -/
theorem pr_mem_cylinder_le (hB : IsSupport k B) (h0 : 0 < t) (h1 : t < 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 η) (x : ι → Bool) :
    ((independentSubset p).pr fun R => x ∈ cylinder B R) ≤
      (1 + η * ((correlation t ^ 2)⁻¹ - 1)) ^ k * explained t B x := by
  classical
  have hc := one_le_inv_correlation_sq h0 h1
  have hβ : 1 ≤ 1 + η * ((correlation t ^ 2)⁻¹ - 1) := le_add_of_nonneg_right (mul_nonneg hη.1 (sub_nonneg.2 hc))
  choose! route inside short arrives using fun R => exists_short_route hB (x := x) (R := R)
  refine le_mul_norm_starProjection_sq (independentSubset p)
    (z := fun R => if x ∈ cylinder B R then estimate t x (route R) else 0)
    (pow_nonneg (by linarith) k) (fun R => ?mem) ?first ?second
  case mem =>
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, arrives R h, rfl⟩)
    · exact Submodule.zero_mem _
  case first =>
    have start : pointVec t x = estimate t x ∅ := by simp [estimate]
    refine Law.ex_congr _ fun R => ?_
    by_cases h : x ∈ cylinder B R <;> simp [h, start, inner_estimate h0 h1]
  case second =>
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun R => ?_
    by_cases h : x ∈ cylinder B R
    · simp only [ite_eq_left h, one_mul]
      calc _ ≤ (independentSubset p).ex fun R' => (correlation t ^ 2)⁻¹ ^ #(route R ∩ R') := by
            refine Law.ex_mono _ fun R' => ?_
            split_ifs with h'
            · rw [inner_estimate h0 h1]
              exact pow_le_pow_right₀ hc (card_le_card (inter_subset_inter_left (inside R' h')))
            · exact (inner_zero_right _).trans_le (pow_nonneg (by linarith) _)
        _ ≤ (1 + η * ((correlation t ^ 2)⁻¹ - 1)) ^ #(route R) := ex_pow_card_inter_le hη.2 hp hc _
        _ ≤ _ := pow_le_pow_right₀ hβ (short R h)
    · simp [h]

end OrDegree
