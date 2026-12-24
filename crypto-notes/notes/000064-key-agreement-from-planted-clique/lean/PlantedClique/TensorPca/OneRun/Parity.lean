import PlantedClique.TensorPca.OneRun.Sizes
import PlantedClique.Gaussians.Hermite

/-!
# Parity and the filter leave one term

A party multiplies the tensor at each of the `k` nodes by a random sign, and we look for a correlation with the product
of these signs. So only terms that are odd at every node count. The first of them has degree `k`, and is linear at every
node. The next has degree `k + 2`, and Alice's filter removes that and many more.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {α : Type} [MeasurableSpace α] {μ : Random α} {k n : ℕ} {ε : ℝ}

/-! ## The odd part -/

/-- The correlation of `Φ` with the product of the signs. It keeps the part of `Φ` that is odd at every node. -/
def oddMean (Φ : (Fin k → Bool) → ℝ) : ℝ := (unif _).ex fun σ => (∏ u, sgn (σ u)) * Φ σ

private theorem abs_prod_signs (σ : Fin k → Bool) : |∏ u, sgn (σ u)| = 1 := by simp [abs_prod]

theorem abs_oddMean_le {Φ : (Fin k → Bool) → ℝ} (bounded : ∀ σ, |Φ σ| ≤ ε) : |oddMean Φ| ≤ ε :=
  Law.abs_ex_le_const _ fun σ => by simpa only [abs_mul, abs_prod_signs, one_mul] using bounded σ

theorem oddMean_sub (Φ Ψ : (Fin k → Bool) → ℝ) : (oddMean fun σ => Φ σ - Ψ σ) = oddMean Φ - oddMean Ψ := by
  simp only [oddMean, mul_sub, Law.ex_sub]

theorem oddMean_const_mul (c : ℝ) (Φ : (Fin k → Bool) → ℝ) : (oddMean fun σ => c * Φ σ) = c * oddMean Φ := by
  simp only [oddMean, mul_left_comm _ c, Law.ex_const_mul]

theorem oddMean_mul_const (Φ : (Fin k → Bool) → ℝ) (c : ℝ) : (oddMean fun σ => Φ σ * c) = oddMean Φ * c := by
  simp only [oddMean, ← mul_assoc, Law.ex_mul_const]

section

variable {Φ : (Fin k → Bool) → α → ℝ}

theorem integrable_oddMean (integrable : ∀ σ, Integrable (Φ σ) μ.toMeasure) :
    Integrable (fun a => oddMean (Φ · a)) μ.toMeasure := Random.integrable_law_ex _ fun σ => (integrable σ).const_mul _

theorem oddMean_ex (integrable : ∀ σ, Integrable (Φ σ) μ.toMeasure) :
    (oddMean fun σ => μ.ex (Φ σ)) = μ.ex fun a => oddMean (Φ · a) := by
  simp only [oddMean, ← Random.ex_const_mul]
  exact Random.law_ex_comm _ fun σ _ => (integrable σ).const_mul _

theorem meanLE_oddMean (small : ∀ σ, μ.MeanLE (Φ σ) ε) : μ.MeanLE (fun a => oddMean (Φ · a)) ε :=
  .law_ex _ fun σ _ => (small σ).bounded_mul fun _ => (abs_prod_signs σ).le

end

/-! ## Alice's filter -/

/-- The correlation with Alice's sign, for a function `Φ` of her strength and of the signs at her nodes. Her sign is the
product of those signs and the sign `τ` of her filter. -/
def filteredMean (n : ℕ) (Φ : ℝ → (Fin k → Bool) → ℝ) : ℝ := (aliceFilter k n).ex fun (r, τ) => sgn τ * oddMean (Φ r)

theorem filteredMean_sub (Φ Ψ : ℝ → (Fin k → Bool) → ℝ) :
    (filteredMean n fun r σ => Φ r σ - Ψ r σ) = filteredMean n Φ - filteredMean n Ψ := by
  simp only [filteredMean, oddMean_sub, mul_sub, Law.ex_sub]

theorem filteredMean_mul_const (Φ : ℝ → (Fin k → Bool) → ℝ) (c : ℝ) :
    (filteredMean n fun r σ => Φ r σ * c) = filteredMean n Φ * c := by
  simp only [filteredMean, oddMean_mul_const, ← mul_assoc, Law.ex_mul_const]

section

variable {Φ : ℝ → (Fin k → Bool) → α → ℝ}

theorem integrable_filteredMean (integrable : ∀ r σ, Integrable (Φ r σ) μ.toMeasure) :
    Integrable (fun a => filteredMean n (Φ · · a)) μ.toMeasure :=
  Random.integrable_law_ex _ fun (r, _) => (integrable_oddMean (integrable r)).const_mul _

theorem filteredMean_ex (integrable : ∀ r σ, Integrable (Φ r σ) μ.toMeasure) :
    (filteredMean n fun r σ => μ.ex (Φ r σ)) = μ.ex fun a => filteredMean n (Φ · · a) := by
  simp only [filteredMean, oddMean_ex (integrable _), ← Random.ex_const_mul]
  exact Random.law_ex_comm _ fun (r, _) _ => (integrable_oddMean (integrable r)).const_mul _

/-- What is small at every weak strength and for all signs is small after filtering. -/
theorem meanLE_filteredMean (small : ∀ r, Weak n r → ∀ σ, μ.MeanLE (Φ r σ) ε) :
    μ.MeanLE (fun a => filteredMean n (Φ · · a)) ε := by
  refine .law_ex _ fun (r, τ) drawn => ?_
  obtain ⟨low, high⟩ := filter_strength (by positivity) drawn
  exact (meanLE_oddMean (small r ⟨low, high⟩)).bounded_mul fun _ => (abs_sgn τ).le

end

/-! ## The terms of a likelihood ratio -/

/-- The odd part of the coefficient of `r ^ j` in a likelihood ratio to which the node `u` contributes `± x u`. -/
def oddCoeff (v : ℝ) (x : Fin k → ℝ) (j : ℕ) : ℝ := oddMean fun σ => hermite j (∑ u, sgn (σ u) * x u) v

/-- The first node takes some degree `i`, of which its sign keeps the odd part. The other nodes share the rest. -/
private theorem oddCoeff_succ (v : ℝ) (x : Fin (k + 1) → ℝ) (j : ℕ) : oddCoeff v x j = ∑ i ∈ range (j + 1),
    (hermite i (x 0) 0 - hermite i (-x 0) 0) / 2 * oddCoeff v (fun u => x u.succ) (j - i) := by
  have first (i : ℕ) : (hermite i (x 0) 0 - hermite i (-x 0) 0) / 2
      = (unif Bool).ex fun b => sgn b * hermite i (sgn b * x 0) 0 := by simp [ex_unif, sub_eq_add_neg]
  refine (congrArg (Law.ex · id) (law_finCons _)).trans ?_
  simp only [first, oddCoeff, oddMean, Law.ex_bind, law, Law.ex_map, id, ← Law.ex_mul_const, ← Law.ex_sum]
  refine Law.ex_congr _ fun b => ?_
  simp only [← Law.ex_const_mul, ← Law.ex_sum, mul_mul_mul_comm (sgn b) (hermite _ _ _), ← mul_sum, ← hermite_add]
  exact Law.ex_congr _ fun σ => by simp [Fin.prod_univ_succ, Fin.sum_univ_succ]

/-- **(Parity),** for a likelihood ratio. Up to the degree `k + 1`, the only term that is odd at every node is the
product. -/
theorem oddCoeff_eq (v : ℝ) (x : Fin k → ℝ) {j : ℕ} (low : j ≤ k + 1) :
    oddCoeff v x j = if j = k then ∏ u, x u else 0 := by
  induction k generalizing j with
  | zero => obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega) <;> simp [oddCoeff, oddMean, hermite]
  | succ k ih =>
    rw [oddCoeff_succ]
    obtain _ | j := j
    · simp [hermite]
    -- The first node must take the degree 1.
    rw [sum_eq_single_of_mem 1 (mem_range.2 (by omega)) fun i mem other => ?_, ih _ (by omega)]
    · simp [hermite, Fin.prod_univ_succ]
    obtain (rfl | rfl) | high : (i = 0 ∨ i = 2) ∨ 3 ≤ i := by omega
    -- The degrees 0 and 2 are even, and a higher one leaves too little for the other nodes.
    · simp [hermite]
    · simp [hermite]
    · rw [ih _ (by omega), ite_eq_right (by have := mem_range.1 mem; omega), mul_zero]

theorem oddMean_truncatedDensity (D : ℕ) (r v : ℝ) (x : Fin k → ℝ) :
    (oddMean fun σ => truncatedDensity D r (∑ u, sgn (σ u) * x u) v) = ∑ j ∈ range D, r ^ j * oddCoeff v x j := by
  simp only [oddCoeff, oddMean, truncatedDensity, mul_sum, Law.ex_sum, mul_left_comm _ (r ^ _), Law.ex_const_mul]

/-- For Bob, who has no filter, one term is left below the degree `k + 2`. -/
theorem oddMean_low_terms (r v : ℝ) (x : Fin k → ℝ) :
    (oddMean fun σ => truncatedDensity (k + 2) r (∑ u, sgn (σ u) * x u) v) = r ^ k * ∏ u, x u := by
  rw [oddMean_truncatedDensity,
    sum_congr rfl fun j mem => by rw [oddCoeff_eq v x (Nat.lt_succ_iff.1 (mem_range.1 mem))]]
  simp

/-- For Alice, one term is left below the cutoff of her filter. -/
theorem filteredMean_low_terms (v : ℝ) (x : Fin k → ℝ) :
    (filteredMean n fun r σ => truncatedDensity (cutoff k) r (∑ u, sgn (σ u) * x u) v) = aliceGain k n * ∏ u, x u := by
  simp only [filteredMean, aliceFilter, cutoff, oddMean_truncatedDensity, mul_sum, Law.ex_sum, ← mul_assoc,
    Law.ex_mul_const]
  rw [sum_eq_single_of_mem k (mem_range.2 (by omega)) fun j mem other => ?_, oddCoeff_eq v x k.le_succ, ite_eq_left rfl,
    aliceGain, filterGain]
  -- Parity removes the degrees below `k`, and the filter those above.
  obtain below | above := other.lt_or_gt
  · rw [oddCoeff_eq v x (by omega), ite_eq_right other, mul_zero]
  · rw [filter_removes above (Nat.lt_succ_iff.1 (mem_range.1 mem)), zero_mul]

end PlantedClique.Pca
