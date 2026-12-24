import Shared.Algebra.MvPolynomial.Dimension

/-!
# Factorizations of a monomial

Monomials are exponent vectors, so their product is written `+`. The main fact is `eq_of_exchange`: exchanges of single
variables connect all factorizations of a monomial into two factors of given degrees.
-/

namespace RankBarrier

open MvPolynomial Finsupp

variable {σ : Type} {k l : ℕ} {μ ν μ' ν' : σ →₀ ℕ}

theorem exists_eq_single_add {i : σ} (h : μ i ≠ 0) : ∃ μ₀, μ = single i 1 + μ₀ :=
  le_iff_exists_add.1 (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))

variable [Fintype σ]

theorem mem_monomialsOfDegree_zero : μ ∈ monomialsOfDegree σ 0 ↔ μ = 0 := by
  simp [mem_monomialsOfDegree, Finsupp.ext_iff]

theorem add_mem_monomialsOfDegree (hμ : μ ∈ monomialsOfDegree σ k) (hν : ν ∈ monomialsOfDegree σ l) :
    μ + ν ∈ monomialsOfDegree σ (k + l) := by
  simp_all [mem_monomialsOfDegree, Finset.sum_add_distrib]

theorem single_add_mem_monomialsOfDegree {i : σ} :
    single i 1 + μ ∈ monomialsOfDegree σ (k + 1) ↔ μ ∈ monomialsOfDegree σ k := by
  classical simp [mem_monomialsOfDegree, Finset.sum_add_distrib, single_apply, Nat.add_comm 1]

/-- Replacing one variable by another keeps the degree. -/
theorem replace_mem_monomialsOfDegree {i : σ} (h : single i 1 + μ ∈ monomialsOfDegree σ k) (j : σ) :
    single j 1 + μ ∈ monomialsOfDegree σ k := by
  classical simpa [mem_monomialsOfDegree, Finset.sum_add_distrib, single_apply] using h

/-- A monomial of positive degree is a variable times a monomial. -/
theorem exists_variable_of_mem (h : μ ∈ monomialsOfDegree σ (k + 1)) :
    ∃ i, ∃ μ₀ ∈ monomialsOfDegree σ k, μ = single i 1 + μ₀ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mem_monomialsOfDegree.1 h).trans_ne k.succ_ne_zero)
  obtain ⟨μ₀, rfl⟩ := exists_eq_single_add hi
  exact ⟨i, μ₀, single_add_mem_monomialsOfDegree.1 h, rfl⟩

/-- A monomial can be factored with any two degrees that add up to its own. -/
theorem exists_factors_of_mem (h : μ' ∈ monomialsOfDegree σ (k + l)) :
    ∃ μ ∈ monomialsOfDegree σ k, ∃ ν ∈ monomialsOfDegree σ l, μ' = μ + ν := by
  simp only [mem_monomialsOfDegree, ← degree_eq_sum] at h ⊢
  obtain ⟨μ, le, rfl⟩ := exists_le_degree_eq μ' k (by omega)
  obtain ⟨ν, rfl⟩ := exists_add_of_le le
  exact ⟨μ, rfl, ν, by simpa using h, rfl⟩

theorem monomial_mem {F : Type} [Field F] (h : μ ∈ monomialsOfDegree σ k) :
    monomial μ 1 ∈ homogeneousSubmodule σ F k :=
  isHomogeneous_monomial 1 (μ.degree_eq_sum.trans (mem_monomialsOfDegree.1 h))

/-- **A monomial does not remember which variable came from which factor.** If a function of two monomials of degrees `k`
and `l` does not change when they exchange a variable, then it depends only on their product. -/
theorem eq_of_exchange {β : Type} (φ : (σ →₀ ℕ) → (σ →₀ ℕ) → β)
    (exchange : ∀ i j μ ν, single i 1 + μ ∈ monomialsOfDegree σ k → single j 1 + ν ∈ monomialsOfDegree σ l →
      φ (single i 1 + μ) (single j 1 + ν) = φ (single j 1 + μ) (single i 1 + ν))
    (hμ : μ ∈ monomialsOfDegree σ k) (hν : ν ∈ monomialsOfDegree σ l) (hμ' : μ' ∈ monomialsOfDegree σ k)
    (product : μ + ν = μ' + ν') : φ μ ν = φ μ' ν' := by
  induction k generalizing φ μ ν μ' with
  | zero =>
    rw [mem_monomialsOfDegree_zero] at hμ hμ'
    subst hμ hμ'
    rw [add_left_cancel product]
  | succ k ih =>
    obtain ⟨j, μ', hμ₀', rfl⟩ := exists_variable_of_mem hμ'
    -- Once the variable `j` is in the first factor, it can stay there.
    have rest {μ ν : σ →₀ ℕ} (hμ : μ ∈ monomialsOfDegree σ k) (hν : ν ∈ monomialsOfDegree σ l)
        (product : single j 1 + μ + ν = single j 1 + μ' + ν') : φ (single j 1 + μ) ν = φ (single j 1 + μ') ν' := by
      refine ih (fun μ => φ (single j 1 + μ)) (fun i i' μ ν hμ hν => ?_) hμ hν hμ₀' (by simpa [add_assoc] using product)
      rw [add_left_comm, add_left_comm (single j 1)]
      exact exchange i i' _ ν (add_left_comm (single j 1) _ μ ▸ single_add_mem_monomialsOfDegree.2 hμ) hν
    have occurs : μ j ≠ 0 ∨ ν j ≠ 0 := by
      have := DFunLike.congr_fun product j
      simp only [Finsupp.add_apply, single_eq_same] at this
      omega
    rcases occurs with first | second
    · obtain ⟨μ, rfl⟩ := exists_eq_single_add first
      exact rest (single_add_mem_monomialsOfDegree.1 hμ) hν product
    · obtain ⟨ν, rfl⟩ := exists_eq_single_add second
      obtain ⟨i, μ, hμ₀, rfl⟩ := exists_variable_of_mem hμ
      rw [exchange i j μ ν hμ hν]
      exact rest hμ₀ (replace_mem_monomialsOfDegree hν i) (by rw [← product]; abel)

end RankBarrier
