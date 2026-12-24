import List123.Forms

/-!
# From a monomial to a choice from the lists

This is Lemma 4.3. If a product of linear forms has a monomial that the spare values can afford, then by the Combinatorial
Nullstellensatz some choice from the lists meets all the conditions. The forbidden values make no difference, because the
terms that they change all have lower degree.
-/

open Finset MvPolynomial

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype σ]

theorem isHomogeneous_prod_rowForm (A : Matrix ι σ K) (S : Finset ι) : (∏ j ∈ S, rowForm A j).IsHomogeneous #S := by
  rw [card_eq_sum_ones]
  exact .prod _ _ _ fun j _ => A.toMvPolynomial_isHomogeneous j

/-- Subtracting a constant from each form does not change the terms of highest degree in their product. -/
theorem coeff_prod_rowForm_sub (A : Matrix ι σ K) (α : ι → K) {S : Finset ι} {d : σ →₀ ℕ}
    (hd : (d.sum fun _ e => e) = #S) : (∏ j ∈ S, (rowForm A j - C (α j))).coeff d = (∏ j ∈ S, rowForm A j).coeff d := by
  classical
  simp only [sub_eq_add_neg, ← map_neg, prod_add, ← map_prod, coeff_sum]
  rw [sum_eq_single_of_mem S (mem_powerset_self S)]
  · simp
  · intro T hT hne
    have : #T < #S := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hT, hne⟩)
    exact ((isHomogeneous_prod_rowForm A T).mul (isHomogeneous_C σ _)).coeff_eq_zero (hd.trans_ne this.ne')

/-- Lemma 4.3 when each of the forms in `S` has to avoid one value. -/
theorem HasMonomialDividing.exists_ne {A : Matrix ι σ K} {S : Finset ι} {c : σ → ℕ}
    (h : HasMonomialDividing (∏ j ∈ S, rowForm A j) c) (α : ι → K) (L : σ → Finset K) (hL : ∀ i, c i < #(L i)) :
    ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j ∈ S, A j ⬝ᵥ y ≠ α j := by
  classical
  obtain ⟨d, hd, hdc⟩ := h
  have hdeg : d.degree = #S := by_contra fun h => hd ((isHomogeneous_prod_rowForm A S).coeff_eq_zero h)
  rw [← coeff_prod_rowForm_sub A α hdeg] at hd
  have htop : (∏ j ∈ S, (rowForm A j - C (α j))).totalDegree ≤ d.degree := by
    rw [hdeg, card_eq_sum_ones]
    exact (totalDegree_finsetProd _ _).trans <| sum_le_sum fun j _ =>
      (totalDegree_sub_C_le _ _).trans (A.toMvPolynomial_totalDegree_le j)
  obtain ⟨y, hy, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ d hd
    (htop.antisymm (le_totalDegree (mem_support_iff.2 hd))) L fun i => (hdc i).trans_lt (hL i)
  rw [map_prod, prod_ne_zero_iff] at hne
  exact ⟨y, hy, fun j hj => by simpa [sub_eq_zero] using hne j hj⟩

/-- **Lemma 4.3.** If `ℓ ^ t` has a monomial dividing `y ^ c`, then with `c i` spare values for each variable `i`, each form
`j` can avoid `t j` values. -/
theorem HasMonomialDividing.exists_avoiding [Fintype ι] {A : Matrix ι σ K} {t : ι → ℕ} {c : σ → ℕ}
    (h : HasMonomialDividing (∏ j, rowForm A j ^ t j) c) (L : σ → Finset K) (F : ι → Finset K)
    (hL : ∀ i, c i < #(L i)) (hF : ∀ j, #(F j) ≤ t j) : ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, A j ⬝ᵥ y ∉ F j := by
  -- Write each row once for each of its forbidden values.
  have hdvd : ∏ p ∈ univ.sigma F, rowForm (A.submatrix Sigma.fst id) p ∣ ∏ j, rowForm A j ^ t j := by
    rw [prod_sigma]
    refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
    exact (dvd_of_eq (prod_const (rowForm A j))).trans (pow_dvd_pow _ (hF j))
  obtain ⟨y, hy, hne⟩ := (h.of_dvd hdvd).exists_ne (fun p => p.2) L hL
  exact ⟨y, hy, fun j hj => hne ⟨j, _⟩ (mem_sigma.2 ⟨mem_univ _, hj⟩) rfl⟩

end List123
