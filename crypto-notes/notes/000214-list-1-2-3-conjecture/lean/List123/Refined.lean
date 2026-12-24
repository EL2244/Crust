import List123.Forms
import List123.Statements
import List123.Identity.ReadingOff

/-!
# The refined splitting theorem

We treat the variables and the rows as one family of forms, and travel to `f^w = ℓ^b / y^c`. The identity of Section 5
gives a basis `B` for which `f^w / f_B` is not discarded. That `B` is a basis is the nonzero determinant, and that the fraction
is not discarded is the surviving monomial.
-/

open Finset MvPolynomial Sum

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The exponents `w` at the end of the route. -/
def target (b : ι → ℕ) (c : σ → ℕ) : σ ⊕ ι → ℤ := Sum.elim (fun i => -c i) fun j => b j

/-- The basis `y_1, …, y_n`. -/
def variableBasis : Finset (σ ⊕ ι) := univ.map .inl

section VariablesAndRows

variable [DecidableEq σ] [Arrangement K σ (σ ⊕ ι)] {A : Matrix ι σ K} {b : ι → ℕ} {c : σ → ℕ} {B : Finset (σ ⊕ ι)}
  (hf : f = Sum.elim (fun i : σ => Pi.single i (1 : K)) fun j => A j)
include hf

theorem isBasis_variableBasis : IsBasis (variableBasis : Finset (σ ⊕ ι)) where
  independent := by
    rw [Independent, variableBasis, coe_map]
    refine .image_of_comp _ _ ?_
    simpa [hf, Function.comp_def] using Pi.linearIndependent_single_one σ K
  flat_eq := eq_univ_of_forall fun e => mem_flat.2 fun v hv => by
    rw [show v = 0 from funext (by simpa [Vanishes, variableBasis, hf] using hv), dotProduct_zero]

/-- If the rows in `X` outweigh its variables, then by Hall's condition one of these rows involves a variable outside `X`. -/
theorem canExchange_of_hall (hall : ∀ J : Finset ι, ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i) :
    CanExchange variableBasis (target b c) := by
  intro X hX
  obtain ⟨i, hi, hiX⟩ : ∃ i ∈ occurring A X.toRight, i ∉ X.toLeft := not_subset.1 fun h => by
    have := (hall X.toRight).trans (sum_le_sum_of_subset h)
    rw [← X.toLeft_disjSum_toRight, sum_disjSum] at hX
    simp only [target, elim_inl, elim_inr, sum_neg_distrib, ← Nat.cast_sum] at hX
    omega
  obtain ⟨j, hj, hji⟩ := mem_occurring.1 hi
  refine ⟨inl i, by simp [variableBasis], by simpa using hiX, inr j, by simpa using hj, ?_⟩
  have hB₀ := isBasis_variableBasis hf
  have : dual (variableBasis : Finset (σ ⊕ ι)) (inl i) = Pi.single i 1 := by
    simpa [variableBasis, hf, Pi.single_apply] using hB₀.sum_dual (Pi.single i 1)
  simpa [this, hf] using hji

/-- A basis has as many rows `J` as it lacks variables `I`, and its dual basis inverts `A[J, I]`. -/
theorem IsBasis.exists_det_ne_zero (hB : IsBasis B) : ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ),
    univ.map J = B.toRight ∧ univ.map I = B.toLeftᶜ ∧ (A.submatrix J I).det ≠ 0 := by
  have hcard : #B.toLeftᶜ = #B.toRight := by
    rw [card_compl, ← hB.card_eq, ← B.card_toLeft_add_card_toRight, Nat.add_sub_cancel_left]
  obtain ⟨J, hJ⟩ := Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin #B.toRight)
  obtain ⟨I, hI⟩ := Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans hcard.symm)
  refine ⟨_, J, I, hJ, hI, Matrix.det_ne_zero_of_right_inverse (B := .of fun r s => dual B (inr (J s)) (I r)) ?_⟩
  ext r s
  have hmem (r) : inr (J r) ∈ B := mem_toRight.1 (hJ.subset (by simp))
  calc ∑ t, A (J r) (I t) * dual B (inr (J s)) (I t)
      = ∑ i ∈ B.toLeftᶜ, A (J r) i * dual B (inr (J s)) i := by rw [← hI, sum_map]
    _ = A (J r) ⬝ᵥ dual B (inr (J s)) := sum_subset (subset_univ _) fun i _ hi =>
      mul_eq_zero_of_right _ (by simpa [hf] using hB.independent.apply_dual (e := inl i) (by simpa using hi) (hmem s))
    _ = _ := by simpa [hf, Matrix.one_apply] using hB.independent.apply_dual (hmem r) (hmem s)

/-- `f^w / f_B` is the polynomial `y_I ℓ^b / ℓ_J` divided by `y^(c + 1)`. -/
theorem frac_target (hb : ∀ j, 1 ≤ b j) : frac (target b c) B =
    ofPoly ((∏ i ∈ B.toLeftᶜ, X i) * ∏ j, rowForm A j ^ (if j ∈ B.toRight then b j - 1 else b j)) *
      power (Sum.elim (fun i => -c i - 1) 0 : σ ⊕ ι → ℤ) := by
  have : B.toLeftᶜ = ({i | inl i ∉ B} : Finset σ) := by ext; simp
  rw [frac_eq_power, power, power, Fintype.prod_sum_type, Fintype.prod_sum_type, this, prod_filter, map_mul, map_prod,
    map_prod, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun j _ => ?_)
  · have : ofPoly (X i) = form (inl i : σ ⊕ ι) := by simp [form, hf]
    by_cases h : inl i ∈ B <;> simp [target, h, this, ← zpow_one_add₀]
  · have : ofPoly (rowForm A j) = form (inr j : σ ⊕ ι) := by simp [form, hf, rowForm_eq_sum, linear_apply]
    by_cases h : inr j ∈ B <;> simp [target, h, this, ← zpow_natCast, Nat.cast_sub (hb j)]

/-- Such a fraction is discarded unless its numerator has a monomial dividing `y^c`. -/
theorem hasMonomialDividing_of_kept {p : MvPolynomial σ K}
    (kept : ofPoly p * power (Sum.elim (fun i => -c i - 1) 0 : σ ⊕ ι → ℤ) ∉ discarded σ K) : HasMonomialDividing p c := by
  by_contra h
  refine kept ?_
  rw [p.as_sum, map_sum, sum_mul]
  refine sum_mem fun d hd => ?_
  obtain ⟨i, hi⟩ : ∃ i, c i < d i := by by_contra! hc; exact h ⟨d, mem_support_iff.1 hd, hc⟩
  have : ofPoly (monomial d (p.coeff d)) = p.coeff d • power (Sum.elim (fun i => d i) 0 : σ ⊕ ι → ℤ) := by
    simp [monomial_eq, C_mul', Finsupp.prod_fintype, power, form, hf]
  rw [this, Algebra.smul_mul_assoc, ← power_add]
  exact Submodule.smul_of_tower_mem _ _ <| power_mem_discarded (isBasis_variableBasis hf).independent (x := inl i)
    (by simp [variableBasis]) (by simp [variableBasis]) (by simp; omega)

end VariablesAndRows

/-- **Theorem 4.1 (Refined splitting theorem).** -/
theorem exists_refined_split [CharZero K] (A : Matrix ι σ K) (b : ι → ℕ) (c : σ → ℕ) (hb : ∀ j, 1 ≤ b j)
    (hall : ∀ J : Finset ι, ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i) (j₀ : ι) :
    ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), j₀ ∉ univ.map J ∧ (A.submatrix J I).det ≠ 0 ∧
      HasMonomialDividing ((∏ r, X (I r)) * ∏ j, rowForm A j ^ (if j ∈ univ.map J then b j - 1 else b j)) c := by
  classical
  -- By Hall's condition no row is zero.
  let family : Arrangement K σ (σ ⊕ ι) :=
    { f := Sum.elim (fun i => Pi.single i 1) fun j => A j
      f_ne_zero := by
        rintro (i | j) h
        · simpa using congrFun h i
        · have : occurring A {j} = ∅ := by ext; simp [show A j = 0 from h]
          exact Nat.ne_of_gt (hb j) (by simpa [this] using hall {j})
      spans := top_unique <| (Pi.basisFun K σ).span_eq.ge.trans <| Submodule.span_mono <|
        Set.range_subset_iff.2 fun i => ⟨inl i, by simp⟩ }
  have hf : family.f = Sum.elim (fun i => Pi.single i 1) fun j => A j := rfl
  obtain ⟨B, hB, hj₀, kept⟩ := exists_basis_kept_without (isBasis_variableBasis hf) (canExchange_of_hall hf hall)
    (j₀ := inr j₀) (by simp [variableBasis]) (by simpa [target] using Nat.ne_of_gt (hb j₀))
  obtain ⟨k, J, I, hJ, hI, hdet⟩ := hB.exists_det_ne_zero hf
  rw [frac_target hf hb, ← hJ, ← hI, Finset.prod_map] at kept
  exact ⟨k, J, I, by rwa [hJ, mem_toRight], hdet, hasMonomialDividing_of_kept hf kept⟩

theorem refined_splitting : RefinedSplitting := by
  intro K _ _ ι σ _ _ _ A b c hb hall j₀
  cases isEmpty_or_nonempty ι
  · exact ⟨0, .ofIsEmpty, .ofIsEmpty, by simp, by simp, 0, by simp, by simp⟩
  obtain ⟨k, J, I, hJ, h⟩ := exists_refined_split A b c hb hall (j₀.getD (Classical.arbitrary ι))
  exact ⟨k, J, I, fun r hr => hJ (by simp [hr]), h⟩

end List123
