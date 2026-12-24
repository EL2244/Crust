import ArbitraryGates.Sums.Kernels

/-! # Few exceptions (Lemma 8.5)

Each of many positions should get an expensive factor `A i`, and a cheap factor `A' i` is close to it. With negative
weights it is enough to use the expensive factor at `h` positions: by inclusion and exclusion, the errors that involve
at most `h` positions cancel exactly, and the others are exponentially small in `h`. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] {h : ℕ}

/-- The number of elements of a set that is given by one bit at each position. -/
def size (J : ι → Bool) : ℕ := #{i | J i}

theorem size_mono {I J : ι → Bool} (subset : ∀ i, J i → I i) : size J ≤ size I :=
  card_le_card (monotone_filter_right _ fun i _ => subset i)

/-- A circuit of linear size can count. -/
theorem hasCirc_size_le (h : ℕ) : HasCirc (fun I : ι → Bool => size I ≤ h) (11 * Fintype.card ι) :=
  (Circ.at_most (s := 5 * Fintype.card ι) (Fintype.card ι) h (by gates)
    fun _ => (card_le_univ _).trans_lt Nat.lt_two_pow_self).mono (by omega)

/-- The sign (-1)^|I \ J| if `J ⊆ I`, and 0 otherwise. -/
def subsetSign (I J : ι → Bool) : ℝ := ∏ i, if I i = J i then 1 else if I i then -1 else 0

theorem abs_subsetSign_le (I J : ι → Bool) : |subsetSign I J| ≤ 1 := by
  rw [subsetSign, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by split_ifs <;> simp

theorem isSignedSum_subsetSign :
    IsSignedSum (fun p : (ι → Bool) × (ι → Bool) => subsetSign p.2 p.1) (Fintype.card ι * 7) := by
  refine IsSignedSum.prod (s := 5) univ fun i _ => ?_
  have subset : HasCirc (fun p : (ι → Bool) × (ι → Bool) => p.1 i → p.2 i) 1 := by gates
  have missing : HasCirc (fun p : (ι → Bool) × (ι → Bool) => if p.2 i ∧ ¬p.1 i then (1 : F2) else 0) 2 := by gates
  exact ((IsSignedSum.test subset).mul (.sign missing)).congr fun p => by
    cases hJ : p.1 i <;> cases hI : p.2 i <;> simp [hI, hJ]

variable [DecidableEq ι]

/-- The paper's μₕ(J), the weight of the set `J` of exceptions. -/
def exceptionWeight (h : ℕ) (J : ι → Bool) : ℝ := ∑ I, 𝟙[size I ≤ h] * subsetSign I J

/-- There are never more than `h` exceptions. -/
theorem exceptionWeight_eq_zero {J : ι → Bool} (large : h < size J) : exceptionWeight h J = 0 := by
  refine sum_eq_zero fun I _ => ?_
  by_cases subset : ∀ i, J i → I i
  · rw [ind_neg (large.trans_le (size_mono subset)).not_ge, zero_mul]
  · obtain ⟨i, hJ, hI⟩ : ∃ i, J i = true ∧ I i = false := by simpa using subset
    rw [subsetSign, prod_eq_zero (mem_univ i) (by simp [hI, hJ]), mul_zero]

/-- Choosing the exceptions has a norm of at most 4 for each position. The paper has the sharper bound 3. -/
theorem sum_abs_exceptionWeight : ∑ J : ι → Bool, |exceptionWeight h J| ≤ 2 ^ (2 * Fintype.card ι) := by
  have each (J : ι → Bool) : |exceptionWeight h J| ≤ ∑ _I : ι → Bool, 1 :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => abs_ind_mul_le (abs_subsetSign_le I J))
  exact (sum_le_sum fun J _ => each J).trans (by simp [two_mul, pow_add])

/-- Choosing the exceptions is a step of linear size. -/
theorem isSignedSum_exceptionWeight : IsSignedSum (exceptionWeight (ι := ι) h) (19 * Fintype.card ι + 2) := by
  have term := (IsSignedSum.test ((hasCirc_size_le h).comp (Circ.snd Circ.id))).mul (isSignedSum_subsetSign (ι := ι))
  exact term.sum.mono (by lengths; omega)

/-- All positions are treated alike. -/
theorem exceptionWeight_perm (π : Equiv.Perm ι) (J : ι → Bool) : exceptionWeight h (J ∘ π) = exceptionWeight h J := by
  refine (Fintype.sum_bijective _ π.bijective.comp_right _ _ fun I => ?_).symm
  rw [show size (I ∘ π) = size I from card_equiv π (by simp)]
  exact congrArg _ (Equiv.prod_comp π _).symm

/-- **Lemma 8.5,** for numbers. Where the paper uses it for operators, we apply it to their eigenvalues. -/
theorem few_exceptions {A A' : ι → ℝ} {δ : ℝ} (bounded : ∀ i, |A' i| ≤ 1) (close : ∀ i, |A i - A' i| ≤ δ)
    (nonneg : 0 ≤ δ) (small : δ ≤ 1) :
    |∑ J, exceptionWeight h J * ∏ i, (if J i then A i else A' i) - ∏ i, A i| ≤ 2 ^ Fintype.card ι * δ ^ h := by
  -- Write each factor as `A' i` plus a difference, and expand. The term `I` takes the differences in `I`.
  let term (I : ι → Bool) := ∏ i, if I i then A i - A' i else A' i
  have all : ∏ i, A i = ∑ I, term I := by
    rw [← Fintype.prod_sum fun i (b : Bool) => if b then A i - A' i else A' i]
    simp
  -- The weighted sum consists of the terms with at most `h` differences.
  have each (I : ι → Bool) : ∑ J, subsetSign I J * ∏ i, (if J i then A i else A' i) = term I := by
    simp only [subsetSign, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun i (b : Bool) => (if I i = b then 1 else if I i then -1 else 0) * if b then A i else A' i]
    exact prod_congr rfl fun i _ => by cases I i <;> simp [sub_eq_add_neg]
  have kept : ∑ J, exceptionWeight h J * ∏ i, (if J i then A i else A' i) = ∑ I, 𝟙[size I ≤ h] * term I := by
    simp only [exceptionWeight, ← each, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  -- Each of the other terms is at most `δ ^ h`.
  have tiny (I : ι → Bool) : |term I| ≤ δ ^ size I := by
    rw [abs_prod, size, ← prod_const, prod_filter]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by split_ifs; exacts [close i, bounded i]
  rw [kept, all, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => δ ^ h) fun I _ => ?_).trans (by simp))
  by_cases few : size I ≤ h
  · simpa [few] using pow_nonneg nonneg h
  · simpa [few] using (tiny I).trans (pow_le_pow_of_le_one nonneg small (by omega : h ≤ size I))

end ArbitraryGates
