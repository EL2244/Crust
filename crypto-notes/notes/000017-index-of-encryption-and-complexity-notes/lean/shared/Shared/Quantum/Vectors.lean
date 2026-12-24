import Shared.Quantum.Definitions.States

/-! # Lengths, inner products and Born's rule -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
variable {ι κ α : Type}

/-! ## Basis vectors and tensor products -/

theorem ket_apply [DecidableEq ι] (i j : ι) : ket i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

theorem ket_def [DecidableEq ι] (i : ι) : ket i = fun j => if j = i then 1 else 0 := funext (ket_apply i)

@[simp] theorem ket_self [DecidableEq ι] (i : ι) : ket i i = 1 := (ket_apply i i).trans (ite_eq_left rfl)

theorem ket_of_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) : ket i j = 0 := (ket_apply i j).trans (ite_eq_right h)

@[simp] theorem star_ket_apply [DecidableEq ι] (i j : ι) : (starRingEnd ℂ) (ket i j) = ket i j := by
  simp only [ket_def]; split_ifs <;> simp

@[simp] theorem tensor_apply (φ : Ket ι) (ψ : Ket κ) (p : ι × κ) : tensor φ ψ p = φ p.1 * ψ p.2 := rfl

theorem tensor_ket [DecidableEq ι] [DecidableEq κ] (i : ι) (k : κ) : tensor (ket i) (ket k) = ket (i, k) := by
  ext ⟨a, b⟩
  by_cases h : a = i <;> simp [ket_def, h]

theorem tensor_add_left (φ φ' : Ket ι) (ψ : Ket κ) : tensor (φ + φ') ψ = tensor φ ψ + tensor φ' ψ := by
  ext; simp [add_mul]

theorem tensor_add_right (φ : Ket ι) (ψ ψ' : Ket κ) : tensor φ (ψ + ψ') = tensor φ ψ + tensor φ ψ' := by
  ext; simp [mul_add]

theorem tensor_sub_left (φ φ' : Ket ι) (ψ : Ket κ) : tensor (φ - φ') ψ = tensor φ ψ - tensor φ' ψ := by
  ext; simp [sub_mul]

theorem tensor_sub_right (φ : Ket ι) (ψ ψ' : Ket κ) : tensor φ (ψ - ψ') = tensor φ ψ - tensor φ ψ' := by
  ext; simp [mul_sub]

theorem tensor_smul_left (c : ℂ) (φ : Ket ι) (ψ : Ket κ) : tensor (c • φ) ψ = c • tensor φ ψ := by
  ext; simp [mul_assoc]

theorem tensor_smul_right (c : ℂ) (φ : Ket ι) (ψ : Ket κ) : tensor φ (c • ψ) = c • tensor φ ψ := by
  ext; simp [mul_left_comm]

variable [Fintype ι] [Fintype κ]

/-- A vector is the sum of its amplitudes times the basis vectors. -/
theorem sum_smul_ket [DecidableEq ι] (ψ : Ket ι) : ∑ i, ψ i • ket i = ψ := by
  ext j; simp [ket_def, Finset.sum_apply]

/-! ## Lengths -/

theorem normSq_nonneg (ψ : Ket ι) : 0 ≤ normSq ψ := sum_nonneg fun _ _ => sq_nonneg _

/-- The length is the norm of Euclidean space. -/
theorem norm₂_eq_norm (ψ : Ket ι) : ‖ψ‖₂ = ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ ι)‖ := by rw [Matrix.l2Norm]

theorem norm₂_eq_sqrt (ψ : Ket ι) : ‖ψ‖₂ = √(normSq ψ) := (norm₂_eq_norm ψ).trans (EuclideanSpace.norm_eq _)

theorem norm₂_nonneg (ψ : Ket ι) : 0 ≤ ‖ψ‖₂ := (norm_nonneg _).trans_eq (norm₂_eq_norm ψ).symm

theorem norm₂_sq (ψ : Ket ι) : ‖ψ‖₂ ^ 2 = normSq ψ := by rw [norm₂_eq_sqrt, Real.sq_sqrt (normSq_nonneg ψ)]

theorem norm₂_le_norm₂ {φ : Ket ι} {ψ : Ket κ} : ‖φ‖₂ ≤ ‖ψ‖₂ ↔ normSq φ ≤ normSq ψ := by
  rw [norm₂_eq_sqrt, norm₂_eq_sqrt, Real.sqrt_le_sqrt_iff (normSq_nonneg ψ)]

/-- A bound on squared lengths gives a bound on lengths. -/
theorem norm₂_le_sqrt_mul {φ : Ket ι} {ψ : Ket κ} {c : ℝ} (h : normSq φ ≤ c * normSq ψ) : ‖φ‖₂ ≤ √c * ‖ψ‖₂ := by
  rw [norm₂_eq_sqrt, norm₂_eq_sqrt, ← Real.sqrt_mul' c (normSq_nonneg ψ)]
  exact Real.sqrt_le_sqrt h

theorem norm₂_le_sqrt {ψ : Ket ι} {c : ℝ} (h : normSq ψ ≤ c) : ‖ψ‖₂ ≤ √c := (norm₂_eq_sqrt ψ).trans_le (Real.sqrt_le_sqrt h)

theorem normSq_le_of_norm_le {φ ψ : Ket ι} (h : ∀ i, ‖φ i‖ ≤ ‖ψ i‖) : normSq φ ≤ normSq ψ :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

@[simp] theorem normSq_zero : normSq (0 : Ket ι) = 0 := by simp [normSq]

@[simp] theorem normSq_neg (ψ : Ket ι) : normSq (-ψ) = normSq ψ := by simp [normSq]

theorem normSq_smul (c : ℂ) (ψ : Ket ι) : normSq (c • ψ) = ‖c‖ ^ 2 * normSq ψ := by
  simp [normSq, mul_pow, mul_sum]

theorem normSq_eq_zero {ψ : Ket ι} : normSq ψ = 0 ↔ ψ = 0 := by
  simp [normSq, sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖ψ i‖, funext_iff]

@[simp] theorem normSq_ket [DecidableEq ι] (i : ι) : normSq (ket i) = 1 := by
  rw [normSq, sum_eq_single i (fun j _ h => by simp [ket_of_ne h]) (by simp)]; simp

theorem normSq_tensor (φ : Ket ι) (ψ : Ket κ) : normSq (tensor φ ψ) = normSq φ * normSq ψ := by
  simp [normSq, Fintype.sum_prod_type, mul_pow, sum_mul_sum]

theorem normSq_comp_equiv (ψ : Ket ι) (e : κ ≃ ι) : normSq (ψ ∘ e) = normSq ψ := e.sum_comp fun i => ‖ψ i‖ ^ 2

/-- The squared length is the sum over the values of the first register. -/
theorem normSq_eq_sum_fst (ψ : Ket (ι × κ)) : normSq ψ = ∑ i, normSq fun k => ψ (i, k) := Fintype.sum_prod_type _

theorem normSq_eq_sum_snd (ψ : Ket (ι × κ)) : normSq ψ = ∑ k, normSq fun i => ψ (i, k) :=
  (Fintype.sum_prod_type _).trans sum_comm

@[simp] theorem norm₂_zero : ‖(0 : Ket ι)‖₂ = 0 := by simp [norm₂_eq_sqrt]

theorem norm₂_neg (ψ : Ket ι) : ‖-ψ‖₂ = ‖ψ‖₂ := by simp only [norm₂_eq_sqrt, normSq_neg]

theorem norm₂_sub_comm (φ ψ : Ket ι) : ‖φ - ψ‖₂ = ‖ψ - φ‖₂ := by rw [← norm₂_neg, neg_sub]

theorem norm₂_smul (c : ℂ) (ψ : Ket ι) : ‖c • ψ‖₂ = ‖c‖ * ‖ψ‖₂ := by
  simp only [norm₂_eq_norm, WithLp.toLp_smul, norm_smul]

theorem norm₂_add_le (φ ψ : Ket ι) : ‖φ + ψ‖₂ ≤ ‖φ‖₂ + ‖ψ‖₂ := by
  simp only [norm₂_eq_norm, WithLp.toLp_add]; exact norm_add_le _ _

theorem norm₂_sub_le (φ ψ : Ket ι) : ‖φ - ψ‖₂ ≤ ‖φ‖₂ + ‖ψ‖₂ := by
  simpa only [sub_eq_add_neg, norm₂_neg] using norm₂_add_le φ (-ψ)

theorem norm₂_triangle (φ χ ψ : Ket ι) : ‖φ - ψ‖₂ ≤ ‖φ - χ‖₂ + ‖χ - ψ‖₂ := by
  simpa only [sub_add_sub_cancel] using norm₂_add_le (φ - χ) (χ - ψ)

theorem abs_norm₂_sub_le (φ ψ : Ket ι) : |‖φ‖₂ - ‖ψ‖₂| ≤ ‖φ - ψ‖₂ := by
  simp only [norm₂_eq_norm, WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _

theorem norm₂_sum_le (s : Finset α) (ψ : α → Ket ι) : ‖∑ a ∈ s, ψ a‖₂ ≤ ∑ a ∈ s, ‖ψ a‖₂ := by
  simp only [norm₂_eq_norm, WithLp.toLp_sum]; exact norm_sum_le _ _

/-! ## Inner products -/

theorem braket_def (φ ψ : Ket ι) : braket φ ψ = ∑ i, star (φ i) * ψ i := rfl

theorem braket_eq_dotProduct (φ ψ : Ket ι) : braket φ ψ = star φ ⬝ᵥ ψ := rfl

/-- It is the inner product of Euclidean space. -/
theorem braket_eq_inner (φ ψ : Ket ι) : braket φ ψ = inner ℂ (WithLp.toLp 2 φ) (WithLp.toLp 2 ψ) := by
  rw [EuclideanSpace.inner_toLp_toLp, braket_eq_dotProduct, dotProduct_comm]

theorem braket_self (ψ : Ket ι) : braket ψ ψ = (normSq ψ : ℝ) := by
  simp only [braket_def, normSq, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl

theorem normSq_eq_re (ψ : Ket ι) : normSq ψ = (braket ψ ψ).re := by rw [braket_self, Complex.ofReal_re]

theorem star_braket (φ ψ : Ket ι) : star (braket φ ψ) = braket ψ φ := by simp [braket_def, mul_comm]

theorem re_braket_comm (φ ψ : Ket ι) : (braket φ ψ).re = (braket ψ φ).re := by rw [← star_braket ψ φ]; rfl

theorem norm_braket_comm (φ ψ : Ket ι) : ‖braket φ ψ‖ = ‖braket ψ φ‖ := by rw [← star_braket, norm_star]

@[simp] theorem braket_zero_left (ψ : Ket ι) : braket 0 ψ = 0 := by simp [braket_def]

@[simp] theorem braket_zero_right (ψ : Ket ι) : braket ψ 0 = 0 := by simp [braket_def]

theorem braket_add_left (φ χ ψ : Ket ι) : braket (φ + χ) ψ = braket φ ψ + braket χ ψ := by
  simp [braket_def, add_mul, sum_add_distrib]

theorem braket_add_right (φ χ ψ : Ket ι) : braket φ (χ + ψ) = braket φ χ + braket φ ψ := by
  simp [braket_def, mul_add, sum_add_distrib]

theorem braket_neg_left (φ ψ : Ket ι) : braket (-φ) ψ = -braket φ ψ := by simp [braket_def]

theorem braket_neg_right (φ ψ : Ket ι) : braket φ (-ψ) = -braket φ ψ := by simp [braket_def]

theorem braket_sub_left (φ χ ψ : Ket ι) : braket (φ - χ) ψ = braket φ ψ - braket χ ψ := by
  simp only [sub_eq_add_neg, braket_add_left, braket_neg_left]

theorem braket_sub_right (φ χ ψ : Ket ι) : braket φ (χ - ψ) = braket φ χ - braket φ ψ := by
  simp only [sub_eq_add_neg, braket_add_right, braket_neg_right]

theorem braket_smul_left (c : ℂ) (φ ψ : Ket ι) : braket (c • φ) ψ = star c * braket φ ψ := by
  simp [braket_def, mul_sum, mul_assoc]

theorem braket_smul_right (c : ℂ) (φ ψ : Ket ι) : braket φ (c • ψ) = c * braket φ ψ := by
  simp [braket_def, mul_sum, mul_left_comm]

theorem braket_sum_right (φ : Ket ι) (s : Finset α) (ψ : α → Ket ι) :
    braket φ (∑ a ∈ s, ψ a) = ∑ a ∈ s, braket φ (ψ a) := by
  simp only [braket_def, Finset.sum_apply, mul_sum]; exact sum_comm

theorem braket_sum_left (s : Finset α) (φ : α → Ket ι) (ψ : Ket ι) :
    braket (∑ a ∈ s, φ a) ψ = ∑ a ∈ s, braket (φ a) ψ := by
  rw [← star_braket, braket_sum_right, star_sum]; simp only [star_braket]

@[simp] theorem braket_ket_left [DecidableEq ι] (i : ι) (ψ : Ket ι) : braket (ket i) ψ = ψ i := by
  rw [braket_def, sum_eq_single i (fun j _ h => by simp [ket_of_ne h]) (by simp)]; simp

@[simp] theorem braket_ket_right [DecidableEq ι] (ψ : Ket ι) (i : ι) : braket ψ (ket i) = star (ψ i) := by
  rw [← star_braket, braket_ket_left]

theorem braket_tensor (φ φ' : Ket ι) (ψ ψ' : Ket κ) :
    braket (tensor φ ψ) (tensor φ' ψ') = braket φ φ' * braket ψ ψ' := by
  simp only [braket_def, Fintype.sum_prod_type, sum_mul_sum, tensor_apply, star_mul']
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The Cauchy–Schwarz inequality. -/
theorem norm_braket_le (φ ψ : Ket ι) : ‖braket φ ψ‖ ≤ ‖φ‖₂ * ‖ψ‖₂ := by
  rw [norm₂_eq_norm, norm₂_eq_norm, braket_eq_inner]
  exact norm_inner_le_norm _ _

theorem re_braket_le (φ ψ : Ket ι) : (braket φ ψ).re ≤ ‖φ‖₂ * ‖ψ‖₂ :=
  (Complex.re_le_norm _).trans (norm_braket_le φ ψ)

theorem normSq_add (φ ψ : Ket ι) : normSq (φ + ψ) = normSq φ + 2 * (braket φ ψ).re + normSq ψ := by
  simp only [normSq_eq_re, braket_add_left, braket_add_right, Complex.add_re, re_braket_comm ψ φ]; ring

theorem normSq_sub (φ ψ : Ket ι) : normSq (φ - ψ) = normSq φ - 2 * (braket φ ψ).re + normSq ψ := by
  rw [sub_eq_add_neg, normSq_add, braket_neg_right, normSq_neg, Complex.neg_re]; ring

/-- Pythagoras' theorem. -/
theorem normSq_sum_of_orthogonal (s : Finset α) (ψ : α → Ket ι)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → braket (ψ a) (ψ b) = 0) : normSq (∑ a ∈ s, ψ a) = ∑ a ∈ s, normSq (ψ a) := by
  simp only [normSq_eq_re]
  rw [braket_sum_left, Complex.re_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [braket_sum_right, sum_eq_single_of_mem a ha fun b hb hab => h a ha b hb hab.symm]

/-! ## States -/

theorem IsState.normSq_eq {ψ : Ket ι} (h : IsState ψ) : normSq ψ = 1 := h

theorem IsState.norm₂_eq {ψ : Ket ι} (h : IsState ψ) : ‖ψ‖₂ = 1 := by rw [norm₂_eq_sqrt, h.normSq_eq, Real.sqrt_one]

theorem isState_iff_norm₂ {ψ : Ket ι} : IsState ψ ↔ ‖ψ‖₂ = 1 :=
  ⟨IsState.norm₂_eq, fun h => by rw [IsState, ← norm₂_sq, h, one_pow]⟩

theorem IsState.braket_self {ψ : Ket ι} (h : IsState ψ) : braket ψ ψ = 1 := by
  rw [Quantum.braket_self, h.normSq_eq, Complex.ofReal_one]

theorem IsState.nonempty {ψ : Ket ι} (h : IsState ψ) : Nonempty ι := by
  by_contra hι
  have := not_nonempty_iff.1 hι
  simp [IsState, normSq] at h

theorem isState_ket [DecidableEq ι] (i : ι) : IsState (ket i) := normSq_ket i

theorem IsState.tensor {φ : Ket ι} {ψ : Ket κ} (hφ : IsState φ) (hψ : IsState ψ) : IsState (tensor φ ψ) := by
  rw [IsState, normSq_tensor, hφ.normSq_eq, hψ.normSq_eq, one_mul]

theorem norm_uniformKet_sq (i : ι) : ‖uniformKet ι i‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  rw [uniformKet, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem isState_uniformKet [Nonempty ι] : IsState (uniformKet ι) := by
  simp [IsState, normSq, norm_uniformKet_sq]

/-! ## Born's rule -/

theorem outcomeProb_eq (ψ : Ket ι) (E : ι → Prop) [DecidablePred E] :
    outcomeProb ψ E = ∑ i, if E i then ‖ψ i‖ ^ 2 else 0 := sum_congr rfl fun _ _ => by congr

theorem outcomeProb_congr (ψ : Ket ι) {E F : ι → Prop} (h : ∀ i, ψ i ≠ 0 → (E i ↔ F i)) :
    outcomeProb ψ E = outcomeProb ψ F := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : ψ i = 0
  · simp [hi]
  · by_cases hE : E i
    · rw [ite_eq_left hE, ite_eq_left ((h i hi).1 hE)]
    · rw [ite_eq_right hE, ite_eq_right (mt (h i hi).2 hE)]

theorem outcomeProb_mono (ψ : Ket ι) {E F : ι → Prop} (h : ∀ i, E i → F i) : outcomeProb ψ E ≤ outcomeProb ψ F := by
  refine sum_le_sum fun i _ => ?_
  by_cases hE : E i
  · rw [ite_eq_left hE, ite_eq_left (h i hE)]
  · rw [ite_eq_right hE]; split_ifs <;> positivity

@[simp] theorem outcomeProb_true (ψ : Ket ι) : outcomeProb ψ (fun _ => True) = normSq ψ := by simp [outcomeProb, normSq]

@[simp] theorem outcomeProb_false (ψ : Ket ι) : outcomeProb ψ (fun _ => False) = 0 := by simp [outcomeProb]

theorem outcomeProb_nonneg (ψ : Ket ι) (E : ι → Prop) : 0 ≤ outcomeProb ψ E :=
  (outcomeProb_false ψ).ge.trans (outcomeProb_mono ψ fun _ => False.elim)

theorem outcomeProb_le_normSq (ψ : Ket ι) (E : ι → Prop) : outcomeProb ψ E ≤ normSq ψ :=
  (outcomeProb_mono ψ fun _ _ => trivial).trans (outcomeProb_true ψ).le

theorem IsState.outcomeProb_le_one {ψ : Ket ι} (h : IsState ψ) (E : ι → Prop) : outcomeProb ψ E ≤ 1 :=
  (outcomeProb_le_normSq ψ E).trans h.normSq_eq.le

theorem outcomeProb_or_add_and (ψ : Ket ι) (E F : ι → Prop) :
    outcomeProb ψ (fun i => E i ∨ F i) + outcomeProb ψ (fun i => E i ∧ F i) = outcomeProb ψ E + outcomeProb ψ F := by
  simp only [outcomeProb, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases hE : E i <;> by_cases hF : F i <;> simp [hE, hF]

theorem outcomeProb_or_le (ψ : Ket ι) (E F : ι → Prop) :
    outcomeProb ψ (fun i => E i ∨ F i) ≤ outcomeProb ψ E + outcomeProb ψ F :=
  (le_add_of_nonneg_right (outcomeProb_nonneg ψ _)).trans (outcomeProb_or_add_and ψ E F).le

theorem outcomeProb_add_not (ψ : Ket ι) (E : ι → Prop) : outcomeProb ψ E + outcomeProb ψ (fun i => ¬E i) = normSq ψ := by
  simp [← outcomeProb_or_add_and, em]

theorem IsState.outcomeProb_not {ψ : Ket ι} (h : IsState ψ) (E : ι → Prop) :
    outcomeProb ψ (fun i => ¬E i) = 1 - outcomeProb ψ E := by
  rw [← h.normSq_eq, ← outcomeProb_add_not ψ E]; ring

/-- The probability of an event that depends on `f` is the sum over the values of `f`. -/
theorem outcomeProb_comp [Fintype α] (ψ : Ket ι) (f : ι → α) (E : α → Prop) [DecidablePred E] :
    outcomeProb ψ (fun i => E (f i)) = ∑ a, if E a then outcomeProb ψ (fun i => f i = a) else 0 := by
  classical
  simp only [outcomeProb_eq]
  rw [← sum_filter (s := (univ : Finset α)), sum_comm]
  simp

theorem sum_outcomeProb [Fintype α] (ψ : Ket ι) (f : ι → α) : ∑ a, outcomeProb ψ (fun i => f i = a) = normSq ψ := by
  simpa using (outcomeProb_comp ψ f fun _ => True).symm

theorem outcomeProb_single (ψ : Ket ι) (i : ι) : outcomeProb ψ (· = i) = ‖ψ i‖ ^ 2 := by
  classical simp [outcomeProb_eq]

theorem outcomeProb_ket [DecidableEq ι] (i : ι) (E : ι → Prop) [Decidable (E i)] :
    outcomeProb (ket i) E = if E i then 1 else 0 := by
  rw [outcomeProb, sum_eq_single i (fun j _ h => by simp [ket_of_ne h]) (by simp)]; simp

theorem outcomeProb_smul (c : ℂ) (ψ : Ket ι) (E : ι → Prop) : outcomeProb (c • ψ) E = ‖c‖ ^ 2 * outcomeProb ψ E := by
  simp [outcomeProb, mul_pow, mul_sum]

theorem outcomeProb_comp_equiv (ψ : Ket ι) (E : ι → Prop) (e : κ ≃ ι) :
    outcomeProb (ψ ∘ e) (fun k => E (e k)) = outcomeProb ψ E := by
  classical exact e.sum_comp fun i => if E i then ‖ψ i‖ ^ 2 else 0

theorem outcomeProb_eq_sum_fst (ψ : Ket (ι × κ)) (E : ι × κ → Prop) :
    outcomeProb ψ E = ∑ i, outcomeProb (fun k => ψ (i, k)) fun k => E (i, k) := Fintype.sum_prod_type _

theorem outcomeProb_eq_sum_snd (ψ : Ket (ι × κ)) (E : ι × κ → Prop) :
    outcomeProb ψ E = ∑ k, outcomeProb (fun i => ψ (i, k)) fun i => E (i, k) := (Fintype.sum_prod_type _).trans sum_comm

/-- The two halves of a product state give independent outcomes. -/
theorem outcomeProb_tensor (φ : Ket ι) (ψ : Ket κ) (E : ι → Prop) (F : κ → Prop) :
    outcomeProb (tensor φ ψ) (fun p => E p.1 ∧ F p.2) = outcomeProb φ E * outcomeProb ψ F := by
  simp only [outcomeProb, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    by_cases hE : E i <;> by_cases hF : F k <;> simp [hE, hF, mul_pow]

theorem outcomeProb_uniformKet (E : ι → Prop) [DecidablePred E] :
    outcomeProb (uniformKet ι) E = (univ.filter E).card / Fintype.card ι := by
  rw [outcomeProb_eq, ← sum_filter]; simp [norm_uniformKet_sq, div_eq_mul_inv]

end Shared.Quantum
