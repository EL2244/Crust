import DegreeFalls.Regularity.Counting
import DegreeFalls.Regularity.Hilbert
import DegreeFalls.Statements

/-!
# The series and its recurrence

Each regular form divides the Hilbert series by `1 + z²`, or by `1 + xy` if it is bilinear. This gives the series (1.1).
Its coefficients satisfy the recurrences of Section 7.2. The paper finds these by differentiating; here they are proved
by induction on the number of forms, for quadratic and bilinear forms at once.
-/

namespace DegreeFalls
noncomputable section
open Finset

section Recurrence
variable {Γ : Type} [AddCommGroup Γ] {deg : Γ →+ ℤ} {x e d : Γ} {m M : ℕ} {h h' : Γ → ℤ}

/-- The coefficients `h` of `(1 + x)ᵐ / (1 + e)ᴹ`, times any series without `x`, make this expression zero. Monomials
are written additively, and `deg` is the exponent of the variable `x`. -/
def recurrence (deg : Γ →+ ℤ) (x e : Γ) (m M : ℕ) (h : Γ → ℤ) (d : Γ) : ℤ :=
  deg d * h d - (m - deg d + 1) * h (d - x) + (deg e * M + deg d - deg e) * h (d - e) +
    (deg e * M - m + deg d - deg e - 1) * h (d - e - x)

theorem recurrence_zero (binomial : ∀ d, deg d * h d = (m - deg d + 1) * h (d - x)) :
    recurrence deg x e m 0 h d = 0 := by
  have lower := binomial (d - e)
  rw [map_sub] at lower
  rw [recurrence, Nat.cast_zero]
  linear_combination binomial d + lower

/-- Dividing the series by `1 + e` raises `M` by one. -/
theorem recurrence_succ (hx : deg x = 1) (he : 0 < deg e) {T : Set Γ} (hT : ∀ d ∈ T, d - x ∈ T ∧ d - e ∈ T)
    (negative : ∀ d, deg d < 0 → h' d = 0) (divide : ∀ d ∈ T, h d = h' d + h' (d - e))
    (before : ∀ d ∈ T, recurrence deg x e m M h d = 0) (hd : d ∈ T) : recurrence deg x e m (M + 1) h' d = 0 := by
  obtain ⟨N, lt⟩ := exists_nat_gt (deg d)
  induction N generalizing d with
  | zero =>
    rw [recurrence, negative d lt, negative (d - x), negative (d - e), negative (d - e - x)]
    · ring
    all_goals simp only [map_sub]; omega
  | succ N ih =>
    have lower := ih (hT d hd).2 (by rw [map_sub]; omega)
    have before := before d hd
    simp only [recurrence, divide d hd, divide _ (hT d hd).1, divide _ (hT d hd).2,
      divide _ (hT _ (hT d hd).2).1, map_sub, sub_right_comm _ x e, Nat.cast_succ] at before lower ⊢
    linear_combination before - lower

/-- For nonnegative coefficients, dropping the small terms of the recurrence leaves an inequality. -/
theorem le_of_recurrence (hx : deg x = 1) (many : m ≤ deg e * M) (negative : ∀ d, deg d < 0 → h d = 0)
    (zero : recurrence deg x e m M h d = 0) (h₁ : 0 ≤ h (d - x)) (h₂ : 0 ≤ h (d - e)) (h₃ : 0 ≤ h (d - e - x)) :
    deg d * h d + deg e * M * h (d - e) ≤ m * h (d - x) := by
  have weighted {d} (nonneg : 0 ≤ h d) : 0 ≤ deg d * h d :=
    (le_or_gt 0 (deg d)).elim (mul_nonneg · nonneg) fun lt => by rw [negative d lt, mul_zero]
  have w₁ := weighted h₁
  have w₂ := weighted h₂
  have w₃ := weighted h₃
  simp only [map_sub, hx, recurrence] at w₁ w₂ w₃ zero
  linarith [mul_le_mul_of_nonneg_right many h₃]

end Recurrence

/-- A sequence, continued by zeros to the negative integers. -/
def padded (h : ℕ → ℤ) (d : ℤ) : ℤ := if 0 ≤ d then h d.toNat else 0

theorem padded_of_eq (h : ℕ → ℤ) {d : ℤ} (i : ℕ) (eq : d = i) : padded h d = h i := by simp [padded, eq]

theorem padded_of_neg (h : ℕ → ℤ) {d : ℤ} (lt : d < 0) : padded h d = 0 := ite_eq_right lt.not_ge

private theorem padded_choose (m : ℕ) (d : ℤ) :
    d * padded (m.choose ·) d = (m - d + 1) * padded (m.choose ·) (d - 1) := by
  obtain lt | rfl | pos := lt_trichotomy d 0
  · rw [padded_of_neg _ lt, padded_of_neg _ (by omega), mul_zero, mul_zero]
  · simp [padded]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, d = i + 1 := ⟨(d - 1).toNat, by omega⟩
  rw [padded_of_eq _ (i + 1) (by omega), padded_of_eq _ i (by omega)]
  obtain le | lt := le_or_gt i m
  · have := congrArg (Nat.cast (R := ℤ)) (m.choose_succ_right_eq i)
    push_cast [Nat.cast_sub le] at this
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt lt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt lt)]

/-! ## Quadratic forms -/

variable {M m n : ℕ}

theorem predicted_no_forms (n d : ℕ) : predicted 0 n d = n.choose d := by
  rw [← Polynomial.coeff_one_add_X_pow, ← Polynomial.coeff_coe]
  simp [predicted]

open PowerSeries in
/-- The denominator of the series is invertible, so `Ring.inverse` has its proper meaning. -/
theorem isUnit_one_add_X_sq : IsUnit (1 + X ^ 2 : ℤ⟦X⟧) := isUnit_iff_constantCoeff.2 (by simp)

open PowerSeries in
theorem predicted_eq_add (M n d : ℕ) :
    predicted M n d = predicted (M + 1) n d + if 2 ≤ d then predicted (M + 1) n (d - 2) else 0 := by
  simp only [predicted, ← coeff_mul_X_pow', ← map_add]
  congr 1
  linear_combination -(1 + X) ^ n * Ring.inverse (1 + X ^ 2 : ℤ⟦X⟧) ^ M * Ring.inverse_mul_cancel _ isUnit_one_add_X_sq

theorem predicted_of_lt_two (M n : ℕ) {d : ℕ} (lt : d < 2) : predicted M n d = n.choose d := by
  induction M with
  | zero => exact predicted_no_forms n d
  | succ M ih => rwa [predicted_eq_add, ite_eq_right lt.not_ge, add_zero] at ih

theorem recurrence_predicted (M n : ℕ) (d : ℤ) : recurrence (.id ℤ) 1 2 n M (padded (predicted M n)) d = 0 := by
  induction M generalizing d with
  | zero => exact recurrence_zero (funext (predicted_no_forms n) ▸ padded_choose n)
  | succ M ih =>
    refine recurrence_succ rfl two_pos (T := Set.univ) (by simp) (fun _ => padded_of_neg _) (fun d _ => ?_)
      (fun d _ => ih d) trivial
    obtain lt | le := lt_or_ge d 0
    · rw [padded_of_neg _ lt, padded_of_neg _ lt, padded_of_neg _ (by omega), add_zero]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le le
    rw [padded_of_eq _ i rfl, padded_of_eq _ i rfl, predicted_eq_add]
    split_ifs
    · rw [padded_of_eq _ (i - 2) (by omega)]
    · rw [padded_of_neg _ (by omega)]

/-- While the coefficients are nonnegative, `i hᵢ ≤ n hᵢ₋₁ - 2M hᵢ₋₂`. -/
theorem predicted_step (many : n ≤ 2 * M) {i : ℕ} (nonneg : ∀ j ≤ i + 1, 0 ≤ predicted M n j) :
    (i + 2) * predicted M n (i + 2) + 2 * M * predicted M n i ≤ n * predicted M n (i + 1) := by
  have nonneg {d : ℤ} (le : d ≤ i + 1) : 0 ≤ padded (predicted M n) d := by
    rw [padded]
    split_ifs
    exacts [nonneg _ (by omega), le_rfl]
  have := le_of_recurrence (deg := .id ℤ) (x := 1) (e := 2) (h := padded (predicted M n)) rfl
    (by rw [AddMonoidHom.id_apply]; omega) (fun _ => padded_of_neg _) (recurrence_predicted M n (i + 2))
    (nonneg (by omega)) (nonneg (by omega)) (nonneg (by omega))
  rwa [padded_of_eq _ (i + 2) (by omega), padded_of_eq _ i (by omega), padded_of_eq _ (i + 1) (by omega)] at this

/-- Before the last nonnegative coefficient they are all positive, because a zero would propagate down to `h₀ = 1`. -/
theorem predicted_pos (hM : 0 < M) (many : n ≤ 2 * M) {i : ℕ} (nonneg : ∀ j ≤ i + 1, 0 ≤ predicted M n j) :
    0 < predicted M n i := by
  induction i with
  | zero => simp [predicted_of_lt_two]
  | succ i ih =>
    have earlier (j) (hj : j ≤ i + 1) := nonneg j (by omega)
    have before := ih earlier
    have after := nonneg (i + 2) le_rfl
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (predicted_step many earlier)) (Int.natCast_nonneg n)

/-- **Equation (1.1).** -/
theorem series_counts_monomials : SeriesCountsMonomials := by
  intro n M D f reg
  suffices ∀ S, Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form S →
      ∀ d ≤ D, hilbert (fun _ => 1) (⊥ ⊔ idealOf f.form S) {d} = predicted #S n d by
    have := this univ (Quadratics.regularUpTo_iff.1 reg) D le_rfl
    have ideal : ⊥ ⊔ idealOf f.form univ = Ideal.span (Set.range f.form) := by simp [idealOf]
    have monomials : piece 𝔽₂ (fun _ : Fin n => 1) {D} = Λ.supported 𝔽₂ {s | #s = D} := by simp [piece]
    rwa [ideal, hilbert, monomials, card_univ, Fintype.card_fin] at this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ d _
    rw [idealOf_empty, sup_idem, hilbert_bot _ _ (univ.powersetCard d) (by simp)]
    simp [predicted_no_forms]
  | insert j S hj ih =>
    intro reg d hd
    obtain ⟨reg, last⟩ := (regular_insert f.graded (isLowerSet_Iic D) hj).1 reg
    rw [card_insert_of_notMem hj, idealOf_insert, ← sup_assoc]
    induction d using Nat.strong_induction_on with | _ d lower
    have before := ih reg d hd
    rw [last.hilbert_eq (f.graded.sup_idealOf S).ideal (f.graded.form j) (f.graded.mul_self j)
      (Set.singleton_subset_iff.2 hd), predicted_eq_add] at before
    split_ifs at before with two
    · rw [show shift {d} 2 = {d - 2} by ext; simp only [mem_shift, Set.mem_singleton_iff]; omega] at before
      have := lower (d - 2) (by omega) (by omega)
      omega
    · rw [hilbert_of_forall_notMem (T := shift {d} 2) fun i (_ : i + 2 = d) => by omega] at before
      omega

theorem Quadratics.RegularUpTo.predicted_nonneg {f : Quadratics M n} {D d : ℕ} (reg : f.RegularUpTo D) (le : d ≤ D) :
    0 ≤ predicted M n d := by
  rw [← series_counts_monomials n M d f
    (Quadratics.regularUpTo_iff.2 ((Quadratics.regularUpTo_iff.1 reg).mono (Set.Iic_subset_Iic.2 le)))]
  exact Int.natCast_nonneg _

/-- If no coefficient is negative, then none exceeds that of `(1 + z)ⁿ`. -/
private theorem predicted_le_choose (nonneg : ∀ d, 0 ≤ predicted M n d) (d : ℕ) : predicted M n d ≤ n.choose d := by
  induction M with
  | zero => exact (predicted_no_forms n d).le
  | succ M ih =>
    have le (d : ℕ) : predicted (M + 1) n d ≤ predicted M n d :=
      (le_add_of_nonneg_right (ite_nonneg (nonneg _) le_rfl)).trans (predicted_eq_add M n d).ge
    exact (le d).trans (ih fun d => (nonneg d).trans (le d))

open PowerSeries in
/-- **Regularity is bound to break down.** Without a negative coefficient the series would be a polynomial, but it has a
pole at `z = i`. -/
theorem regularity_breaks_down : RegularityBreaksDown := by
  refine fun n M hM => ⟨?_, fun d negative f reg => (reg.predicted_nonneg le_rfl).not_gt negative⟩
  by_contra! nonneg
  let series : ℤ⟦X⟧ := (1 + X) ^ n * Ring.inverse (1 + X ^ 2) ^ M
  have polynomial : (trunc (n + 1) series : ℤ⟦X⟧) = series := PowerSeries.ext fun d => by
    rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left_iff, not_lt]
    exact fun high => (nonneg d).antisymm (by simpa [Nat.choose_eq_zero_of_lt high] using predicted_le_choose nonneg d)
  have product : (1 + .X) ^ n = trunc (n + 1) series * (1 + .X ^ 2) ^ M := Polynomial.coe_injective ℤ <| by
    simp [polynomial, series, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ isUnit_one_add_X_sq]
  have zero : (1 + Complex.I) ^ n = 0 := by simpa [hM.ne'] using congrArg (Polynomial.aeval Complex.I) product
  simpa using congrArg Complex.re (eq_zero_of_pow_eq_zero zero)

/-! ## Bilinear forms -/

/-- Up to `(a, b)`, the numbers `h` satisfy `i hᵢⱼ ≤ m hᵢ₋₁,ⱼ - M hᵢ₋₁,ⱼ₋₁`. -/
def Descends (M m a b : ℕ) (h : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < a, (i + 1) * h (i + 1) 0 ≤ m * h i 0 ∧ ∀ j < b, (i + 1) * h (i + 1) (j + 1) + M * h i j ≤ m * h i (j + 1)

variable {a b : ℕ}

/-- Up to `(a, b)`, the numbers `H S` are the coefficients of `(1 + x)ᵐ (1 + y)ⁿ`, divided by `1 + xy` once for each
member of `S`. -/
private structure IsBilinearSeries (m n a b : ℕ) (H : Finset (Fin M) → ℤ → ℤ → ℕ) : Prop where
  negative : ∀ S i j, i < 0 ∨ j < 0 → H S i j = 0
  empty : ∀ i j : ℕ, H ∅ i j = m.choose i * n.choose j
  divide : ∀ l S, l ∉ S → ∀ i j : ℤ, i ≤ a → j ≤ b → H S i j = H (insert l S) i j + H (insert l S) (i - 1) (j - 1)

variable {H : Finset (Fin M) → ℤ → ℤ → ℕ}

private theorem IsBilinearSeries.symm (h : IsBilinearSeries m n a b H) :
    IsBilinearSeries n m b a fun S j i => H S i j :=
  ⟨fun S j i neg => h.negative S i j neg.symm, fun j i => (h.empty i j).trans (mul_comm _ _),
    fun l S hl j i hj hi => h.divide l S hl i j hi hj⟩

private theorem IsBilinearSeries.recurrence_eq (h : IsBilinearSeries m n a b H) (S : Finset (Fin M)) :
    ∀ d ∈ {d : ℤ × ℤ | d.1 ≤ a ∧ d.2 ≤ b}, recurrence (.fst ℤ ℤ) (1, 0) (1, 1) m #S (fun d => H S d.1 d.2) d = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have product (i j : ℤ) : H ∅ i j = padded (m.choose ·) i * padded (n.choose ·) j := by
      by_cases neg : i < 0 ∨ j < 0
      · rw [h.negative _ _ _ neg]
        rcases neg with lt | lt <;> simp [padded_of_neg _ lt]
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      rw [h.empty, padded_of_eq _ i rfl, padded_of_eq _ j rfl, Nat.cast_mul]
    refine fun _ _ => recurrence_zero fun ⟨i, j⟩ => ?_
    change i * H ∅ i j = (m - i + 1) * H ∅ (i - 1) (j - 0)
    rw [sub_zero, product, product]
    linear_combination padded (n.choose ·) j * padded_choose m i
  | insert l S hl ih =>
    intro d hd
    rw [card_insert_of_notMem hl]
    refine recurrence_succ (before := ih) rfl Int.one_pos (fun d => ?_) (fun d lt => ?_) (fun d hd => ?_) hd
    · simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
      omega
    · exact Nat.cast_eq_zero.2 (h.negative _ d.1 d.2 (.inl lt))
    · exact (congrArg _ (h.divide l S hl d.1 d.2 hd.1 hd.2)).trans (Nat.cast_add _ _)

private theorem IsBilinearSeries.descends (h : IsBilinearSeries m n a b H) (many : m ≤ M) :
    Descends M m a b fun i j => H univ i j := by
  have step (i j : ℤ) (hi : i ≤ a) (hj : j ≤ b) :
      i * H univ i j + M * H univ (i - 1) (j - 1) ≤ m * H univ (i - 1) j := by
    simpa using le_of_recurrence (zero := h.recurrence_eq univ (i, j) ⟨hi, hj⟩) rfl (by simpa using many)
      (fun d lt => Nat.cast_eq_zero.2 (h.negative _ d.1 d.2 (.inl lt)))
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine fun i hi => ⟨Nat.cast_le (α := ℤ).1 ?_, fun j hj => Nat.cast_le (α := ℤ).1 ?_⟩
  · simpa [h.negative] using step (i + 1) 0 (by omega) (by omega)
  · simpa using step (i + 1) (j + 1) (by omega) (by omega)

private theorem hilbert_bot_bidegree (i j : ℕ) :
    hilbert bidegree (⊥ : Ideal (Λ 𝔽₂ (Fin m ⊕ Fin n))) {d | d.1 = i ∧ d.2 = j} = m.choose i * n.choose j := by
  rw [hilbert_bot _ _ ((univ.powersetCard i ×ˢ univ.powersetCard j).map sumEquiv.toEquiv.symm.toEmbedding)] <;> simp

private theorem isBilinearSeries {f : Bilinears M m n} (reg : f.RegularUpTo a b) :
    IsBilinearSeries m n a b fun S i j => hilbert bidegree (⊥ ⊔ idealOf f.form S) {d | d.1 = i ∧ d.2 = j} where
  negative S i j neg := hilbert_of_forall_notMem fun _ ⟨_, _⟩ => by omega
  empty i j := by simp only [idealOf_empty, sup_idem, Nat.cast_inj, hilbert_bot_bidegree]
  divide l S hl i j hi hj := by
    have down := isLowerSet_Iic (a, b)
    have reg := (Bilinears.regularUpTo_iff.1 reg).subset f.graded down (subset_univ (insert l S))
    have sub : {d : ℕ × ℕ | d.1 = i ∧ d.2 = j} ⊆ Set.Iic (a, b) :=
      fun d ⟨_, _⟩ => ⟨show d.1 ≤ a by omega, show d.2 ≤ b by omega⟩
    have lower : shift {d : ℕ × ℕ | d.1 = i ∧ d.2 = j} (1, 1) = {d | d.1 = i - 1 ∧ d.2 = j - 1} := by
      ext d
      simp only [mem_shift, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
      omega
    rw [idealOf_insert, ← sup_assoc, ← lower]
    exact ((regular_insert f.graded down hl).1 reg).2.hilbert_eq (f.graded.sup_idealOf S).ideal (f.graded.form l)
      (f.graded.mul_self l) sub

/-- The Hilbert function of regular bilinear forms descends in both directions. -/
theorem Bilinears.RegularUpTo.exists_descends {f : Bilinears M m n} (reg : f.RegularUpTo a b) (hm : m ≤ M)
    (hn : n ≤ M) : ∃ h : ℕ → ℕ → ℕ, h 0 0 = 1 ∧ Descends M m a b h ∧ Descends M n b a fun j i => h i j := by
  obtain ⟨H, h⟩ : ∃ H : Finset (Fin M) → ℤ → ℤ → ℕ, IsBilinearSeries m n a b H := ⟨_, isBilinearSeries reg⟩
  have one (S : Finset (Fin M)) : H S 0 0 = 1 := by
    induction S using Finset.induction_on with
    | empty => simpa using h.empty 0 0
    | insert l S hl ih => rwa [h.divide l S hl 0 0 (by omega) (by omega), h.negative _ (0 - 1) _ (by omega)] at ih
  exact ⟨fun i j => H univ i j, one univ, h.descends hm, h.symm.descends hn⟩

end
end DegreeFalls
