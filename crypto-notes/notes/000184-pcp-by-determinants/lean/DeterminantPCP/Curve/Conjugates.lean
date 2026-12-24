import DeterminantPCP.Curve.Growth

/-!
# A test for conjugates

A point is found from the images of a few torsion points. These are packed into one series `θ`, and whether another series is
a conjugate of `θ` is decided by linear relations among finitely many coefficients (end of Section A.4).
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset

variable {k : Type} [Field k] {ℓ n D : ℕ}

/-- Three reciprocals, packed into one series. -/
def theta (x : Fin 3 → k⟦X⟧) : k⟦X⟧ := Ring.inverse (x 0) + t * Ring.inverse (x 1) + t ^ 2 * Ring.inverse (x 2)

/-- The coefficients of a product of linear factors are forms, if the roots are. -/
theorem IsForm.coeff_prod {ι κ : Type} {w m : ℕ} (s : Finset κ) {f : κ → (ι → k⟦X⟧) → k⟦X⟧} (h : ∀ a, IsForm w m (f a))
    (j : ℕ) : IsForm w (m * #s) fun y => (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a y))).coeff j := by
  induction s using Finset.cons_induction generalizing j with
  | empty =>
    simp only [prod_empty, Polynomial.coeff_one]
    split_ifs
    exacts [.const .one, .const .zero]
  | cons a s _ ih =>
    have product (j) := (((h a).mul (ih j)).smul (-1)).mono (m' := m * (#s + 1)) (by rw [Nat.mul_succ]; omega)
    simp only [prod_cons, card_cons]
    obtain _ | j := j
    · simpa using product 0
    · simp only [Polynomial.coeff_X_sub_C_mul]
      simpa only [sub_eq_add_neg, neg_smul, one_smul] using
        ((ih j).mono (Nat.mul_le_mul_left m (Nat.le_succ _))).add (product (j + 1))

variable [CharP k 2] [Admissible ℓ] {x x' : Fin 3 → k⟦X⟧}

/-- The series `θ` determines the three torsion points. -/
theorem theta_injective (hx : ∀ i, x i ∈ torsion k ℓ n) (hx' : ∀ i, x' i ∈ torsion k ℓ n) (same : theta x = theta x') :
    x = x' := by
  have value {v : k⟦X⟧} (hv : v ∈ torsion k ℓ n) : constantCoeff (Ring.inverse v) = (constantCoeff v)⁻¹ := by
    obtain rfl | ne := eq_or_ne v 0
    · simp
    · exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_of_mem_torsion hv ne), map_one])
  have step (i) {a a' : k⟦X⟧} (h : Ring.inverse (x i) + t * a = Ring.inverse (x' i) + t * a') : x i = x' i ∧ a = a' := by
    have first : x i = x' i := constantCoeff_injOn_fiber (hx i) (hx' i) <| inv_injective <| by
      simpa [value (hx i), value (hx' i)] using congrArg constantCoeff h
    rw [first, add_right_inj] at h
    exact ⟨first, mul_left_cancel₀ X_ne_zero h⟩
  obtain ⟨first, rest⟩ := step 0 (a := Ring.inverse (x 1) + t * Ring.inverse (x 2))
    (a' := Ring.inverse (x' 1) + t * Ring.inverse (x' 2)) (by unfold theta at same; linear_combination same)
  obtain ⟨second, rest⟩ := step 1 rest
  obtain ⟨third, -⟩ := step 2 (a := 0) (a' := 0) (by rw [rest])
  funext i
  fin_cases i
  exacts [first, second, third]

theorem exists_form_theta (hx : ∀ i, x i ∈ torsion k ℓ n) : ∃ f, IsForm (ℓ - 1) (3 * (ℓ - 1)) f ∧
    ∀ σ : Point k ℓ n, f (reciprocal k ℓ n ∘ σ.val) = theta fun i => σ • x i := by
  have := ell_bounds ℓ
  choose f hf value using fun i => exists_form_inverse (hx i)
  refine ⟨fun y => f 0 y + t * f 1 y + t * t * f 2 y,
    (((hf 0).mono (by omega)).add (((IsForm.const .var).mul (hf 1)).mono (by omega))).add
      (((IsForm.const (HasWeight.var.mul .var)).mul (hf 2)).mono (by omega)), fun σ => ?_⟩
  simp only [value, theta, pow_two]

variable [IsAlgClosed k]

/-- A relation that holds to a high order holds exactly, and then for all conjugates. -/
theorem relation_eq_zero (hD : Fintype.card (Point k ℓ n) ≤ D) (hx : ∀ i, x i ∈ torsion k ℓ n)
    (c : Fin (3 * D + 1) × Fin (D + 1) → k)
    (high : t ^ (6 * D * D + 1) ∣ ∑ p, c p • (t ^ p.1.val * theta x ^ p.2.val)) (σ : Point k ℓ n) :
    ∑ p, c p • (t ^ p.1.val * theta (fun i => σ • x i) ^ p.2.val) = 0 := by
  classical
  have := ell_bounds ℓ
  obtain ⟨f, hf, value⟩ := exists_form_theta hx
  have weight : IsForm (ℓ - 1) ((ℓ - 1) * (6 * D)) fun y => ∑ p, c p • (t ^ p.1.val * f y ^ p.2.val) :=
    .sum _ fun p => ((((IsForm.const .var).pow p.1.val).mul (hf.pow p.2.val)).smul _).mono <| by
      nlinarith [Nat.mul_le_mul_left (ℓ - 1) (Nat.le_of_lt_succ p.1.2), Nat.mul_le_mul_left (ℓ - 1) (Nat.le_of_lt_succ p.2.2)]
  have start : f (reciprocal k ℓ n) = theta x := by simpa using value 1
  rw [← value]
  refine (conjugate_eq_zero σ ⟨_, weight⟩).2 (by_contra fun nonzero => ?_)
  have few := (areBranches k ℓ n).zeros_le weight nonzero (fun τ => if τ = 1 then 6 * D * D + 1 else 0) fun τ => by
    split_ifs with one
    · simpa [one, start] using high
    · simp
  rw [sum_ite_eq', ite_eq_left (mem_univ _), mul_assoc (ℓ - 1)] at few
  have := (Nat.le_of_mul_le_mul_left few (by omega)).trans (Nat.mul_le_mul_left _ hD)
  omega

/-- The product of the `X - σ θ` is one of the relations. -/
theorem exists_relation (hD : Fintype.card (Point k ℓ n) ≤ D) (hx : ∀ i, x i ∈ torsion k ℓ n) :
    ∃ c : Fin (3 * D + 1) × Fin (D + 1) → k, ∀ z : k⟦X⟧,
      ∑ p, c p • (t ^ p.1.val * z ^ p.2.val) = ∏ σ : Point k ℓ n, (z - theta fun i => σ • x i) := by
  have := ell_bounds ℓ
  obtain ⟨f, hf, value⟩ := exists_form_theta hx
  let Q := ∏ σ : Point k ℓ n, (Polynomial.X - Polynomial.C (f (reciprocal k ℓ n ∘ σ.val)))
  choose p degree same using fun j => (areBranches k ℓ n).hasWeight_of_invariant
    (IsForm.coeff_prod univ (fun σ : Point k ℓ n => hf.rename σ.val) j) fun τ => congrArg (Polynomial.coeff · j) <|
      Equiv.prod_comp (Equiv.mulLeft τ) fun σ : Point k ℓ n =>
        Polynomial.X - Polynomial.C (f (reciprocal k ℓ n ∘ σ.val))
  have low (j) : (p j).natDegree < 3 * D + 1 := Nat.lt_succ_of_le <| Nat.le_of_mul_le_mul_left (c := ℓ - 1)
    ((degree j).trans ((Nat.mul_le_mul_left _ hD).trans_eq (by ring))) (by omega)
  have expand (j) : Q.coeff j = ∑ i : Fin (3 * D + 1), (p j).coeff i • t ^ i.val := by
    refine (same j).trans ?_
    conv_lhs => rw [(p j).as_sum_range' _ (low j), ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    rw [sum_range]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  have short : Q.natDegree < D + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simpa [Nat.lt_succ_iff] using hD
  refine ⟨fun q => (p q.2).coeff q.1, fun z => ?_⟩
  calc _ = Q.eval z := by
        rw [Polynomial.eval_eq_sum_range' short, sum_range, Fintype.sum_prod_type_right]
        simp only [expand, sum_mul, smul_mul_assoc]
    _ = _ := by simp [Q, Polynomial.eval_prod, value]

/-- **The test.** Some point sends `x` to `x'` exactly when the relations that hold to a high order for `θ` do so for `θ'`. -/
theorem conjugate_iff (hD : Fintype.card (Point k ℓ n) ≤ D) (hx : ∀ i, x i ∈ torsion k ℓ n)
    (hx' : ∀ i, x' i ∈ torsion k ℓ n) : (∃ σ : Point k ℓ n, ∀ i, σ • x i = x' i) ↔
      ∀ c : Fin (3 * D + 1) × Fin (D + 1) → k, t ^ (6 * D * D + 1) ∣ ∑ p, c p • (t ^ p.1.val * theta x ^ p.2.val) →
        t ^ (6 * D * D + 1) ∣ ∑ p, c p • (t ^ p.1.val * theta x' ^ p.2.val) := by
  refine ⟨fun ⟨σ, sends⟩ c high => ?_, fun keeps => ?_⟩
  · rw [← funext sends, relation_eq_zero hD hx c high σ]
    exact dvd_zero _
  · obtain ⟨c, product⟩ := exists_relation hD hx
    have root := relation_eq_zero hD hx' c (keeps c <| by
      rw [product, prod_eq_zero (mem_univ 1) (by simp)]
      exact dvd_zero _) 1
    simp only [one_smul, product] at root
    obtain ⟨σ, -, same⟩ := prod_eq_zero_iff.1 root
    exact ⟨σ, congrFun (theta_injective hx' (fun i => σ.smul_mem (hx i)) (sub_eq_zero.1 same)).symm⟩

variable (k ℓ) in
theorem card_point_le_pow (n : ℕ) : Fintype.card (Point k ℓ (n + 1)) ≤ (ℓ ^ 4) ^ (n + 1) := by
  have four : ℓ ^ 2 * ℓ ^ 2 = ℓ ^ 4 := by ring
  induction n with
  | zero =>
    rw [zero_add, pow_one, ← four]
    exact (card_point_one_le k ℓ).trans (Nat.mul_le_mul (ell_bounds ℓ).2.le ((Nat.sub_le ℓ 1).trans (ell_bounds ℓ).2.le))
  | succ n ih => exact (card_point_succ_le k ℓ n).trans (by rw [four, pow_succ]; exact Nat.mul_le_mul_right _ ih)

end DeterminantPCP.Curve
