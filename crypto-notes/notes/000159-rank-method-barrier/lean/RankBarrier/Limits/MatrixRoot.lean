import Shared.Algebra.MvPolynomial.Homogeneous

/-!
# Every form has a matrix root (Backelin, Herzog and Sanders)

For a form `Γ` of degree `D` that is nonzero in the field, there is a square matrix `Z` of linear forms with `Z^D = Γ · I`.
It is built one monomial at a time. If `ζ` is a primitive `D`-th root of unity, two matrices with `YX = ζXY` satisfy
`(X + Y)^D = X^D + Y^D`. We take for `X` the blocks `Z, ζZ, …, ζ^(D-1) Z` on the diagonal, and for `Y` the cyclic shift of
the blocks, weighted with the linear factors of the new monomial.
-/

namespace RankBarrier

open Finset

variable {L : Type} [Field L] {D : ℕ} {ζ : L}

/-! ## The binomial theorem at a root of unity -/

/-- The Gaussian binomial coefficient. -/
private def qChoose (q : L) : ℕ → ℕ → L
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qChoose q n k + q ^ (k + 1) * qChoose q n (k + 1)

private theorem qChoose_of_le (q : L) {n k : ℕ} (le : n ≤ k) : qChoose q n k = if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [qChoose]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qChoose, ih (by omega), ih (by omega), ite_eq_right (by omega : n ≠ k + 1)]
    simp

private theorem qChoose_succ_right (q : L) (n k : ℕ) :
    q ^ k * (1 - q ^ (k + 1)) * qChoose q n (k + 1) = (q ^ k - q ^ n) * qChoose q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qChoose]
  | succ n ih =>
    cases k with
    | zero =>
      have := ih 0
      simp only [qChoose] at this ⊢
      linear_combination q * this
    | succ k =>
      simp only [qChoose]
      linear_combination q ^ (k + 2) * ih (k + 1) + q * ih k

private theorem qChoose_eq_zero (root : IsPrimitiveRoot ζ D) {k : ℕ} (lt : k + 1 < D) : qChoose ζ D (k + 1) = 0 := by
  have step (k : ℕ) (lt : k + 1 < D) (zero : (ζ ^ k - 1) * qChoose ζ D k = 0) : qChoose ζ D (k + 1) = 0 := by
    have := qChoose_succ_right ζ D k
    rw [root.pow_eq_one, zero] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ (root.ne_zero (by omega)))
      (sub_ne_zero.2 (root.pow_ne_one_of_pos_of_lt k.succ_ne_zero lt).symm))
  induction k with
  | zero => exact step 0 lt (by simp)
  | succ k ih => exact step _ lt (by rw [ih (by omega), mul_zero])

section Algebra

variable {A : Type} [Ring A] [Algebra L A] {x y : A}

private theorem add_pow_eq_sum_qChoose (comm : y * x = ζ • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ range (n + 1), qChoose ζ n k • (x ^ k * y ^ (n - k)) := by
  have pass (k : ℕ) : y * x ^ k = ζ ^ k • (x ^ k * y) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih]; simp [mul_assoc, comm, smul_smul, pow_succ]
  induction n with
  | zero => simp [qChoose]
  | succ n ih =>
    have left : x * (x + y) ^ n = ∑ k ∈ range (n + 1), qChoose ζ n k • (x ^ (k + 1) * y ^ (n - k)) := by
      simp [ih, mul_sum, pow_succ', mul_assoc]
    have right : y * (x + y) ^ n = ∑ k ∈ range (n + 1 + 1), (ζ ^ k * qChoose ζ n k) • (x ^ k * y ^ (n + 1 - k)) := by
      rw [sum_range_succ, qChoose_of_le ζ n.le_succ, ite_eq_right (by omega), mul_zero, zero_smul, add_zero, ih, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_smul_comm, ← mul_assoc, pass, Nat.sub_add_comm (mem_range_succ_iff.1 hk), pow_succ', smul_mul_assoc,
        smul_smul, mul_assoc, mul_comm (ζ ^ k)]
    rw [pow_succ', add_mul, left, right, sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 1)]
    simp [qChoose, add_smul, sum_add_distrib, add_assoc]

/-- Elements that commute up to a primitive `D`-th root of unity satisfy `(x + y)^D = x^D + y^D`. -/
private theorem add_pow_of_primitiveRoot [NeZero D] (root : IsPrimitiveRoot ζ D) (comm : y * x = ζ • (x * y)) :
    (x + y) ^ D = x ^ D + y ^ D := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  rw [add_pow_eq_sum_qChoose comm, sum_range_succ, sum_range_succ', qChoose_of_le ζ le_rfl,
    sum_eq_zero fun k hk => by rw [qChoose_eq_zero root (Nat.succ_lt_succ (mem_range.1 hk)), zero_smul]]
  simp [qChoose, add_comm]

end Algebra

/-! ## Matrix roots -/

variable {h : ℕ}

/-- There is a nonempty square matrix `Z` of linear forms with `Z^D = Γ · I`. -/
def HasMatrixRoot (D : ℕ) (Γ : (Fin h → L) → L) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module L V), Nontrivial V ∧ FiniteDimensional L V ∧
    ∃ Z : (Fin h → L) →ₗ[L] Module.End L V, ∀ w u, (Z w ^ D) u = Γ w • u

/-- A product of `D` linear forms can be added to a form that has a root. -/
private theorem HasMatrixRoot.add_prod [NeZero D] (root : IsPrimitiveRoot ζ D) {Γ : (Fin h → L) → L}
    (hΓ : HasMatrixRoot D Γ) (ℓ : Fin D → (Fin h → L) →ₗ[L] L) : HasMatrixRoot D fun w => Γ w + ∏ i, ℓ i w := by
  obtain ⟨V, _, _, _, _, Z, power⟩ := hΓ
  obtain ⟨X, hX⟩ : ∃ X : (Fin h → L) →ₗ[L] Module.End L (Fin D → V), ∀ w u i, X w u i = ζ ^ i.1 • Z w (u i) :=
    ⟨⟨⟨fun w => .pi fun i => ζ ^ i.1 • Z w ∘ₗ .proj i, fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp⟩,
      fun c _ => LinearMap.ext fun _ => funext fun _ => by simp [smul_comm c]⟩, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin h → L) →ₗ[L] Module.End L (Fin D → V), ∀ w u i, Y w u i = ℓ i w • u (i + 1) :=
    ⟨⟨⟨fun w => .pi fun i => ℓ i w • .proj (i + 1), fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [add_smul]⟩,
      fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [mul_smul]⟩, fun _ _ _ => rfl⟩
  refine ⟨Fin D → V, _, _, inferInstance, inferInstance, X + Y, fun w u => funext fun i => ?_⟩
  have comm : Y w * X w = ζ • (X w * Y w) := LinearMap.ext fun u => funext fun i => by
    have : ζ ^ (i + 1).1 = ζ ^ (i.1 + 1) := by rw [pow_eq_pow_mod (i.1 + 1) root.pow_eq_one]; simp [Fin.val_add]
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, hX, hY, this, LinearMap.map_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  have powX (k : ℕ) : (X w ^ k) u i = (ζ ^ k) ^ i.1 • (Z w ^ k) (u i) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, hX, ih, LinearMap.map_smul, smul_smul, mul_pow]
  have powY (k : ℕ) : (Y w ^ k) u i = (∏ j ∈ range k, ℓ (i + .ofNat D j) w) • u (i + .ofNat D k) := by
    clear powX
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih, hY, smul_smul, prod_range_succ, add_assoc,
        show Fin.ofNat D k + 1 = .ofNat D (k + 1) from Fin.ext (by simp [Fin.val_add])]
  rw [LinearMap.add_apply, add_pow_of_primitiveRoot root comm, LinearMap.add_apply, Pi.add_apply, powX, powY, prod_range]
  have rotate : ∏ j, ℓ (i + j) w = ∏ j, ℓ j w := Equiv.prod_comp (Equiv.addLeft i) (ℓ · w)
  simp [root.pow_eq_one, power, add_smul, rotate]

/-- A term of degree `D` is a product of `D` linear forms. -/
private theorem exists_linear_factors [NeZero D] {s : Fin h →₀ ℕ} (degree : (s.sum fun _ e => e) = D) (c : L) :
    ∃ ℓ : Fin D → (Fin h → L) →ₗ[L] L, ∀ w, ∏ i, ℓ i w = c * ∏ j, w j ^ s j := by
  let e : Fin D ≃ Σ j, Fin (s j) := Fintype.equivOfCardEq (by simp [← degree, Finsupp.sum_fintype])
  refine ⟨fun i => (if i = 0 then c else 1) • .proj (e i).1, fun w => ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, prod_mul_distrib, e.prod_comp (w ·.1)]
  simp [Fintype.prod_sigma]

private theorem hasMatrixRoot_of_primitiveRoot [NeZero D] (root : IsPrimitiveRoot ζ D) {Γ : MvPolynomial (Fin h) L}
    (form : Γ.IsHomogeneous D) : HasMatrixRoot D (MvPolynomial.eval · Γ) := by
  have degree := MvPolynomial.isHomogeneous_iff.1 form
  simp only [MvPolynomial.eval_eq']
  generalize Γ.support = terms at degree
  induction terms using Finset.induction_on with
  | empty => exact ⟨L, _, inferInstance, inferInstance, inferInstance, 0, by simp [NeZero.ne D]⟩
  | insert s terms new ih =>
    rw [forall_mem_insert] at degree
    obtain ⟨ℓ, hℓ⟩ := exists_linear_factors degree.1 (Γ.coeff s)
    simpa only [sum_insert new, hℓ, add_comm] using (ih degree.2).add_prod root ℓ

/-! ## Back to the base field -/

variable {F : Type} [Field F]

/-- **Every form whose degree is nonzero in the field has a matrix root.** -/
theorem hasMatrixRoot (hD : (D : F) ≠ 0) {Γ : MvPolynomial (Fin h) F} (form : Γ.IsHomogeneous D) :
    HasMatrixRoot D (MvPolynomial.eval · Γ) := by
  have : NeZero D := ⟨by rintro rfl; exact hD Nat.cast_zero⟩
  have : NeZero (D : F) := ⟨hD⟩
  obtain ⟨L, _, _, _, ζ, root⟩ :
      ∃ (L : Type) (_ : Field L) (_ : Algebra F L), FiniteDimensional F L ∧ ∃ ζ : L, IsPrimitiveRoot ζ D :=
    ⟨CyclotomicField D F, _, _, IsCyclotomicExtension.finiteDimensional {D} F _, _, IsCyclotomicExtension.zeta_spec D F _⟩
  obtain ⟨V, _, _, nontrivial, _, Z, power⟩ := hasMatrixRoot_of_primitiveRoot root (form.map (algebraMap F L))
  -- Regard `V` as a vector space over `F`.
  let _ := Module.compHom V (algebraMap F L)
  have : IsScalarTower F L V := .of_algebraMap_smul fun _ _ => rfl
  let lift : (Fin h → F) →ₗ[F] Fin h → L := .pi fun j => Algebra.linearMap F L ∘ₗ .proj j
  refine ⟨V, _, _, nontrivial, .trans F L V, ⟨⟨fun w => (Z (lift w)).restrictScalars F, fun _ _ => by ext; simp⟩,
    fun _ _ => by ext; simp⟩, fun w u => ?_⟩
  have value := power (algebraMap F L ∘ w) u
  simp only [← MvPolynomial.map_eval, Module.End.pow_apply] at value ⊢
  exact value

end RankBarrier
