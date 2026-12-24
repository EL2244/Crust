import WorstCaseEquivalence.Background.Actions

/-! The traces of some linear operators. -/

noncomputable section
namespace WorstCaseEquivalence
open Matrix Module

variable {n : ℕ} {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The trace of a multiple of a projection. -/
theorem trace_of_projection {U : Submodule F V} {φ : V →ₗ[F] V} {c : F} (range : ∀ X, φ X ∈ U) (action : ∀ X ∈ U, φ X = c • X) :
    LinearMap.trace F V φ = finrank F U * c := by
  rw [← φ.trace_restrict_eq_of_forall_mem U range,
    show φ.restrict (fun X _ => range X) = c • (1 : End F U) from LinearMap.ext fun X => Subtype.ext (action X X.2)]
  simp [mul_comm]

/-- A space on which an extension field acts is a sum of `k` copies of that field. So both its dimension and the trace of a scalar
on it are `k` times those of the field. -/
theorem exists_multiplicity {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] (ρ : K →ₐ[F] End F V) (z : K) :
    ∃ k : ℕ, finrank F V = k * finrank F K ∧ LinearMap.trace F V (ρ z) = k * Algebra.trace F K z := by
  let _ : Module K V := .compHom V ρ.toRingHom
  have smul (y : K) (v : V) : ρ y v = y • v := rfl
  have : IsScalarTower F K V := ⟨fun c y v => by simp [← smul]⟩
  have : FiniteDimensional K V := .right F K V
  refine ⟨finrank K V, by rw [mul_comm, finrank_mul_finrank], ?_⟩
  rw [LinearMap.trace_eq_matrix_trace F ((finBasis F K).smulTower (finBasis K V)), Algebra.trace_eq_matrix_trace (finBasis F K)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Fintype.sum_prod_type_right, Algebra.leftMulMatrix_eq_repr_mul, smul]

/-- The same for the subspaces `U` of an algebra on which a commutative ring acts through its quotient by a maximal ideal. The
operator `φ` is `z` after any projection onto `U`. -/
theorem exists_multiplicities {Z A : Type} [CommRing Z] [Algebra F Z] [Module.Finite F Z] [Ring A] [Algebra F A] [Module.Finite F A]
    (ι : Z →ₐ[F] A) (𝔪 : Ideal Z) [𝔪.IsMaximal] (z : Z) : ∃ f τ : F, ∀ (U : Submodule F A) (φ : A →ₗ[F] A),
    (∀ y, ∀ X ∈ U, ι y * X ∈ U) → (∀ y ∈ 𝔪, ∀ X ∈ U, ι y * X = 0) → (∀ X, φ X ∈ U) → (∀ X ∈ U, φ X = ι z * X) →
      ∃ k : F, finrank F U = k * f ∧ LinearMap.trace F A φ = k * τ := by
  let _ := Ideal.Quotient.field 𝔪
  refine ⟨finrank F (Z ⧸ 𝔪), Algebra.trace F (Z ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 z), fun U φ stable kills range action => ?_⟩
  let ρ : Z →ₐ[F] End F U :=
    { toFun y := (LinearMap.mulLeft F (ι y)).restrict (stable y)
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' y y' := by ext X; exact (congrArg (· * X.1) (map_add ι y y')).trans (add_mul ..)
      map_mul' y y' := by ext X; exact (congrArg (· * X.1) (map_mul ι y y')).trans (mul_assoc ..)
      commutes' _ := by ext; simp [Algebra.smul_def] }
  obtain ⟨k, dimension, trace⟩ := exists_multiplicity
    (Ideal.Quotient.liftₐ 𝔪 ρ fun y hy => LinearMap.ext fun X => Subtype.ext (kills y hy X X.2)) (Ideal.Quotient.mk 𝔪 z)
  refine ⟨k, by rw [dimension, Nat.cast_mul], ?_⟩
  rw [← φ.trace_restrict_eq_of_forall_mem U range, ← trace]
  exact congrArg _ (LinearMap.ext fun X => Subtype.ext (action X X.2))

/-! ## Operators on matrices -/

theorem trace_eq_zero_of_mul_self_eq_zero {X : Square F n} (h : X * X = 0) : X.trace = 0 :=
  (isNilpotent_trace_of_isNilpotent ⟨2, (sq X).trans h⟩).eq_zero

theorem finrank_le_sq (U : Submodule F (Square F n)) : finrank F U ≤ n ^ 2 :=
  U.finrank_le.trans_eq (by simp [finrank_matrix, sq])

/-- A linear operator on matrices. -/
abbrev Operator (F : Type) [Field F] (n : ℕ) : Type := Square F n →ₗ[F] Square F n

/-- The operator `X ↦ A X B`. -/
def sandwich (A B : Square F n) : Operator F n := LinearMap.mulLeftRight F (A, B)

@[simp] theorem sandwich_apply (A B X : Square F n) : sandwich A B X = A * X * B := rfl

theorem trace_sandwich (A B : Square F n) : LinearMap.trace F _ (sandwich A B) = A.trace * B.trace := by
  have repr (X : Square F n) (i j) : (stdBasis F _ _).repr X (i, j) = X i j := by simp [stdBasis]
  rw [LinearMap.trace_eq_matrix_trace F (stdBasis F _ _)]
  simp [trace, LinearMap.toMatrix_apply, Fintype.sum_prod_type, stdBasis_eq_single, repr, Matrix.mul_apply, single, ite_and,
    Finset.sum_mul_sum]

theorem isOfFinOrder_sandwich {A B : Square F n} (hA : IsOfFinOrder A) (hB : IsOfFinOrder B) : IsOfFinOrder (sandwich A B) := by
  refine (LinearMap.commute_mulLeft_right (R := F) A B).symm.isOfFinOrder_mul ?_ ?_ <;> rw [isOfFinOrder_iff_pow_eq_one]
  · exact ⟨_, hB.orderOf_pos, by rw [LinearMap.pow_mulRight, pow_orderOf_eq_one, LinearMap.mulRight_one, End.one_eq_id]⟩
  · exact ⟨_, hA.orderOf_pos, by rw [LinearMap.pow_mulLeft, pow_orderOf_eq_one, LinearMap.mulLeft_one, End.one_eq_id]⟩

end WorstCaseEquivalence
