import ShiftConjugacy.Equivalences
/-! The rows of an integer matrix span a lattice. It has a basis, in which maps between such lattices are integer
matrices. -/
namespace ShiftConjugacy.Wagoner
open Matrix
variable {ι κ ι' κ' ι'' κ'' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ι''] [Fintype κ'']

/-- A basis of the span of the rows of `M`. -/
structure RowBasis (M : Matrix ι κ ℤ) where
  index : Type
  [fintype : Fintype index]
  [decEq : DecidableEq index]
  rows : Matrix index κ ℤ
  independent : ∀ v, v ᵥ* rows = 0 → v = 0
  spans : ∃ U : Matrix ι index ℤ, M = U * rows
  inside : ∃ U : Matrix index ι ℤ, rows = U * M

attribute [instance] RowBasis.fintype RowBasis.decEq

/-- A basis exists, because a submodule of a free module over ℤ is free. -/
theorem nonempty_rowBasis (M : Matrix ι κ ℤ) : Nonempty (RowBasis M) := by
  classical
  obtain ⟨n, b⟩ := (LinearMap.range M.vecMulLinear).basisOfPid (Pi.basisFun ℤ κ)
  let rows : Matrix (Fin n) κ ℤ := of fun i => (b i).1
  have combination (v : Fin n → ℤ) : v ᵥ* rows = (b.equivFun.symm v).1 := by
    rw [b.equivFun_symm_apply, vecMul_eq_sum, Submodule.coe_sum]; rfl
  choose U hU using fun i => (b i).2
  have coordinates (i : ι) : ∃ v, v ᵥ* rows = M i :=
    ⟨b.equivFun ⟨M i, Pi.single i 1, single_one_vecMul i M⟩, by rw [combination, b.equivFun.symm_apply_apply]⟩
  choose V hV using coordinates
  refine ⟨⟨Fin n, rows, fun v hv => ?_, ⟨of V, (funext hV).symm⟩, of U, funext fun i => (hU i).symm⟩⟩
  rwa [combination, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at hv

noncomputable def rowBasis (M : Matrix ι κ ℤ) : RowBasis M := (nonempty_rowBasis M).some

/-- The standard basis of the whole lattice of integer vectors. -/
abbrev standard (ι : Type) [Fintype ι] [DecidableEq ι] : RowBasis (1 : Matrix ι ι ℤ) :=
  ⟨ι, 1, by simp, ⟨1, by simp⟩, 1, by simp⟩

/-! ## Maps between lattices -/

/-- `D` takes the span of the rows of `M` into that of `M'`. -/
def Maps (M : Matrix ι κ ℤ) (D : Matrix κ κ' ℤ) (M' : Matrix ι' κ' ℤ) : Prop := ∃ D₁ : Matrix ι ι' ℤ, M * D = D₁ * M'

variable {M : Matrix ι κ ℤ} {M' : Matrix ι' κ' ℤ} {M'' : Matrix ι'' κ'' ℤ} {D : Matrix κ κ' ℤ} {D' : Matrix κ' κ'' ℤ}

omit [Fintype ι] in
theorem maps_one [DecidableEq κ'] (M : Matrix ι κ ℤ) (D : Matrix κ κ' ℤ) : Maps M D (1 : Matrix κ' κ' ℤ) :=
  ⟨_, (Matrix.mul_one _).symm⟩

/-- The matrix of the restriction of `D`. -/
noncomputable def restrict (L : RowBasis M) (L' : RowBasis M') (D : Matrix κ κ' ℤ) : Matrix L.index L'.index ℤ :=
  Classical.epsilon fun X => X * L'.rows = L.rows * D

theorem restrict_eq {L : RowBasis M} {L' : RowBasis M'} {X : Matrix L.index L'.index ℤ} (h : X * L'.rows = L.rows * D) :
    restrict L L' D = X := by
  have e : restrict L L' D * L'.rows = L.rows * D :=
    Classical.epsilon_spec (p := fun X => X * L'.rows = L.rows * D) ⟨X, h⟩
  rw [← h, ← sub_eq_zero, ← Matrix.sub_mul] at e
  exact sub_eq_zero.1 (funext fun i => L'.independent _ (congrFun e i))

theorem Maps.restrict_mul (h : Maps M D M') (L : RowBasis M) (L' : RowBasis M') :
    restrict L L' D * L'.rows = L.rows * D := by
  obtain ⟨D₁, h⟩ := h
  obtain ⟨U, hU⟩ := L.inside
  obtain ⟨U', hU'⟩ := L'.spans
  have : U * D₁ * U' * L'.rows = L.rows * D := by
    rw [Matrix.mul_assoc, ← hU', hU, Matrix.mul_assoc, Matrix.mul_assoc, h]
  rwa [restrict_eq this]

/-- Restriction respects products. The product need be right only on the rows of `M`. -/
theorem restrict_comp (L : RowBasis M) (L' : RowBasis M') (L'' : RowBasis M'') (h : Maps M D M') (h' : Maps M' D' M'')
    {DD : Matrix κ κ'' ℤ} (e : M * (D * D') = M * DD) : restrict L L' D * restrict L' L'' D' = restrict L L'' DD := by
  obtain ⟨U, hU⟩ := L.inside
  refine (restrict_eq ?_).symm
  rw [Matrix.mul_assoc, h'.restrict_mul, ← Matrix.mul_assoc, h.restrict_mul, hU]
  simp only [Matrix.mul_assoc, e]

theorem restrict_standard [DecidableEq κ] [DecidableEq κ'] (D : Matrix κ κ' ℤ) :
    restrict (standard κ) (standard κ') D = D :=
  restrict_eq ((Matrix.mul_one D).trans (Matrix.one_mul D).symm)

end ShiftConjugacy.Wagoner
