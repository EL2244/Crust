import SmallMemory.Attacks.Fits
import Shared.Quantum.Queries.Basic
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Quantum subroutines with a small memory

Between two queries we let Eve apply any linear map of norm at most 1. Such a map is one outcome of a measurement, and we count the
other outcome as a failure (see `Attacks.Grover.Channels`). So a subroutine can end by checking that its workspace is clean and
releasing it, and its workspace never shows from outside.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Matrix Shared.Quantum
open scoped Kronecker
variable {W X Y α β γ σ α' β' : Type}

/-! ## Matrices -/

/-- A vector, as the operator that prepares it from nothing. -/
abbrev column (ψ : Ket β) : Matrix β Unit ℂ := replicateCol Unit ψ

theorem opNorm_column_le [Fintype β] (ψ : Ket β) : (column ψ).opNorm ≤ ‖ψ‖₂ :=
  (opNorm_le_iff_sq (norm₂_nonneg ψ)).2 fun v => by
    simp [norm₂_sq, normSq, column, mulVec, dotProduct, mul_pow, Finset.sum_mul]

theorem opNorm_controlled_le [Fintype γ] [DecidableEq γ] [Fintype α] [Fintype β] {U : γ → Matrix β α ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, (U x).opNorm ≤ c) : (controlled U).opNorm ≤ c :=
  (opNorm_submatrix_le (blockDiagonal U) Prod.swap_injective Prod.swap_injective).trans (opNorm_blockDiagonal_le hc h)

variable [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- A query, beside the workspace `σ`. -/
def queryBeside (σ : Type) [DecidableEq σ] (O : X → Y) : Op ((X × Y) × σ) := standardOracle O ⊗ₖ (1 : Op σ)

theorem queryBeside_apply [DecidableEq σ] (O : X → Y) (p r : (X × Y) × σ) :
    queryBeside σ O p r = if r = ((p.1.1, p.1.2 - O p.1.1), p.2) then 1 else 0 := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  obtain ⟨⟨x', y'⟩, s'⟩ := r
  simp only [queryBeside, kroneckerMap_apply, standardOracle, basisMap_apply, Matrix.one_apply, Prod.mk.injEq, eq_sub_iff_add_eq]
  split_ifs <;> simp_all

variable [Fintype X] [Fintype Y]

theorem isUnitary_queryBeside [Fintype σ] [DecidableEq σ] (O : X → Y) : IsUnitary (queryBeside σ O) :=
  (isUnitary_standardOracle O).kronecker isUnitary_one

/-! ## Exact subroutines -/

/-- Eve's register, with `m` qubits of workspace. -/
abbrev Register (X Y : Type) (m : ℕ) := (X × Y) × Fin (2 ^ m)

/-- The oracle is `H w`, for an unknown `w`. With `q` queries and `m` qubits of workspace, Eve applies the operator `U w`. -/
def Runs (H : W → X → Y) (m : ℕ) {α : Type} [Fintype α] : ℕ → {β : Type} → [Fintype β] → (W → Matrix β α ℂ) → Prop
  | 0, β, _, U => ∃ K : Matrix β α ℂ, K.opNorm ≤ 1 ∧ ∀ w, U w = K
  | q + 1, β, _, U => ∃ (K : Matrix β (Register X Y m) ℂ) (before : W → Matrix (Register X Y m) α ℂ),
      K.opNorm ≤ 1 ∧ Runs H m q before ∧ ∀ w, U w = K * (queryBeside (Fin (2 ^ m)) (H w) * before w)

namespace Runs
variable [Fintype α] [Fintype β] [Fintype γ] {H : W → X → Y} {m m' q q' a : ℕ} {U U' : W → Matrix β α ℂ}

theorem congr (h : Runs H m q U) (eq : ∀ w, U' w = U w) : Runs H m q U' := funext eq ▸ h

theorem const {K : Matrix β α ℂ} (h : K.opNorm ≤ 1) : Runs H m 0 fun _ => K := ⟨K, h, fun _ => rfl⟩

theorem opNorm_le (h : Runs H m q U) (w : W) : (U w).opNorm ≤ 1 := by
  induction q generalizing β with
  | zero => obtain ⟨K, hK, eq⟩ := h; rwa [eq]
  | succ q ih =>
    obtain ⟨K, before, hK, h, eq⟩ := h
    rw [eq]
    exact opNorm_mul_le_one hK (opNorm_mul_le_one (opNorm_le_one_of_isometry (isUnitary_queryBeside _)) (ih h))

theorem andThen {V : W → Matrix γ β ℂ} (hU : Runs H m q U) (hV : Runs H m q' V) : Runs H m (q + q') fun w => V w * U w := by
  induction q' generalizing γ with
  | zero =>
    obtain ⟨K, hK, eq⟩ := hV
    cases q with
    | zero => obtain ⟨L, hL, eq'⟩ := hU; exact ⟨K * L, opNorm_mul_le_one hK hL, fun w => by simp only [eq, eq']⟩
    | succ q =>
      obtain ⟨L, before, hL, h, eq'⟩ := hU
      exact ⟨K * L, before, opNorm_mul_le_one hK hL, h, fun w => by simp only [eq, eq', Matrix.mul_assoc]⟩
  | succ q' ih =>
    obtain ⟨K, before, hK, h, eq⟩ := hV
    exact ⟨K, _, hK, ih h, fun w => by simp only [eq, Matrix.mul_assoc]⟩

/-- Registers can be renamed. -/
theorem submatrix [Fintype α'] [Fintype β'] (h : Runs H m q U) {f : β' → β} {g : α' → α} (hf : f.Injective) (hg : g.Injective) :
    Runs H m q fun w => (U w).submatrix f g := by
  classical
  have := ((const (opNorm_le_one_of_isometry (isIsometry_basisMap hg))).andThen h).andThen
    (const (K := (basisMap f)ᴴ) (by simpa using opNorm_le_one_of_isometry (isIsometry_basisMap hf)))
  rw [zero_add, add_zero] at this
  exact this.congr fun w => by ext; simp [mul_basisMap, Matrix.mul_apply, basisMap_apply]

theorem query [Fintype σ] [DecidableEq σ] (fits : Fits σ m) : Runs H m 1 fun w => queryBeside σ (H w) := by
  obtain ⟨code⟩ := fits.nonempty_embedding
  have whole : Runs H m 1 fun w => queryBeside (Fin (2 ^ m)) (H w) := ⟨1, _, opNorm_one_le, const opNorm_one_le, by simp⟩
  have injective := (Function.injective_id (α := X × Y)).prodMap code.injective
  exact (whole.submatrix injective injective).congr fun w => by ext; simp [queryBeside_apply, Prod.ext_iff]

theorem mono (h : Runs H m q U) (le : m ≤ m') : Runs H m' q U := by
  induction q generalizing β with
  | zero => exact h
  | succ q ih =>
    obtain ⟨K, before, hK, h, eq⟩ := h
    exact (((ih h).andThen (query (Fits.fin.mono le))).andThen (const hK)).congr eq

/-- A subroutine can be run backwards. -/
theorem conjTranspose (h : Runs H m q U) : Runs H m q fun w => (U w)ᴴ := by
  have negate : Function.Injective fun p : Register X Y m => ((p.1.1, -p.1.2), p.2) := fun p r e => by simpa [Prod.ext_iff] using e
  have back : Runs H m 1 fun w => (queryBeside (Fin (2 ^ m)) (H w))ᴴ := ((query .fin).submatrix negate negate).congr fun w => by
    ext ⟨⟨x, y⟩, s⟩ ⟨⟨x', y'⟩, s'⟩
    simp only [conjTranspose_apply, submatrix_apply, queryBeside_apply, Prod.mk.injEq, ← neg_add', neg_inj, eq_sub_iff_add_eq]
    split_ifs <;> simp_all
  induction q generalizing β with
  | zero => obtain ⟨K, hK, eq⟩ := h; exact ⟨Kᴴ, by simpa using hK, fun w => by simp only [eq]⟩
  | succ q ih =>
    obtain ⟨K, before, hK, h, eq⟩ := h
    rw [add_comm]
    exact (((const (K := Kᴴ) (by simpa using hK)).andThen back).andThen (ih h)).congr fun w => by
      simp only [eq, conjTranspose_mul, Matrix.mul_assoc]

/-- **A subroutine can be called on a superposition of arguments,** which Eve keeps beside its workspace. -/
theorem controlled [DecidableEq γ] {U : γ → W → Matrix β α ℂ} (fits : Fits γ a) (h : ∀ x, Runs H m q (U x)) :
    Runs H (a + m) q fun w => controlled (U · w) := by
  have move : Function.Injective fun p : γ × Register X Y m => (p.2.1, p.1, p.2.2) := fun p r e => by grind
  have each : Runs H (a + m) 1 fun w => Shared.Quantum.controlled fun _ : γ => queryBeside (Fin (2 ^ m)) (H w) :=
    ((query (fits.prod .fin)).submatrix move move).congr fun w => by
      ext p r
      simp only [controlled_apply, submatrix_apply, queryBeside_apply, Prod.ext_iff]
      grind
  induction q generalizing β with
  | zero =>
    choose K hK eq using h
    exact ⟨_, opNorm_controlled_le zero_le_one hK, fun w => by simp only [eq]⟩
  | succ q ih =>
    choose K before hK h eq using h
    exact (((ih h).andThen each).andThen (const (opNorm_controlled_le zero_le_one hK))).congr fun w => by
      simp only [eq, controlled_mul]

/-- A query does nothing if its answer register is in uniform superposition. -/
theorem idle [Inhabited X] (q : ℕ) : Runs H m q fun _ => (1 : Op Unit) := by
  let ψ : Ket ((X × Y) × Unit) := tensor (tensor (ket default) (uniformKet Y)) (ket ())
  have state : IsState ψ := ((isState_ket _).tensor isState_uniformKet).tensor (isState_ket _)
  have small : (column ψ).opNorm ≤ 1 := (opNorm_column_le ψ).trans state.norm₂_eq.le
  have fixed (O : X → Y) : queryBeside Unit O * column ψ = column ψ := by
    ext
    simp only [Matrix.mul_apply, queryBeside_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have once : Runs H m 1 fun _ => (1 : Op Unit) :=
    (((const small).andThen (query .unit)).andThen (const ((opNorm_conjTranspose _).trans_le small))).congr fun w => by
      rw [fixed]
      ext
      exact (one_apply_eq _).trans state.braket_self.symm
  induction q with
  | zero => exact const opNorm_one_le
  | succ q ih => exact (ih.andThen once).congr fun _ => (Matrix.mul_one 1).symm

end Runs
end SmallMemory.Attacks.Grover
