import Shared.Quantum.Mixed.Density

/-! # Partial traces -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ μ ν α : Type}

/-! ## The branches of a measurement -/

theorem branch_apply (ρ : Op (α × ι)) (a : α) (i j : ι) : branch ρ a i j = ρ (a, i) (a, j) := rfl

theorem posSemidef_branch {ρ : Op (α × ι)} (h : ρ.PosSemidef) (a : α) : (branch ρ a).PosSemidef := h.submatrix fun i => (a, i)

theorem branch_ketbra (φ ψ : Ket (α × ι)) (a : α) :
    branch (ketbra φ ψ) a = ketbra (fun i => φ (a, i)) fun i => ψ (a, i) := rfl

/-- `controlled ρ` is also the state ∑ |a⟩⟨a| ⊗ ρ a, whose first register is classical. -/
@[simp] theorem branch_controlled [DecidableEq α] (ρ : α → Op ι) (a : α) : branch (controlled ρ) a = ρ a := by
  ext; simp [branch_apply, controlled_apply]

theorem branch_kronecker (ρ : Op α) (σ : Op ι) (a : α) : branch (ρ ⊗ₖ σ) a = ρ a a • σ := rfl

/-! ## Discarding the second register -/

section Right
variable [Fintype κ]

theorem traceRight_apply (ρ : Op (ι × κ)) (i j : ι) : traceRight ρ i j = ∑ k, ρ (i, k) (j, k) := rfl

@[simp] theorem traceRight_zero : traceRight (0 : Op (ι × κ)) = 0 := by ext; simp [traceRight_apply]

theorem traceRight_add (ρ σ : Op (ι × κ)) : traceRight (ρ + σ) = traceRight ρ + traceRight σ := by
  ext; simp [traceRight_apply, sum_add_distrib]

theorem traceRight_sub (ρ σ : Op (ι × κ)) : traceRight (ρ - σ) = traceRight ρ - traceRight σ := by
  ext; simp [traceRight_apply]

theorem traceRight_smul {S : Type} [DistribSMul S ℂ] (c : S) (ρ : Op (ι × κ)) : traceRight (c • ρ) = c • traceRight ρ := by
  ext; simp only [traceRight_apply, Matrix.smul_apply, smul_sum]

theorem traceRight_sum (s : Finset α) (ρ : α → Op (ι × κ)) : traceRight (∑ a ∈ s, ρ a) = ∑ a ∈ s, traceRight (ρ a) := by
  ext; simp only [traceRight_apply, Matrix.sum_apply]; exact sum_comm

theorem conjTranspose_traceRight (ρ : Op (ι × κ)) : (traceRight ρ)ᴴ = traceRight ρᴴ := by ext; simp [traceRight_apply]

theorem isHermitian_traceRight {ρ : Op (ι × κ)} (h : ρ.IsHermitian) : (traceRight ρ).IsHermitian :=
  (conjTranspose_traceRight ρ).trans (congrArg traceRight h)

theorem posSemidef_traceRight {ρ : Op (ι × κ)} (h : ρ.PosSemidef) : (traceRight ρ).PosSemidef := by
  have : traceRight ρ = ∑ k, ρ.submatrix (·, k) (·, k) := by ext; simp [traceRight_apply, Matrix.sum_apply]
  exact this ▸ posSemidef_sum _ fun k _ => h.submatrix _

theorem traceRight_kronecker (ρ : Op ι) (σ : Op κ) : traceRight (ρ ⊗ₖ σ) = σ.trace • ρ := by
  ext; simp [traceRight_apply, trace, ← Finset.mul_sum, mul_comm]

theorem IsDensity.traceRight_kronecker {σ : Op κ} (h : IsDensity σ) (ρ : Op ι) : traceRight (ρ ⊗ₖ σ) = ρ := by
  rw [Quantum.traceRight_kronecker, h.trace_eq_one, one_smul]

theorem traceRight_controlled [DecidableEq ι] (ρ : ι → Op κ) : traceRight (controlled ρ) = diagonal fun i => (ρ i).trace := by
  ext i j
  by_cases h : i = j <;> simp [traceRight_apply, controlled_apply, diagonal_apply, trace, h]

/-- Read a vector of two registers as a matrix `A`. Its reduced state is then `A Aᴴ`. -/
theorem traceRight_ketbra (φ ψ : Ket (ι × κ)) :
    traceRight (ketbra φ ψ) = (of fun i k => φ (i, k)) * (of fun i k => ψ (i, k))ᴴ := rfl

variable [Fintype ι]

@[simp] theorem trace_traceRight (ρ : Op (ι × κ)) : (traceRight ρ).trace = ρ.trace :=
  (Fintype.sum_prod_type fun p => ρ p p).symm

theorem IsDensity.traceRight {ρ : Op (ι × κ)} (h : IsDensity ρ) : IsDensity (traceRight ρ) :=
  ⟨posSemidef_traceRight h.posSemidef, (trace_traceRight ρ).trans h.trace_eq_one⟩

theorem kronecker_one_mul_apply [DecidableEq κ] (A : Matrix μ ι ℂ) (ρ : Matrix (ι × κ) ν ℂ) (p : μ × κ) (q : ν) :
    (A ⊗ₖ (1 : Op κ) * ρ) p q = ∑ i, A p.1 i * ρ (i, p.2) q := kronecker_one_mulVec A (fun r => ρ r q) p

theorem mul_kronecker_one_apply [DecidableEq κ] (ρ : Matrix ν (ι × κ) ℂ) (A : Matrix ι μ ℂ) (p : ν) (q : μ × κ) :
    (ρ * A ⊗ₖ (1 : Op κ)) p q = ∑ i, ρ p (i, q.2) * A i q.1 := by
  simp [mul_apply, Fintype.sum_prod_type, one_apply]

theorem one_kronecker_mul_apply [DecidableEq ι] (A : Matrix μ κ ℂ) (ρ : Matrix (ι × κ) ν ℂ) (p : ι × μ) (q : ν) :
    ((1 : Op ι) ⊗ₖ A * ρ) p q = ∑ k, A p.2 k * ρ (p.1, k) q := one_kronecker_mulVec A (fun r => ρ r q) p

theorem mul_one_kronecker_apply [DecidableEq ι] (ρ : Matrix ν (ι × κ) ℂ) (A : Matrix κ μ ℂ) (p : ν) (q : ι × μ) :
    (ρ * (1 : Op ι) ⊗ₖ A) p q = ∑ k, ρ p (q.1, k) * A k q.2 := by
  rw [mul_apply, Fintype.sum_prod_type, sum_comm]; simp [one_apply]

/-- Operators on the register that is kept pass through the partial trace. -/
theorem traceRight_kronecker_one_mul_mul [DecidableEq κ] (A : Matrix μ ι ℂ) (ρ : Op (ι × κ)) (B : Matrix ι μ ℂ) :
    traceRight (A ⊗ₖ (1 : Op κ) * ρ * B ⊗ₖ (1 : Op κ)) = A * traceRight ρ * B := by
  ext i j
  simp only [traceRight_apply, mul_kronecker_one_apply, kronecker_one_mul_apply]
  simp only [mul_apply, traceRight_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

theorem traceRight_conj_kronecker_one [DecidableEq κ] (A : Matrix μ ι ℂ) (ρ : Op (ι × κ)) :
    traceRight (A ⊗ₖ (1 : Op κ) * ρ * (A ⊗ₖ (1 : Op κ))ᴴ) = A * traceRight ρ * Aᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, traceRight_kronecker_one_mul_mul]

theorem traceRight_kronecker_one_mul [DecidableEq κ] (A : Op ι) (ρ : Op (ι × κ)) :
    traceRight (A ⊗ₖ (1 : Op κ) * ρ) = A * traceRight ρ := by
  classical simpa [one_kronecker_one] using traceRight_kronecker_one_mul_mul A ρ 1

/-- The partial trace is cyclic for operators on the register that is discarded. -/
theorem traceRight_one_kronecker_mul_comm [DecidableEq ι] [Fintype μ] (A : Matrix μ κ ℂ) (X : Matrix (ι × κ) (ι × μ) ℂ) :
    traceRight ((1 : Op ι) ⊗ₖ A * X) = traceRight (X * (1 : Op ι) ⊗ₖ A) := by
  ext i j
  simp only [traceRight_apply, one_kronecker_mul_apply, mul_one_kronecker_apply]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)

/-- An isometry on the register that is discarded changes nothing. -/
theorem IsIsometry.traceRight_conj [DecidableEq ι] [DecidableEq κ] [Fintype μ] {V : Matrix μ κ ℂ} (h : IsIsometry V)
    (ρ : Op (ι × κ)) : traceRight ((1 : Op ι) ⊗ₖ V * ρ * ((1 : Op ι) ⊗ₖ V)ᴴ) = traceRight ρ := by
  rw [Matrix.mul_assoc, traceRight_one_kronecker_mul_comm, Matrix.mul_assoc, (isUnitary_one.kronecker h).conjTranspose_mul,
    Matrix.mul_one]

theorem trace_mul_traceRight [DecidableEq κ] (M : Op ι) (ρ : Op (ι × κ)) :
    (M * traceRight ρ).trace = (M ⊗ₖ (1 : Op κ) * ρ).trace := by rw [← traceRight_kronecker_one_mul, trace_traceRight]

/-- The reduced state gives the probabilities of all measurements of its register. -/
theorem expectation_traceRight [DecidableEq κ] (M : Op ι) (ρ : Op (ι × κ)) :
    expectation M (traceRight ρ) = expectation (M ⊗ₖ (1 : Op κ)) ρ := congrArg Complex.re (trace_mul_traceRight M ρ)

theorem expectation_proj_traceRight [DecidableEq ι] [DecidableEq κ] (E : ι → Prop) (ρ : Op (ι × κ)) :
    expectation (proj E) (traceRight ρ) = expectation (proj fun p => E p.1) ρ := by
  classical
  simp only [expectation_proj, Fintype.sum_prod_type, traceRight_apply, Complex.re_sum]
  exact sum_congr rfl fun i _ => by by_cases h : E i <;> simp [h]

end Right

/-! ## Discarding the first register -/

section Left
variable [Fintype ι]

theorem traceLeft_apply (ρ : Op (ι × κ)) (k l : κ) : traceLeft ρ k l = ∑ i, ρ (i, k) (i, l) := rfl

theorem traceLeft_eq_traceRight (ρ : Op (ι × κ)) : traceLeft ρ = traceRight (ρ.submatrix Prod.swap Prod.swap) := rfl

theorem traceLeft_eq_sum_branch (ρ : Op (ι × κ)) : traceLeft ρ = ∑ i, branch ρ i := by
  ext; simp [traceLeft_apply, Matrix.sum_apply, branch_apply]

@[simp] theorem traceLeft_zero : traceLeft (0 : Op (ι × κ)) = 0 := by ext; simp [traceLeft_apply]

theorem traceLeft_add (ρ σ : Op (ι × κ)) : traceLeft (ρ + σ) = traceLeft ρ + traceLeft σ := by
  ext; simp [traceLeft_apply, sum_add_distrib]

theorem traceLeft_sub (ρ σ : Op (ι × κ)) : traceLeft (ρ - σ) = traceLeft ρ - traceLeft σ := by ext; simp [traceLeft_apply]

theorem traceLeft_smul {S : Type} [DistribSMul S ℂ] (c : S) (ρ : Op (ι × κ)) : traceLeft (c • ρ) = c • traceLeft ρ := by
  ext; simp only [traceLeft_apply, Matrix.smul_apply, smul_sum]

theorem traceLeft_sum (s : Finset α) (ρ : α → Op (ι × κ)) : traceLeft (∑ a ∈ s, ρ a) = ∑ a ∈ s, traceLeft (ρ a) := by
  ext; simp only [traceLeft_apply, Matrix.sum_apply]; exact sum_comm

theorem conjTranspose_traceLeft (ρ : Op (ι × κ)) : (traceLeft ρ)ᴴ = traceLeft ρᴴ := by ext; simp [traceLeft_apply]

theorem isHermitian_traceLeft {ρ : Op (ι × κ)} (h : ρ.IsHermitian) : (traceLeft ρ).IsHermitian :=
  (conjTranspose_traceLeft ρ).trans (congrArg traceLeft h)

theorem posSemidef_traceLeft {ρ : Op (ι × κ)} (h : ρ.PosSemidef) : (traceLeft ρ).PosSemidef :=
  posSemidef_traceRight (h.submatrix Prod.swap)

theorem traceLeft_kronecker (ρ : Op ι) (σ : Op κ) : traceLeft (ρ ⊗ₖ σ) = ρ.trace • σ := by
  ext; simp [traceLeft_apply, trace, Finset.sum_mul]

theorem IsDensity.traceLeft_kronecker {ρ : Op ι} (h : IsDensity ρ) (σ : Op κ) : traceLeft (ρ ⊗ₖ σ) = σ := by
  rw [Quantum.traceLeft_kronecker, h.trace_eq_one, one_smul]

theorem traceLeft_controlled [DecidableEq ι] (ρ : ι → Op κ) : traceLeft (controlled ρ) = ∑ i, ρ i := by
  simp [traceLeft_eq_sum_branch]

theorem traceLeft_ketbra (φ ψ : Ket (ι × κ)) :
    traceLeft (ketbra φ ψ) = (of fun k i => φ (i, k)) * (of fun k i => ψ (i, k))ᴴ := rfl

variable [Fintype κ]

@[simp] theorem trace_traceLeft (ρ : Op (ι × κ)) : (traceLeft ρ).trace = ρ.trace :=
  ((Fintype.sum_prod_type fun p => ρ p p).trans sum_comm).symm

theorem sum_trace_branch (ρ : Op (ι × κ)) : ∑ i, (branch ρ i).trace = ρ.trace := (Fintype.sum_prod_type fun p => ρ p p).symm

theorem IsDensity.traceLeft {ρ : Op (ι × κ)} (h : IsDensity ρ) : IsDensity (traceLeft ρ) :=
  ⟨posSemidef_traceLeft h.posSemidef, (trace_traceLeft ρ).trans h.trace_eq_one⟩

theorem traceLeft_one_kronecker_mul_mul [DecidableEq ι] (A : Matrix μ κ ℂ) (ρ : Op (ι × κ)) (B : Matrix κ μ ℂ) :
    traceLeft ((1 : Op ι) ⊗ₖ A * ρ * (1 : Op ι) ⊗ₖ B) = A * traceLeft ρ * B := by
  ext i j
  simp only [traceLeft_apply, mul_one_kronecker_apply, one_kronecker_mul_apply]
  simp only [mul_apply, traceLeft_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

theorem traceLeft_conj_one_kronecker [DecidableEq ι] (A : Matrix μ κ ℂ) (ρ : Op (ι × κ)) :
    traceLeft ((1 : Op ι) ⊗ₖ A * ρ * ((1 : Op ι) ⊗ₖ A)ᴴ) = A * traceLeft ρ * Aᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, traceLeft_one_kronecker_mul_mul]

theorem traceLeft_one_kronecker_mul [DecidableEq ι] (A : Op κ) (ρ : Op (ι × κ)) :
    traceLeft ((1 : Op ι) ⊗ₖ A * ρ) = A * traceLeft ρ := by
  classical simpa [one_kronecker_one] using traceLeft_one_kronecker_mul_mul A ρ 1

theorem traceLeft_kronecker_one_mul_comm [DecidableEq κ] [Fintype μ] (A : Matrix μ ι ℂ) (X : Matrix (ι × κ) (μ × κ) ℂ) :
    traceLeft (A ⊗ₖ (1 : Op κ) * X) = traceLeft (X * A ⊗ₖ (1 : Op κ)) := by
  ext i j
  simp only [traceLeft_apply, kronecker_one_mul_apply, mul_kronecker_one_apply]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)

theorem IsIsometry.traceLeft_conj [DecidableEq ι] [DecidableEq κ] [Fintype μ] {V : Matrix μ ι ℂ} (h : IsIsometry V)
    (ρ : Op (ι × κ)) : traceLeft (V ⊗ₖ (1 : Op κ) * ρ * (V ⊗ₖ (1 : Op κ))ᴴ) = traceLeft ρ := by
  rw [Matrix.mul_assoc, traceLeft_kronecker_one_mul_comm, Matrix.mul_assoc, (h.kronecker isUnitary_one).conjTranspose_mul,
    Matrix.mul_one]

theorem trace_mul_traceLeft [DecidableEq ι] (M : Op κ) (ρ : Op (ι × κ)) :
    (M * traceLeft ρ).trace = ((1 : Op ι) ⊗ₖ M * ρ).trace := by rw [← traceLeft_one_kronecker_mul, trace_traceLeft]

theorem expectation_traceLeft [DecidableEq ι] (M : Op κ) (ρ : Op (ι × κ)) :
    expectation M (traceLeft ρ) = expectation ((1 : Op ι) ⊗ₖ M) ρ := congrArg Complex.re (trace_mul_traceLeft M ρ)

end Left

/-! ## A classical register beside a quantum one -/

variable [Fintype α] [DecidableEq α] [Fintype ι]

theorem trace_controlled (ρ : α → Op ι) : (controlled ρ).trace = ∑ a, (ρ a).trace := by simp [← sum_trace_branch]

theorem posSemidef_controlled {ρ : α → Op ι} (h : ∀ a, (ρ a).PosSemidef) : (controlled ρ).PosSemidef := by
  choose B hB using fun a => exists_eq_mul_conjTranspose (h a)
  simpa only [conjTranspose_controlled, controlled_mul, ← hB] using posSemidef_self_mul_conjTranspose (controlled B)

theorem isDensity_controlled {ρ : α → Op ι} (h : ∀ a, (ρ a).PosSemidef) (total : ∑ a, (ρ a).trace = 1) :
    IsDensity (controlled ρ) := ⟨posSemidef_controlled h, (trace_controlled ρ).trans total⟩

/-- Measure the first register, and then apply to the second a test that depends on the outcome. -/
theorem expectation_controlled (M : α → Op ι) (ρ : Op (α × ι)) :
    expectation (controlled M) ρ = ∑ a, expectation (M a) (branch ρ a) := by
  rw [expectation, ← sum_trace_branch, Complex.re_sum]
  refine sum_congr rfl fun a _ => congrArg (fun X : Op ι => X.trace.re) ?_
  ext i j
  exact controlled_mulVec M (fun r => ρ r (a, j)) (a, i)

end Shared.Quantum
