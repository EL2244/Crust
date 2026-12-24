import Froberg.Dual.Semicontinuity
/-!
# Higman linearization

Step 1 of Proposition 8.2. A vector φ in the kernel of Yᵏ gives the sequence φ, Yφ, Y²φ, … in the kernel of one
matrix, whose entries are combinations of the variables and of the shift of sequences.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {σ : Type}

/-- The space of maps on sequences that is spanned by the shift and the variables. -/
def linearization (v : σ → End F M) : Option σ → End F (ℕ → M)
  | none => LinearMap.funLeft F M (· + 1)
  | some i => diag ℕ (v i)

theorem linearization_none (v : σ → End F M) (φ : ℕ → M) (j : ℕ) : linearization v none φ j = φ (j + 1) := rfl

theorem linearization_some (v : σ → End F M) (i : σ) (φ : ℕ → M) (j : ℕ) :
    linearization v (some i) φ j = v i (φ j) := rfl

/-- The sequence of the images of a vector under the powers of `Y`. -/
def powersOf {W : Type} (Y : End F (W → M)) : (W → M) →ₗ[F] (W → ℕ → M) :=
  .pi fun w => .pi fun j => .proj w ∘ₗ (Y ^ j)

theorem powersOf_apply {W : Type} (Y : End F (W → M)) (φ : W → M) (w : W) (j : ℕ) :
    powersOf Y φ w j = (Y ^ j) φ w := rfl

variable [Fintype σ]

theorem const_mul_matrixOf {ρ : ℕ} (D : Matrix (Fin ρ) (Fin ρ) F) (c : σ → Matrix (Fin ρ) (Fin ρ) F) (v : σ → End F M)
    (φ : Fin ρ → M) (a : Fin ρ) : ∑ b, D a b • matrixOf c v φ b = ∑ i, ∑ b, (D * c i) a b • v i (φ b) := by
  simp only [matrixOf_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- If a matrix is a constant multiple of "the shift minus Y", then it annihilates the sequence φ, Yφ, Y²φ, …. -/
theorem powersOf_mem_kernel {ρ : ℕ} {c : Option σ → Matrix (Fin ρ) (Fin ρ) F}
    {c' : σ → Matrix (Fin ρ) (Fin ρ) F} (h : ∀ i, c none * c' i = -c (some i)) (v : σ → End F M)
    (φ : Fin ρ → M) : matrixOf c (linearization v) (powersOf (matrixOf c' v) φ) = 0 := by
  funext a j
  rw [matrixOf_apply, Fintype.sum_option]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, linearization_none, linearization_some,
    powersOf_apply, pow_succ', End.mul_apply]
  rw [const_mul_matrixOf]
  simp only [h, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
  exact neg_add_cancel _

theorem matrixOf_pow_mem {ρ : ℕ} (c : σ → Matrix (Fin ρ) (Fin ρ) F) (v : σ → End F M)
    {T : Submodule F M} {φ : Fin ρ → M} (h : φ ∈ vectors (Fin ρ) T) (j : ℕ) :
    (matrixOf c v ^ j) φ ∈ vectors (Fin ρ) (lowerBy v j T) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [pow_succ', End.mul_apply]; exact matrixOf_mem c v (fun i m hm => mem_lowerOnce v i hm) ih

/-- By semicontinuity, the coefficient of the shift may be taken invertible without enlarging the kernel. The matrix
is then a constant multiple of "the shift minus Y". -/
theorem exists_shift_minus_matrix [Infinite F] (v : σ → End F M) (E : Submodule F (ℕ → M)) [FiniteDimensional F E]
    {ρ : ℕ} (c : Option σ → Matrix (Fin ρ) (Fin ρ) F) :
    ∃ (c' : Option σ → Matrix (Fin ρ) (Fin ρ) F) (Y : σ → Matrix (Fin ρ) (Fin ρ) F),
      (∀ i, c' none * Y i = -c' (some i)) ∧ dim (vectors (Fin ρ) E ⊓ LinearMap.ker (matrixOf c' (linearization v))) ≤
        dim (vectors (Fin ρ) E ⊓ LinearMap.ker (matrixOf c (linearization v))) := by
  obtain ⟨s, smaller, regular⟩ := ((eventually_dim_ker_le (vectors (Fin ρ) E)
    (fun s : F => matrixOf c (linearization v) + s • matrixOf (fun _ => 1) (linearization v)) (.line _ _) 0).and
    (-c none).finite_spectrum.eventually_cofinite_notMem).exists
  rw [zero_smul, add_zero, ← matrixOf_smul, ← matrixOf_add] at smaller
  have invertible : IsUnit (c none + s • 1) := by
    simpa [Algebra.algebraMap_eq_smul_one, add_comm] using spectrum.notMem_iff.1 regular
  choose Y hY using fun i => invertible.dvd (a := -(c (some i) + s • 1))
  exact ⟨c + s • fun _ => 1, Y, fun i => (hY i).symm, smaller⟩

/-- The source of the linearization: sequences of length `k` that begin in `T` and go on among its images. -/
noncomputable def sequences (v : σ → End F M) (T : Submodule F M) (k : ℕ) : Submodule F (ℕ → M) :=
  supportedOn (Finset.range k) ((Finset.range k).sup fun j => lowerBy v j T) ⊓
    T.comap (LinearMap.proj 0 : (ℕ → M) →ₗ[F] M)

instance (v : σ → End F M) (T : Submodule F M) [FiniteDimensional F T] (k : ℕ) :
    FiniteDimensional F (sequences v T k) := by rw [sequences]; infer_instance

/-- If Yᵏ φ = 0, then φ, Yφ, Y²φ, … is such a sequence. -/
theorem powersOf_mem_sequences {ρ k : ℕ} (c : σ → Matrix (Fin ρ) (Fin ρ) F) (v : σ → End F M) {T : Submodule F M}
    {φ : Fin ρ → M} (hφ : φ ∈ vectors (Fin ρ) T) (killed : (matrixOf c v ^ k) φ = 0) :
    powersOf (matrixOf c v) φ ∈ vectors (Fin ρ) (sequences v T k) := fun w hw => by
  have ends (j) (hj : j ∉ Finset.range k) : powersOf (matrixOf c v) φ w j = 0 :=
    congrFun (Module.End.pow_map_zero_of_le (not_lt.1 (mt Finset.mem_range.2 hj)) killed) w
  refine ⟨⟨fun j => ?_, ends⟩, matrixOf_pow_mem c v hφ 0 w hw⟩
  by_cases hj : j ∈ Finset.range k
  · exact Finset.le_sup (f := fun j => lowerBy v j T) hj (matrixOf_pow_mem c v hφ j w hw)
  · rw [ends j hj]
    exact Submodule.zero_mem _

end Froberg.Dual
