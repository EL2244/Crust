import QuantumIdealCipher.SymbolicExecution.Sparse

/-! # The span of random words

The span of `m` random words and its orthogonal complement are both sparse. The paper takes a uniformly random subspace
of a fixed dimension. The span is easier to count with, and does as well. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Finset
variable {m n : ℕ}

def rowSpan (A : Fin m → Word n) : Submodule F2 (Word n) := LinearMap.range (combine A)

theorem exists_eq_one {v : Word m} (nonzero : v ≠ 0) : ∃ j, v j = 1 :=
  (Function.ne_iff.1 nonzero).imp fun j hj => (F2.eq_zero_or_one (v j)).resolve_left hj

/-- A function to which shifts can add any word takes each value equally often. -/
theorem sum_ind_eq_of_shift {X : Type} [AddCommGroup X] [Fintype X] (f : X → Word n) (shift : Word n → X)
    (hf : ∀ x g, f (x + shift g) = f x + g) (g : Word n) : ∑ x, ind (f x = g) = Fintype.card X / 2 ^ n := by
  have uniform := sum_mul_of_shift f shift hf (fun _ => 1) (fun _ _ => rfl) fun w => ind (w = g)
  simp only [one_mul] at uniform
  rw [eq_div_iff (by positivity), mul_comm, uniform]
  simp [ind_eq]

theorem sparse_rowSpan : Sparse (fun A : Fin m → Word n => rowSpan A) (2 ^ m / 2 ^ n) := by
  have union (A : Fin m → Word n) (g) : ind (g ∈ rowSpan A) ≤ ∑ v, ind (combine A v = g) := ind_le_sum id
  refine ⟨by positivity, fun g nonzero => ?_, ?_⟩
  · -- Each nonzero combination of the rows is uniformly distributed.
    have each (v : Word m) :
        ∑ A : Fin m → Word n, ind (combine A v = g) ≤ Fintype.card (Fin m → Word n) / 2 ^ n := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp only [map_zero, ind, ite_eq_right nonzero.symm, sum_const_zero]
        exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      obtain ⟨j, one⟩ := exists_eq_one hv
      refine (sum_ind_eq_of_shift (combine · v) (fun g i => Form.reg j i • g) (fun A g => ?_) g).le
      simp only [add_combine, combine_smul_word]
      simp [dotProduct, Form.reg_apply, one]
    refine (sum_le_sum fun A _ => union A g).trans (sum_comm.trans_le ((sum_le_sum fun v _ => each v).trans_eq ?_))
    generalize Fintype.card (Fin m → Word n) = size
    simp
    ring
  · have each (A : Fin m → Word n) : ∑ g, ind (g ∈ rowSpan A) ≤ 2 ^ m :=
      (sum_le_sum fun g _ => union A g).trans (sum_comm.trans_le (by simp [ind_eq]))
    refine sum_comm.trans_le ((sum_le_sum fun A _ => each A).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    generalize Fintype.card (Fin m → Word n) = size
    field_simp

/-- A nonzero word is orthogonal to all `m` rows with probability `2^(-m)`. -/
theorem sum_ind_mem_perp_rowSpan {g : Word n} (nonzero : g ≠ 0) :
    ∑ A : Fin m → Word n, ind (g ∈ (rowSpan A).perp) ≤ Fintype.card (Fin m → Word n) / 2 ^ m := by
  obtain ⟨i, one⟩ := exists_eq_one nonzero
  rw [← sum_ind_eq_of_shift (fun (A : Fin m → Word n) j => A j ⬝ᵥ g) (fun b j => Pi.single i (b j))
    (fun A b => funext fun j => by simp [one]) 0]
  exact sum_le_sum fun A _ => ind_mono fun orthogonal => funext fun j => orthogonal _ ⟨.reg j, combine_reg A j⟩

theorem sparse_perp_rowSpan (hm : m ≤ n) : Sparse (fun A : Fin m → Word n => (rowSpan A).perp) (2 / 2 ^ m) := by
  have each := @sum_ind_mem_perp_rowSpan m n
  generalize size : (Fintype.card (Fin m → Word n) : ℝ) = Z at each
  have nonneg : 0 ≤ Z / 2 ^ m := div_nonneg (size ▸ Nat.cast_nonneg _) (by positivity)
  have double : 2 / 2 ^ m * Z = 2 * (Z / 2 ^ m) := by ring
  refine ⟨by positivity, fun g nonzero => ?_, ?_⟩ <;> rw [size, double]
  · linarith [each nonzero]
  · -- The word zero is always in the subspace, which at most doubles the mean.
    have all (g : Word n) :
        ∑ A : Fin m → Word n, ind (g ∈ (rowSpan A).perp) ≤ (if g = 0 then Z else 0) + Z / 2 ^ m := by
      split_ifs with zero
      · simp only [zero, ind, zero_mem, ite_true, sum_const, card_univ, nsmul_eq_mul, size]
        linarith
      · linarith [each zero]
    have large : Z ≤ 2 ^ n * (Z / 2 ^ m) :=
      (mul_div_cancel₀ Z (by positivity)).ge.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm) nonneg)
    calc _ ≤ Z + 2 ^ n * (Z / 2 ^ m) := (sum_le_sum fun g _ => all g).trans (by simp [sum_add_distrib])
      _ ≤ _ := by linarith

end QuantumIdealCipher
