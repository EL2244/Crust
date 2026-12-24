import Shared.LinearAlgebra.Schatten

/-! # Three inequalities for traces of matrices -/

open Matrix
open scoped ComplexOrder

namespace GroupDiameter

variable {ι m : Type*} [Fintype m] [DecidableEq m]

/-- For a positive semidefinite matrix, the trace of a power is at most the power of the trace. -/
theorem re_trace_pow_le {A : Matrix m m ℂ} (hA : A.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (A ^ k).trace.re ≤ A.trace.re ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    exact ((hA.pow k).re_trace_mul_le_mul hA).trans (mul_le_mul_of_nonneg_right ih hA.re_trace_nonneg)

/-- Multiplying by a unitary matrix cannot raise the trace of a positive semidefinite one. -/
theorem re_trace_mul_unitary_le {A U : Matrix m m ℂ} (hA : A.PosSemidef) (hU : U ∈ unitaryGroup m ℂ) :
    (A * U).trace.re ≤ A.trace.re := by
  rw [trace_mul_comm]
  exact (re_trace_mul_le_traceNorm (opNorm_le_one_of_unitary hU) A).trans hA.traceNorm_eq.le

/-- Hölder's inequality (3), with every factor bounded by the largest: if `p r = 2 k`, then
`‖A₁ ⋯ A_r‖_p ^ p ≤ tr (Aᵢᴴ Aᵢ) ^ k` for some `i`. -/
theorem exists_schattenNorm_prod_le (A : ι → Matrix m m ℂ) {L : List ι} {p k : ℕ} (hk : k ≠ 0)
    (h : p * L.length = 2 * k) :
    ∃ i ∈ L, (L.map A).prod.schattenNorm p ^ p ≤ (((A i)ᴴ * A i) ^ k).trace.re := by
  classical
  have hL : L ≠ [] := by rintro rfl; simp at h; omega
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  obtain ⟨i, hi, largest⟩ := L.toFinset.exists_max_image (fun i => (A i).schattenNorm (2 * k))
    ⟨L.head hL, List.mem_toFinset.2 (L.head_mem hL)⟩
  have holder : (L.map A).prod.schattenNorm p ≤ (A i).schattenNorm (2 * k) ^ L.length := by
    refine (schattenNorm_list_prod_le (by simpa using hL) (by exact_mod_cast hp)).trans ?_
    rw [List.length_map, List.map_map, show (p * L.length : ℝ) = 2 * k by exact_mod_cast h]
    refine (List.prod_map_le_prod_map₀ _ (fun _ => (A i).schattenNorm (2 * k))
      (fun _ _ => schattenNorm_nonneg _ _) fun j hj => largest j (List.mem_toFinset.2 hj)).trans ?_
    simp
  refine ⟨i, List.mem_toFinset.1 hi, (pow_le_pow_left₀ (schattenNorm_nonneg _ _) holder p).trans ?_⟩
  rw [← pow_mul, mul_comm L.length, h]
  exact (schattenNorm_even_pow _ hk).le

end GroupDiameter
