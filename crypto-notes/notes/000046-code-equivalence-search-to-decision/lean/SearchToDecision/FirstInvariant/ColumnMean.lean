import SearchToDecision.Invariants.ColumnOperations

/-!
# The average over column operations is a mean of orthogonal projections

So it is self-adjoint, preserves the mean, and has `‖M f‖² ≤ ⟨f, M f⟩`.
-/

noncomputable section
namespace SearchToDecision

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [DecidableEq ι] [Nonempty ι] (f g : Matrix ρ ι F → ℝ)

theorem mean_mul_columnMean_eq :
    𝔼 Y, f Y * columnMean g Y = 𝔼 i : ι, 𝔼 j : ι, 𝔼 c : F, 𝔼 Y, f Y * g (Y * columnOp (i, j, c)) := by
  simp only [columnMean, ← Law.ex_const_mul]
  rw [Law.ex_comm]
  simp only [ex_unif_pair]

theorem mean_mul_columnMean : 𝔼 Y, f Y * columnMean g Y = 𝔼 Y, g Y * columnMean f Y := by
  rw [mean_mul_columnMean_eq, mean_mul_columnMean_eq]
  refine Law.ex_congr _ fun i => Law.ex_congr _ fun j => ?_
  rw [← mean_neg]
  refine Law.ex_congr _ fun c => ?_
  rw [← mean_mul_unit (isUnit_columnOp (i, j, c))]
  simp only [mul_columnOp_neg, mul_comm (g _)]

theorem mean_columnMean : 𝔼 Y, columnMean f Y = 𝔼 Y, f Y := by
  have one (Y : Matrix ρ ι F) : columnMean (fun _ => 1) Y = 1 := Law.ex_const ..
  simpa only [one, one_mul, mul_one] using mean_mul_columnMean (fun _ => 1) f

theorem mean_iterate_columnMean (n : ℕ) : 𝔼 Y, (columnMean^[n] f) Y = 𝔼 Y, f Y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', mean_columnMean, ih]

theorem mean_sq_columnMean_le : 𝔼 Y, columnMean f Y ^ 2 ≤ 𝔼 Y, f Y * columnMean f Y := by
  rw [mean_mul_columnMean_eq]
  calc _ ≤ 𝔼 Y : Matrix ρ ι F, 𝔼 i : ι, 𝔼 j : ι, (𝔼 c : F, f (Y * columnOp (i, j, c))) ^ 2 := Law.ex_mono _ fun Y => by
        simp only [columnMean, ex_unif_pair]
        exact (Law.ex_sq_le ..).trans (Law.ex_mono _ fun i => Law.ex_sq_le ..)
    _ = _ := (Law.ex_comm ..).trans <| Law.ex_congr _ fun i => (Law.ex_comm ..).trans <| Law.ex_congr _ fun j => by
        rw [mean_sq_orbit_mean (fun (Y : Matrix ρ ι F) (c : F) => Y * columnOp (i, j, c))
          (fun Y => by ext; simp [mul_columnOp_apply]) fun Y => mul_columnOp_add Y i j, Law.ex_comm]
        simp only [Law.ex_const_mul]

omit [Fintype ρ] in
theorem iterate_columnMean_nonneg {f : Matrix ρ ι F → ℝ} (nonneg : ∀ Y, 0 ≤ f Y) (n : ℕ) : ∀ Y, 0 ≤ (columnMean^[n] f) Y := by
  induction n generalizing f with
  | zero => exact nonneg
  | succ n ih => exact ih fun Y => Law.ex_nonneg _ _ fun _ => nonneg _

theorem Machine.Invariant.iterate_columnMean [Complexity.Bits F] [DecidableEq ρ] {M : Machine F} [M.Fits ρ] [M.Fits ι]
    {y : Matrix ρ ι F → ℝ} {B : Finset ι} {s : ℝ} (hy : M.Invariant y B s) (n : ℕ) :
    M.Invariant (columnMean^[n] y) B (s + n) := by
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]; exact ih.columnMean

end SearchToDecision
