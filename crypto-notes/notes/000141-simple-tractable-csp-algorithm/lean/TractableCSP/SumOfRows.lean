import TractableCSP.Tables

/-!
# For linear equations, add up the rows (Section 2.1)

If the constraints are linear equations modulo p, then the sum of the rows of a table whose mistakes cancel is a solution.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

/-- The sum of the rows lies in every affine subspace R on which the mistakes cancel. -/
theorem Table.Supported.sum_mem {V : Type} {p : ℕ} {ν : Table p fun _ : V => ZMod p} {C : Finset V} {R : Set (V → ZMod p)}
    (supported : ν.Supported C R) (nonempty : R.Nonempty) (depends : ∀ {x y}, Agree C x y → x ∈ R → y ∈ R)
    (affine : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R) : ∑ i, ν.row i ∈ R := by
  obtain ⟨base, mem⟩ := nonempty
  -- Replace every row that lies outside R by a fixed member of R. The new rows add up to a member of R.
  let mend (x : V → ZMod p) := if x ∈ R then x else base
  have mended (s : Finset ν.Row) : base + ∑ i ∈ s, (mend (ν.row i) - base) ∈ R := by
    induction s using Finset.induction_on with
    | empty => simpa using mem
    | insert i s new ih =>
      rw [sum_insert new, add_left_comm]
      exact affine _ (by unfold mend; split_ifs <;> assumption) _ mem _ ih
  refine depends (fun v hv => ?_) (mended univ)
  -- On C the sum has not changed, since only mistakes were replaced.
  have unchanged := supported.sum_eq_zero (fun x => mend x v - x v) (fun x y (agree : Agree C x y) => by
    simp only [mend, ite_apply, agree v hv, Iff.intro (depends agree) (depends agree.symm)]) fun x mem => by simp [mend, mem]
  simpa [ν.total, sub_eq_zero] using unchanged

end TractableCSP
