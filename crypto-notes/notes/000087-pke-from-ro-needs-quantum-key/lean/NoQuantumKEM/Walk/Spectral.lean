import Shared.LinearAlgebra.Projections
import Shared.Quantum.Mixed.Density

/-!
# The subspace of working keys

A test accepts a key `τ` with the probability `expectation V τ`, where `V` is its acceptance operator. We fix a
threshold `t`, and say that a key works if it is a superposition of eigenvectors of `V` with eigenvalues at least `t`.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {W : Type} [Fintype W] [DecidableEq W] {V : Op W}

/-- The paper's `Π_t`: the projection on the eigenvectors of `V` whose eigenvalues are at least `t`. -/
def working (t : ℝ) (V : Op W) : Op W := cfc (fun a => if t ≤ a then 1 else 0) V

/-- The number of those eigenvalues. -/
def workingDim (t : ℝ) (V : Op W) : ℝ := (working t V).trace.re

theorem isProjection_working (hV : V.IsHermitian) (t : ℝ) : IsStarProjection (working t V) := hV.isProjection_cfc _

theorem workingDim_eq (hV : V.IsHermitian) (t : ℝ) : workingDim t V = ∑ i, if t ≤ hV.eigenvalues i then 1 else 0 :=
  hV.re_trace_cfc _

theorem workingDim_nonneg (hV : V.IsHermitian) (t : ℝ) : 0 ≤ workingDim t V :=
  re_trace_nonneg (isProjection_working hV t).posSemidef

theorem workingDim_le_card (hV : V.IsHermitian) (t : ℝ) : workingDim t V ≤ Fintype.card W := by
  rw [workingDim_eq hV]
  calc _ ≤ ∑ _ : W, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = _ := by simp

/-- Fewer keys work at a higher threshold. -/
theorem posSemidef_working_sub (hV : V.IsHermitian) {s t : ℝ} (le : s ≤ t) :
    (working s V - working t V).PosSemidef := by
  rw [working, working, ← hV.cfc_sub]
  refine hV.posSemidef_cfc fun i => ?_
  by_cases above : t ≤ hV.eigenvalues i
  · rw [ite_eq_left above, ite_eq_left (le.trans above), sub_self]
  · rw [ite_eq_right above]
    split_ifs <;> norm_num

theorem antitone_workingDim (hV : V.IsHermitian) : Antitone (workingDim · V) := fun s t le => by
  simpa [workingDim, trace_sub] using re_trace_nonneg (posSemidef_working_sub hV le)

/-- Working keys pass the test with probability at least `t`. -/
theorem mul_workingDim_le (hV : V.IsHermitian) (t : ℝ) : t * workingDim t V ≤ expectation V (working t V) := by
  rw [workingDim_eq hV, expectation, working, hV.self_mul_cfc, mul_sum]
  refine le_of_le_of_eq (sum_le_sum fun i _ => ?_) (hV.re_trace_cfc _).symm
  split_ifs <;> linarith

theorem expectation_cfc_le (hV : V.IsHermitian) {f : ℝ → ℝ} {c : ℝ} (le : ∀ i, f (hV.eigenvalues i) ≤ c) {ρ : Op W}
    (hρ : ρ.PosSemidef) : expectation (cfc f V) ρ ≤ c * ρ.trace.re := by
  have gap : (cfc (fun a => c - f a) V).PosSemidef := hV.posSemidef_cfc fun i => sub_nonneg.2 (le i)
  rw [hV.cfc_sub, hV.cfc_const] at gap
  exact (expectation_mono_left gap hρ).trans_eq (by rw [expectation_smul_left, expectation_one_left])

/-- If some key passes the test with probability `t`, then some key works. -/
theorem one_le_workingDim (hV : V.IsHermitian) {t : ℝ} {τ : Op W} (hτ : IsDensity τ) (passes : t ≤ expectation V τ) :
    1 ≤ workingDim t V := by
  have := hτ.nonempty
  obtain ⟨i, largest⟩ := Finite.exists_max hV.eigenvalues
  have bound := expectation_cfc_le hV (f := fun a => a) largest hτ.posSemidef
  rw [hV.cfc_id, hτ.re_trace, mul_one] at bound
  rw [workingDim_eq hV]
  exact (ite_eq_left (passes.trans bound)).ge.trans <|
    single_le_sum (f := fun i => if t ≤ hV.eigenvalues i then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)
      (mem_univ i)

end NoQuantumKEM
