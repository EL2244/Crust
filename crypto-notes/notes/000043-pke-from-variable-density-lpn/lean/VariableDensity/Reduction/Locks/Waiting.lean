import VariableDensity.Reduction.Samples

/-!
# Waiting for a suitable sample

A copy is made from the first sample whose string at a given place is the guess or the dummy. This file treats the
waiting, for any test of suitability.
-/

noncomputable section
namespace VariableDensity
open Complexity

variable {Z W : Type} [Zero W] {μ : Law Z} {suitable : Z → Prop} [DecidablePred suitable] {f f' : Z → W}

/-- The value of `f` at the first suitable one among `n` samples from `μ`. It is zero if there is no such sample. -/
def waitFor (μ : Law Z) (suitable : Z → Prop) [DecidablePred suitable] (f : Z → W) : ℕ → Law W
  | 0 => .pure 0
  | n + 1 => μ.bind fun z => if suitable z then .pure (f z) else waitFor μ suitable f n

/-- A symmetry of the samples that turns `f` into `f'` makes the two results equal in law. -/
theorem waitFor_congr (π : Z → Z) (symmetry : μ.map π = μ) (keeps : ∀ z, suitable (π z) ↔ suitable z)
    (turns : ∀ z, suitable z → f (π z) = f' z) (n : ℕ) : waitFor μ suitable f n = waitFor μ suitable f' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (Law.bind · _) symmetry.symm).trans (μ.bind_congr fun z => ?_)
    exact ite_congr (propext (keeps z)) (fun found => congrArg _ (turns z found)) fun _ => ih

/-- The result is bad only if the first suitable sample is bad, or if none is found. -/
theorem waitFor_pr_le {bad : W → Prop} {θ : ℝ} (nonneg : 0 ≤ θ)
    (rare : (μ.pr fun z => suitable z ∧ bad (f z)) ≤ μ.pr suitable * θ) (n : ℕ) :
    (waitFor μ suitable f n).pr bad ≤ θ + (1 - μ.pr suitable) ^ n := by
  classical
  induction n with
  | zero => exact (Law.pr_le_one _ _).trans (by rwa [pow_zero, le_add_iff_nonneg_left])
  | succ n ih =>
    calc _ = (μ.pr fun z => suitable z ∧ bad (f z)) + (μ.pr fun z => ¬suitable z) * (waitFor μ suitable f n).pr bad := by
          rw [waitFor, Law.pr_bind, μ.pr_eq, μ.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
          exact μ.ex_congr fun z => by by_cases found : suitable z <;> simp [found, Law.pr_pure]
      _ ≤ μ.pr suitable * θ + (μ.pr fun z => ¬suitable z) * (θ + (1 - μ.pr suitable) ^ n) :=
          add_le_add rare (mul_le_mul_of_nonneg_left ih (μ.pr_nonneg _))
      _ = _ := by rw [Law.pr_not]; ring

/-- A circuit tests each sample, computes its value, and selects between that and the result of the later samples. -/
theorem fromSamples_waitFor [Bits Z] [Bits W] {s t c : ℕ} (test : HasCirc (fun z => if suitable z then (1 : F2) else 0) s)
    (value : HasCirc f t) (cost : s + t + 3 * len W < c) (n : ℕ) :
    FromSamples (fun μ => waitFor μ suitable f n) (n * c) := by
  suffices ∃ φ : (Fin n → Z) → W, HasCirc φ (n * c) ∧ ∀ μ, waitFor μ suitable f n = (μ.iid (Fin n)).map φ by
    obtain ⟨φ, small, eq⟩ := this
    simpa only [eq] using FromSamples.of_circuit (by simpa using Nat.le_mul_of_pos_right n (by omega)) small
  induction n with
  | zero => exact ⟨fun _ => 0, (IsProj.const _).hasCirc, fun μ => (Law.map_const _ _).symm⟩
  | succ n ih =>
    obtain ⟨later, small, eq⟩ := ih
    refine ⟨fun z => if suitable (z 0) then f (z 0) else later (Fin.tail z), ?_, fun μ => ?_⟩
    · have first : IsProj fun z : Fin (n + 1) → Z => z 0 := .apply 0
      have select := (test.comp_proj first).ite (value.comp_proj first) (small.comp_proj IsProj.id.tail)
      exact (select.congr fun z => by simp).mono (by rw [Nat.add_one_mul n c]; omega)
    · rw [waitFor, Law.iid, Law.pi_finCons, Law.bind_map]
      exact μ.bind_congr fun z => by by_cases found : suitable z <;> simp [found, eq]

end VariableDensity
