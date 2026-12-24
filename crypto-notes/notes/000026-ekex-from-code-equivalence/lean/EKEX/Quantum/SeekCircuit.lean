import EKEX.Quantum.Interference
import EKEX.Quantum.Math.ZeroAmplitude

/-! # The circuit that searches for a zero amplitude -/

noncomputable section
namespace EKEX
open Matrix Complexity Shared.Quantum
open scoped Kronecker
variable [Model] {X C : Type} [Register X] [Register C] {g q a : ℝ} {m r : ℕ}

/-- Each of the `r` steps runs the coin once forwards and once backwards. -/
theorem gives_seek {R : Oracle → X × C → Law Bool} (h : Gives g q R) (hot : OneHot C (m + 1)) (idle : C) (many : 256 ≤ m) (a0 : 0 < a)
    (ha : a ≤ 1) (enough : 2.2 * √m + 6 ≤ 1.00001 * (2 * r * a)) :
    ∃ R' : Oracle → X → Law C, Gives (r * (2 * g + 2 ^ 8 * q + 2 ^ 28 * (m + 1)) + 2 ^ 28 * (m + 1)) (q + (m + 1)) R' ∧
      ∀ H x l, idle ≠ l → (∀ c ≠ l, c ≠ idle → a ^ 2 ≤ (R H (x, c)).mass true) →
        0.7765 ≤ √((R' H x).mass l) + 2 * r * √((R H (x, l)).mass true) := by
  -- The idle coin is made to show true always.
  obtain ⟨W, _, w, N, h, short, law⟩ := h.bind (.of_circuit (hasCirc_gate or ((hot.bit idle).comp IsProj.id.fst.snd) IsProj.id.snd))
  obtain ⟨s, unit, finds⟩ := zero_amplitude idle hot.card many a0 ha enough
  obtain ⟨A, runs, creates⟩ := hot.preparation idle unit
  have start := (hot.creates (fun c => s c) (by simpa [IsState, normSq] using unit)).tensor (creates_ket w)
  have step : Reads (2 * g + 2 ^ 8 * q + 2 ^ 28 * (m + 1)) fun H x =>
      seekStep ((1 : Op C) ⊗ₖ proj (· = w)) (controlled fun c => N H (x, c) true) (tensor (fun c => s c) (ket w)) := by
    refine ((((h.reflection (hasCirc_gate (fun o _ => !o) IsProj.id.snd IsProj.id.snd)).uncurry.andThen start.reflection.reads).andThen
      (reads_reflectAt (X := X × C) w).uncurry).mono ?_).congr fun H x => congrArg₂ (· * ·) ?_ (congrArg _ ?_)
    · simp only [len_prod, len_bool, hot.len]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (len W), Nat.cast_nonneg (α := ℝ) m]
    · ext ⟨c, v⟩ ⟨c', v'⟩
      by_cases same : c = c' <;> simp [controlled_apply, Matrix.one_apply, same]
    · have other c : N H (x, c) false = 1 - N H (x, c) true := eq_sub_of_add_eq' ((Fintype.sum_bool _).symm.trans (h.isResolution H _).total)
      simp only [Finset.sum_filter, Fintype.sum_bool, other]
      ext ⟨c, v⟩ ⟨c', v'⟩
      by_cases same : c = c' <;> simp [controlled_apply, Matrix.one_apply, same]
  have repeated {c : ℝ} {U : Oracle → X → Op (C × W)} (once : Reads c U) (r : ℕ) : Reads (r * c) fun H x => U H x ^ r := by
    induction r with
    | zero => exact (runs_one.reads.mono (by simp)).congr fun _ _ => (pow_zero _).symm
    | succ r ih => exact ((ih.andThen once).mono (by push_cast; linarith)).congr fun _ _ => (pow_succ' _ _).symm
  obtain ⟨K, gives, outcome⟩ := Gives.of_unitary ((runs.kronecker (runs_one (α := W))).reads.andThen (repeated step r).conjTranspose) (idle, w)
  refine ⟨_, (gives.forget .refl).mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by rw [len_prod, hot.len]; push_cast; linarith),
    fun H x l ne others => ?_⟩
  have found := finds w (fun c => N H (x, c) true) (fun c => if c = idle then 1 else (R H (x, c)).mass true) l
    (fun c => (h.isResolution H _).isProjection true)
    (fun c => (law _ _ _).trans (by by_cases same : c = idle <;> simp [same, Law.bind_const, Law.mass_pure, Law.bind_pure])) ne (ite_eq_left rfl)
    (fun c other => by split_ifs with same; exacts [⟨pow_le_one₀ a0.le ha, le_rfl⟩, ⟨others c other same, Law.mass_le_one _ _⟩]) _ rfl
    (step.isIsometry H x)
  rw [ite_eq_right ne.symm, norm_braket_comm, braket_mulVec_left, braket_ket_left] at found
  refine found.trans (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl)
  rw [Law.mass_map, outcome, ← mulVec_mulVec, ← tensor_ket, kronecker_mulVec_tensor, creates, one_mulVec, ← outcomeProb_single]
  exact outcomeProb_mono _ fun _ same => congrArg Prod.fst same

end EKEX
