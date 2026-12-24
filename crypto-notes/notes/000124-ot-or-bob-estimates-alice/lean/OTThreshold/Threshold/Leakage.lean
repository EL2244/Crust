import OTThreshold.Threshold.Clues

/-! # Leakage (Definition 10.2)

In a binary symmetric channel, neither view says anything about the noise. The leakage measures how far a source is from
that. It is a distance between joint laws, so a value of the noise counts only as much as it is likely. This differs from
the paper, and is why distilling too deeply does no harm: the clues add up, but the noise `1` becomes rare much faster. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity

variable {Ω V ι : Type} {μ : Law Ω} {noise : Ω → Attempt} {view : Ω → V} {p : F2 → ℝ} {c ℓ : ℝ}

/-- Up to the statistical distance `ℓ`, the view tells nothing about the noise except whether the attempt has failed. -/
def LeakageLE (μ : Law Ω) (noise : Ω → Attempt) (view : Ω → V) (ℓ : ℝ) : Prop :=
  ∃ Q : Bool → Law V, Close ℓ (μ.map fun ω => (noise ω, view ω)) ((μ.map noise).bind fun w => (Q w.isSome).map (w, ·))

theorem Clue.leakageLE (h : Clue μ noise view p c) (hℓ : 0 ≤ ℓ) (small : p 1 ^ 2 * (2 * c) ≤ ℓ ^ 2) :
    LeakageLE μ noise view ℓ := by
  obtain ⟨P, close, given⟩ := id h
  let failed : Law V := (μ.cond (noise · = none)).map view
  have noise_first : (μ.map fun ω => (noise ω, view ω)) = (μ.map noise).bind fun w => (w.elim failed P).map (w, ·) :=
    Law.ext' fun φ => by
      rw [Law.ex_bind, h.ex_noise, Law.ex_map, ex_by_noise μ noise fun w ω => φ (w, view ω), given 0 fun v => φ (some 0, v),
        given 1 fun v => φ (some 1, v), ← Law.pr_mul_ex_cond, h.pr_none]
      rfl
  -- Draw the view as if the noise were always `0`.
  refine ⟨fun success => bif success then P 0 else failed, ?_⟩
  rw [noise_first]
  refine (Close.bind_ex _ fun w => (close_statDist _ _).map _).mono ?_
  suffices p 1 * statDist (P 0) (P 1) ≤ ℓ by rw [h.ex_noise]; simpa [statDist_comm (P 1)]
  refine le_of_pow_le_pow_left₀ two_ne_zero hℓ (le_trans ?_ small)
  rw [mul_pow]
  gcongr
  linarith [statDist_sq_le_two_mul_hellingerSq (P 0) (P 1)]

/-- A test on several successful samples has a small mean, if it changes sign when their noises are permuted. -/
theorem LeakageLE.ex_le_of_odd [Fintype ι] (h : LeakageLE μ noise view ℓ) (F : (ι → Attempt) → (ι → V) → ℝ)
    (bounded : ∀ w v, |F w v| ≤ 1) (failure : ∀ w v i, w i = none → F w v = 0) {σ : ι → ι} (hσ : σ.Injective)
    (odd : ∀ w v, F (fun i => w (σ i)) v = -F w v) :
    ((μ.iid ι).ex fun s => F (fun i => noise (s i)) fun i => view (s i)) ≤ 2 * Fintype.card ι * ℓ := by
  obtain ⟨Q, close⟩ := h
  -- Without leakage the views are independent of the noises, and the mean is zero by symmetry.
  have independent (w : ι → Attempt) : (Law.pi fun i => Q (w i).isSome).ex (F w) = ((Q true).iid ι).ex (F w) := by
    by_cases success : ∀ i, (w i).isSome
    · simp only [success]
    · obtain ⟨i, failed⟩ := not_forall.1 success
      rw [funext fun v => failure w v i (by simpa using failed), Law.ex_const, Law.ex_const]
  generalize μ.map noise = ν at close
  have symmetric := congrArg (Law.ex · fun w => ((Q true).iid ι).ex fun v => F w v) (Law.pi_map_comp (fun _ => ν) hσ)
  simp only [Law.ex_map, odd, Law.ex_neg] at symmetric
  have near := (close.iid ι).abs_ex_sub_le_mul (φ := fun s => F (fun i => (s i).1) fun i => (s i).2)
    (fun _ => (abs_le.1 (bounded _ _)).1) fun _ => (abs_le.1 (bounded _ _)).2
  simp only [Law.iid, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map, independent] at near symmetric
  linarith [(abs_le.1 near).2]

end OTThreshold.Amp
