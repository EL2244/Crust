import Quantum.Lift.Proof.Played
import Vrf.Core.Statement.Laws
/-! # Work -/
noncomputable section
namespace Vrf.Core.Proof
open Finset Real

theorem work_nonneg (q d c : ℝ) : 0 ≤ work q d c := sq_nonneg _
theorem sqrt_work {q d c ε : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hc : 0 ≤ c) : √(work q d c * ε) = √(c * ε) + 2 * √(q * d * ε) := by
  rw [sqrt_mul (work_nonneg ..), work, sqrt_sq (by positivity), sqrt_mul hc, sqrt_mul (mul_nonneg hq hd)]; ring
theorem work_eq {q d c : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hc : 0 ≤ c) : work q d c = c + 4 * (√c * √(q * d)) + 4 * (q * d) := by
  have := sq_sqrt hc; have := sq_sqrt (mul_nonneg hq hd); unfold work; nlinarith
theorem works : Laws.Works := by
  refine ⟨fun q d c q' d' c' hq hd h1 h2 h3 => ?_, fun q d c hq hd hc => ⟨?_, ?_, ?_, fun ε hε => ⟨sqrt_work hq hd hc, ?_⟩⟩,
    fun ι s q c ε d hq hc hε hd => ?_⟩
  · have := hq.trans h1
    unfold work; gcongr
  · simp [work, sq_sqrt hc]
  · simp [work, sq_sqrt hc]
  · rw [work_eq hq hd le_rfl]; simp; ring
  · rw [sqrt_work hq hd hc]
    have h0 : 0 ≤ c * ε := mul_nonneg hc hε
    rcases le_total (c * ε) 1 with h | h
    · refine (min_le_right _ _).trans ?_
      have : c * ε ≤ √(c * ε) := le_sqrt_of_sq_le (by nlinarith)
      linarith
    · refine (min_le_left _ _).trans ?_
      have : 1 ≤ √(c * ε) := le_sqrt_of_sq_le (by simpa using h)
      have := sqrt_nonneg (q * d * ε)
      linarith
  · intro W
    have a : ∑ i ∈ s, work (q i) d (c i) ≤ W := by
      have cs := sum_sqrt_mul_sqrt_le s hc (g := fun i => q i * d) fun i => mul_nonneg (hq i) hd
      simp only [W, work_eq (hq _) hd (hc _), work_eq (sum_nonneg fun i _ => hq i) hd (sum_nonneg fun i _ => hc i),
        sum_add_distrib, ← mul_sum, sum_mul]
      linarith
    refine ⟨a, ?_⟩
    simp only [sqrt_mul (work_nonneg ..)]
    refine (sum_sqrt_mul_sqrt_le s (fun i => work_nonneg ..) hε).trans ?_
    rw [sqrt_mul (work_nonneg ..)]; gcongr
theorem noQuery : Laws.NoQuery := fun _ _ _ _ o h P H p hp => by
  obtain ⟨A, c, -, e⟩ := Quantum.Lifting.classicalPlays _ _ _ _ o p 1 h hp
  exact e ▸ H A c
end Vrf.Core.Proof
