import ParityThreshold.Subcube.Dial
import ParityThreshold.Threshold

/-!
# The idea, for weights ±1 (Section 2.1)

When all the weights have the same size, one dial for each gate is enough. A narrow margin lets every bit turn a dial, and the
total degree is too low for that to happen at every input. The proof of Theorem 1.2 does not use this file.
-/

namespace ParityThreshold

open Finset Cube Real InnerProductGeometry

/-- If `m` gates have weights `±1`, and `k` is well below `n / m`, then at some input all the margins exceed `k`. -/
theorem exists_wide_margins {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 54 * m * k ≤ n) (w : Fin m → Fin n → ℝ)
    (c : Fin m → ℝ) (hw : ∀ g i, |w g i| = 1) : ∃ x, ∀ g, k < |weightedSum (w g) x - c g| := by
  by_contra! narrow
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let P (g : Fin m) (x : Fin n → Bool) := dial (k / 2) (10 * k) (weightedSum (w g) x - c g)
  -- At every input, every bit turns the dial of a gate whose margin is narrow.
  have all (x i) : 3 / 4 ≤ univ.sup' univ_nonempty fun g => sin (angle (P g x) (P g (flipAt i x))) ^ 2 := by
    obtain ⟨g, near⟩ := narrow x
    refine le_sup'_of_le _ (mem_univ g) (dial_turns (by omega) (by positivity) (by linarith) ?_)
    rw [sub_sub_sub_cancel_right, abs_weightedSum_flipAt, hw]
    push_cast
    linarith
  -- But on average only `O(m k)` bits turn any dial.
  have few := few_bits_turn P _ (fun g => degreeLE_dial ((degreeLE_weightedSum (w g)).sub (degreeLE_const (c g) 1)) _ _)
    (W := fun x => ∏ g, ‖P g x‖ ^ 2) (fun x => prod_pos fun g _ => by rw [norm_dial_sq]; positivity) fun _ => rfl
  have bound := (Law.ex_mono _ fun x => sum_le_sum fun i _ => all x i).trans few
  simp only [Law.ex_const, Nat.cast_sum, sum_const, card_fin, nsmul_eq_mul] at bound
  have pos : (0 : ℝ) < m * k := by positivity
  rify at hn bound
  linarith

end ParityThreshold
