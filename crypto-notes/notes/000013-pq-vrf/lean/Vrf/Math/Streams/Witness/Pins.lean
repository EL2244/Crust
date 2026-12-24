import Vrf.Math.Streams.Weight
import Vrf.Math.Streams.Rare
/-! # Pins, instances and controls for the samplers on strings -/
noncomputable section
namespace Vrf.Streams.Witness
open Classical Common Finset
open scoped ENNReal

instance : Nonempty (Swap (Bool × Bool) Bool) := ⟨⟨fun s a => (a, s.2), fun s _ => s.1, fun _ _ => rfl, fun _ _ => rfl⟩⟩
/-- Writing one bit over both entries is no swap, and its result is not uniform. -/
theorem no_swap : (¬ ∃ W : Swap (Bool × Bool) Bool, ∀ s a, W.fill s a = (a, a)) ∧
    ((unif (Bool × Bool)).bind fun _ => (unif Bool).map fun a => (a, a)) ≠ unif (Bool × Bool) := by
  refine ⟨fun ⟨W, h⟩ => ?_, fun h => ?_⟩
  · have := W.fill_fill (true, false) true
    rw [h] at this; simp at this
  · have := congrArg (· (true, false)) h
    simp [PMF.map_apply] at this
    exact ENNReal.inv_ne_zero.2 (by simp) this.symm
/-- Each ternary vector with `w` nonzero entries has mass 1/(C(n, w)·2^w), and no other vector has any. -/
theorem weighted_pin {n w : ℕ} (h : w ≤ n) (v : Fin n → ℤ) : weighted n w v * (n.choose w * 2 ^ w : ℕ) =
    if #{i | v i ≠ 0} = w ∧ ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1 then 1 else 0 := by
  rw [← chain_eq_weighted h, chain_apply n w h, ind, Fits]; congr
/-- Two runs on words below 16. -/
theorem picks_runs : picks 8 4 2 ![7, 15, 4, 0] = ![-1, 0, 1, 0] ∧ picks 8 4 2 ![8, 14, 15, 14] = ![0, 0, -1, 1] := by decide
/-- On 256 words of 32 bits the sampler for weight 60 is within 2^-23 of uniform. -/
theorem picks_close : statDist ((each 256 fun _ => (unif (Fin (2 ^ 32))).map Fin.val).map (picks (2 ^ 31) 256 60)) (weighted 256 60) ≤ 1 / 2 ^ 23 :=
  (statDist_picks (by norm_num) (by norm_num)).trans (by norm_num)
/-- The error cannot be dropped: on words of one bit the sampler never gives (0, 1). -/
theorem picks_inexact : 1 / 4 ≤ statDist ((each 2 fun _ => (unif (Fin 2)).map Fin.val).map (picks 1 2 1)) (weighted 2 1) := by
  have a : ((each 2 fun _ => (unif (Fin 2)).map Fin.val).map (picks 1 2 1)) ![0, 1] = 0 := by
    rw [← mean_ind_eq, mean_map, mean_ind_eq_zero]
    intro u hu e
    rw [PMF.mem_support_iff, each_apply, prod_ne_zero_iff] at hu
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 (hu 0 (mem_univ _))
    have := congrFun e 0
    simp only [picks, Fin.cons_zero, ← hb] at this
    clear hb; revert this b; decide
  have b := weighted_pin (n := 2) (w := 1) (by norm_num) ![0, 1]
  rw [if_pos (by decide)] at b
  have c := congrArg ENNReal.toReal b
  have d := (neg_le_abs _).trans (abs_apply_sub_le ((each 2 fun _ => (unif (Fin 2)).map Fin.val).map (picks 1 2 1)) (weighted 2 1) ![0, 1])
  rw [a] at d
  norm_num at c d ⊢
  linarith
/-- Of 400 tries that fail one time in eight, fewer than 100 succeed with chance at most 2^-200, and that chance is not zero. -/
theorem few_toy : let bad := (each 400 fun _ => unif (Fin 8)).toOuterMeasure {y | #{j | y j ≠ 0} < 100}
    bad ≤ 2⁻¹ ^ 200 ∧ bad ≠ 0 := by
  refine ⟨?_, event_ne_zero_iff.2 ⟨0, by simp, by simp [each_apply]⟩⟩
  have := few (unif (Fin 8)) (· ≠ 0) (r := 1 / 8) (by norm_num) (by
    rw [show {a : Fin 8 | ¬ a ≠ 0} = {0} by ext; simp, PMF.toOuterMeasure_apply_singleton, unif_apply, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]; simp) (N := 400) (n := 100) (t := 200) (by norm_num)
  convert this
end Vrf.Streams.Witness
