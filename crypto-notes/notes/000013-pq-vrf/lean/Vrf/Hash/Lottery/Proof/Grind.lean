import Vrf.Hash.Lottery.Proof.Verify
import Vrf.Hash.Lottery.Statement.Broken
/-! # Earlier beacons choose the position -/
namespace Vrf.Hash.Lottery
open Terms
theorem grinds : Grinds := fun T out a β t n he hn ht h h0 => by
  choose b0 hb0 using fun p k => (h p k).1
  choose b1 hb1 using fun p k => (h p k).2
  let w := t / T.window
  let β' : Beacons := fun k => if k = t then β t else
    if k < w * T.window + n then b0 (T.position w (k - w * T.window)) (ix k) else b1 (T.position w n) (ix k)
  have d : w * T.window + t % T.window = t := Nat.div_add_mod' ..
  have l := Nat.mod_lt t T.window_pos
  have key (j) (hj : w * T.window + j ≤ t) : T.Reach (T.skipOf out a β') (T.start w) ⟨w * T.window + j, min j n⟩ := by
    induction j with
    | zero => rw [Nat.zero_min]; exact .refl
    | succ j ih =>
      have r := Reach.step (ih (by omega))
      have ww : (w * T.window + j) / T.window = w := by
        rw [Nat.mul_comm, Nat.mul_add_div T.window_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have c := T.next_cases ⟨w * T.window + j, min j n⟩ (T.skipOf out a β' ⟨w * T.window + j, min j n⟩)
      simp only [ends, wends, he, ww, Nat.div_one, Nat.mul_one, Nat.add_mul, Nat.one_mul] at c
      by_cases k : j < n
      · have g : T.skipOf out a β' ⟨w * T.window + j, min j n⟩ = 0 := by
          simp only [skipOf, input, he, ww, Nat.div_one, β', if_neg (show w * T.window + j ≠ t by omega),
            if_pos (Nat.add_lt_add_left k _), Nat.add_sub_cancel_left, min_eq_left k.le, hb0]
        rw [g] at r c
        rcases c with c | c | c
        · have := c.2; rw [if_pos (by omega)] at this; omega
        · rwa [c.1, show min j n + 1 = min (j + 1) n by omega] at r
        · omega
      · have g : T.skipOf out a β' ⟨w * T.window + j, min j n⟩ ≠ 0 := by
          simp only [skipOf, input, he, ww, Nat.div_one, β', if_neg (show w * T.window + j ≠ t by omega),
            if_neg (show ¬ w * T.window + j < w * T.window + n by omega), min_eq_right (not_lt.1 k)]
          exact hb1 _ _
        rcases c with c | c | c
        · have := c.2; rw [if_neg (by omega)] at this; omega
        · omega
        · rwa [c.1, show min j n = min (j + 1) n by omega] at r
  have r := key (t % T.window) d.le
  rw [d, min_eq_right ht] at r
  refine ⟨β', if_pos rfl, out (T.input a β' true ⟨t, n⟩), T.candidate_iff.2 ⟨rfl, rfl, _, r, rfl, ?_⟩⟩
  have : T.skipOf out a β' ⟨t, n⟩ = 0 := by simpa only [skipOf, input, he, Nat.div_one, β', if_true] using h0
  rw [this]; exact T.lands_eq.2 ⟨T.lt_ends _, rfl⟩
end Vrf.Hash.Lottery
