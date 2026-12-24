import CommitFirst.CarryUniquenessTest
import CommitFirst.GateSoundness
import LayoutCheckers.GateTableCompleteness
import Mathlib.Data.Nat.Bitwise
/-! For one call: any IO words extend by carry words that meet all adder rows. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks
theorem carry_ex {b d} (h : gateF b d = true) (g : carOk b d = true) (Z : Nat → K) :
    ∃ Wk : Nat → K, (∀ u, 44 ≤ u → u < 128 → Wk u = Z u) ∧ ∀ p < 10752, rowF b d Wk p = false := by
  simp only [gateF, carOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h g
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
  replace h := h.1
  generalize invT _ _ = iv, List.foldl _ _ adders = S at *
  obtain ⟨n, c⟩ : ∃ n, 6400 ≤ n := ⟨_, Nat.le_refl _⟩
  obtain ⟨e, a, k, r⟩ := tri_ok _ _ (e := (evN (bitF b d Z) · n)) (fun _ _ => evN_xor ..) g1
  obtain ⟨Wk, w1, w2⟩ : ∃ Wk : Nat → K, (∀ u, 44 ≤ u → u < 128 → Wk u = Z u) ∧ ∀ i, (Wk (cw (i / 64))).getLsbD (i % 64) = e (2 ^ (22784 + wd b (d.o + i))) :=
    ⟨fun u => if 44 ≤ u ∧ u < 128 then Z u else (BitVec.ofBoolListLE ((List.range 64).map fun i => e (2 ^ (22784 + wd b (d.o + (64 * (if u < 44 then u else u - 84) + i)))))).cast (by simp),
      fun u p q => if_pos ⟨p, q⟩, fun i => by
        have : 64 * (if cw (i / 64) < 44 then cw (i / 64) else cw (i / 64) - 84) + i % 64 = i := by unfold cw; split_ifs <;> omega
        simp only [if_neg (show ¬ (44 ≤ cw (i / 64) ∧ cw (i / 64) < 128) by unfold cw; split <;> omega), BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD,
          List.getElem?_map, List.getElem?_range (Nat.mod_lt i (show 0 < 64 by omega)), Option.map_some, Option.getD_some, this]⟩
  obtain ⟨e', V⟩ := val_ex b d Wk
  have vw : ∀ k < 71, 44 ≤ k → 44 ≤ vwd k := by decide +kernel
  have eb : ∀ j < 40000, S.testBit j = true → e (2 ^ j) = e' (2 ^ j) := fun j l s => by
    rcases g3 j l s with q | ⟨q1, q2, q3, q4⟩
    · have := V.b (c := j + 4097) (by omega) (by omega)
      rw [if_pos (by omega), Nat.add_sub_cancel] at this
      have x : ∀ W : Nat → K, xr ((List.range 10432).map fun i => 6400 + wd b (d.o + i) = j && (W (cw (i / 64))).getLsbD (i % 64)) = false := fun W => xr_false _ fun a m => by
        obtain ⟨k, p, rfl⟩ := List.mem_map.1 m
        rw [decide_eq_false (by omega)]; rfl
      rw [this, k _ (sub_iff.2 fun i p => by rw [Nat.testBit_two_pow] at p; rw [Nat.testBit_two_pow_sub_one, ← of_decide_eq_true p]; exact decide_eq_true q), evN_pow,
        decide_eq_true (by omega), Bool.true_and, bitF, bitF, x, x]
      by_cases u : 44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 64
      · rw [w1 _ (vw _ u.2.1 u.1) (by omega)]
      · simp only [decide_eq_false u, Bool.false_and]
    · have := V.b (c := j - 12287) (by omega) (by omega)
      rw [if_neg (by omega), Nat.sub_add_cancel (by omega)] at this
      rw [this, bitF, xr_one (i := iv.getD (j - 22784) 0) _ fun i p q => by
        rw [decide_eq_false fun z => q (by rw [← g2 i p (by omega), show wd b (d.o + i) = j - 22784 by omega])]; rfl,
        w2, q4, decide_eq_true q3, decide_eq_true (by omega), decide_eq_false (p := 44 ≤ _ ∧ _) (by omega), show 22784 + (j - 22784) = j by omega]
      simp
  have ee : ∀ m, m &&& S = m ∧ m >>> 40000 = 0 → e m = e' m := fun m ⟨p, q⟩ => by
    generalize 40000 = N at *
    rw [← p]
    exact ad_ext (e := fun m => e (m &&& S)) (e' := fun m => e' (m &&& S)) (fun x y => by simp only []; rw [Nat.and_xor_distrib_right, a]) (fun x y => by simp only []; rw [Nat.and_xor_distrib_right, V.x]) N
      (fun j l => by
        rw [Nat.two_pow_and]; cases s : S.testBit j
        · simp [a.z, V.z]
        · simpa using eb j l s) m (by rwa [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at q)
  refine ⟨Wk, w1, fun p l => ?_⟩
  have f : Hd e' (factF b d (masksF b d (min (wd b d.DG[0]!) 100000)) p) := by
    obtain ⟨z, y⟩ := g4 p l
    rw [Hd, ← ee _ (y _ (by simp)), ← ee _ (y _ (by simp)), ← ee _ (y _ (by simp))]
    by_cases u : p % 32 = 31
    · rw [z u]; simp [a.z]
    · exact r _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 l, decide_eq_true u⟩))
  have t : ∀ k < 4, e' (nmF (masksF b d (min (wd b d.DG[0]!) 100000)) (dg b d 0 k p)) = nodeF b d Wk (dg b d 0 k p) := fun k q => by
    rw [(masksF_ok V _).2, if_pos (by have := h k q p (by omega); omega)]
  rw [factF, if_pos (show isRow p = true from decide_eq_true (by omega)), Hd] at f
  simp only [V.x, t 0 (by omega), t 1 (by omega), t 2 (by omega), t 3 (by omega)] at f
  exact bne_eq_false_iff_eq.2 f
end CommitFirst
#print axioms CommitFirst.carry_ex
