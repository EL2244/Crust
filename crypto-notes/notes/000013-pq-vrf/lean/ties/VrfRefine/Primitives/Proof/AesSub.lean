import VrfRefine.Primitives.Proof.AesSbox
/-! # SubBytes on eight blocks, by transposing bits -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
open Faest (B8 sbox)

/-- Bit c of byte k of word j. -/
def bitAt (w : Array U128 8#usize) (k j c : ℕ) : Bool := at' (8 * k + c) w.val[j]!
/-- The mask selects the places whose digit of weight d is zero. -/
def Selects (mask : U128) (d : ℕ) : Prop := (d = 1 ∨ d = 2 ∨ d = 4) ∧ ∀ p < 128, mask.bv.getLsbD p = decide (p % 8 / d % 2 = 0)
theorem ones : Selects aes.transpose.ONES 1 := by unfold aes.transpose.ONES Selects; decide +kernel
theorem twos : Selects aes.transpose.TWOS 2 := by unfold aes.transpose.TWOS Selects; decide +kernel
theorem fours : Selects aes.transpose.FOURS 4 := by unfold aes.transpose.FOURS Selects; decide +kernel
section
variable {m : U128} {d k c : ℕ} (a b : BitVec 128) (h : Selects m d) (hk : k < 16) (hc : c < 8)
include h hk hc
theorem swap_low : (a ^^^ ((a >>> d ^^^ b) &&& m.bv) <<< d).getLsbD (8 * k + c) =
    if c / d % 2 = 1 then b.getLsbD (8 * k + (c - d)) else a.getLsbD (8 * k + c) := by
  have hd := h.1
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    h.2 _ (by omega : 8 * k + c - d < 128)]
  split_ifs with e
  · have : d ≤ c ∧ (8 * k + c - d) % 8 / d % 2 = 0 := by rcases hd with rfl | rfl | rfl <;> omega
    simp only [this.2, show d + (8 * k + c - d) = 8 * k + c by omega, show ¬ 8 * k + c < d by omega,
      show 8 * k + c < 128 by omega]
    simp [show 8 * k + c - d = 8 * k + (c - d) by omega]
  · have : 8 * k + c < d ∨ ¬ (8 * k + c - d) % 8 / d % 2 = 0 := by rcases hd with rfl | rfl | rfl <;> omega
    rcases this with e | e <;> simp only [e] <;> simp
theorem swap_high : (b ^^^ ((a >>> d ^^^ b) &&& m.bv)).getLsbD (8 * k + c) =
    if c / d % 2 = 0 then a.getLsbD (8 * k + (c + d)) else b.getLsbD (8 * k + c) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h.2 _ (by omega : 8 * k + c < 128),
    show (8 * k + c) % 8 = c by omega, show d + (8 * k + c) = 8 * k + (c + d) by omega]
  split_ifs with e <;> simp only [e]
  · cases b.getLsbD (8 * k + c) <;> simp
  · simp
end
theorem swap_spec (w : Array U128 8#usize) (i d : Usize) {m : U128} (h : Selects m d.val) (hi : i.val + d.val < 8) :
    aes.swap w i d m ⦃ r => ∀ k < 16, ∀ j, ∀ c < 8, bitAt r k j c =
      if j = i.val ∧ c / d.val % 2 = 1 then bitAt w k (i.val + d.val) (c - d.val)
      else if j = i.val + d.val ∧ c / d.val % 2 = 0 then bitAt w k i.val (c + d.val) else bitAt w k j c ⦄ := by
  have hd := h.1
  unfold aes.swap
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨a1, _, h1⟩
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  step as ⟨s, _, hs⟩
  step as ⟨a', ha'⟩
  step as ⟨w1, hw1⟩
  step as ⟨u', hu'⟩
  step as ⟨b', hb'⟩
  step as ⟨r, hr⟩
  rename_i k hk j c hc
  have ea : w.val[i.val]! = a := by rw [ha, getElem!_pos]
  have eb : w.val[i.val + d.val]! = b := by rw [hb, ← hu, getElem!_pos]
  have eb' : b' = b := by
    rw [hb', hb]; simp only [hw1, Array.set_val_eq, hu, hu']; exact List.getElem_set_ne (by omega) _
  have er : r.val[j]! = if j = i.val + d.val then b' ^^^ ((a1 ^^^ b) &&& m) else if j = i.val then a' ^^^ s else w.val[j]! := by
    have := w.property
    simp only [hr, hw1, Array.set_val_eq, hu', List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set, eq_comm (a := j)]
    split_ifs <;> first | rfl | scalar_tac
  unfold bitAt at'
  rw [er, ea, eb]
  by_cases c1 : j = i.val + d.val
  · simp only [c1, if_true, true_and, show ¬ i.val + d.val = i.val by omega, false_and, if_false, eb', eb, xor_bv, and_bv, h1]
    exact swap_high _ _ h hk hc
  · by_cases c2 : j = i.val
    · simp only [c2, if_true, true_and, show ¬ i.val = i.val + d.val by omega, false_and, if_false, ea, ha'.trans ha.symm, xor_bv,
        and_bv, h1, hs]
      exact swap_low _ _ h hk hc
    · simp only [c1, c2, false_and, if_false]

theorem transpose_spec (w : Array U128 8#usize) :
    aes.transpose w ⦃ r => ∀ k < 16, ∀ j < 8, ∀ c < 8, bitAt r k j c = bitAt w k c j ⦄ := by
  unfold aes.transpose
  step with swap_spec _ 0#usize 1#usize ones (by decide) as ⟨w0, h0⟩
  step with swap_spec _ 2#usize 1#usize ones (by decide) as ⟨w1, h1⟩
  step with swap_spec _ 4#usize 1#usize ones (by decide) as ⟨w2, h2⟩
  step with swap_spec _ 6#usize 1#usize ones (by decide) as ⟨w3, h3⟩
  step with swap_spec _ 0#usize 2#usize twos (by decide) as ⟨w4, h4⟩
  step with swap_spec _ 1#usize 2#usize twos (by decide) as ⟨w5, h5⟩
  step with swap_spec _ 4#usize 2#usize twos (by decide) as ⟨w6, h6⟩
  step with swap_spec _ 5#usize 2#usize twos (by decide) as ⟨w7, h7⟩
  step with swap_spec _ 0#usize 4#usize fours (by decide) as ⟨w8, h8⟩
  step with swap_spec _ 1#usize 4#usize fours (by decide) as ⟨w9, h9⟩
  step with swap_spec _ 2#usize 4#usize fours (by decide) as ⟨w10, h10⟩
  step with swap_spec _ 3#usize 4#usize fours (by decide) as ⟨w11, h11⟩
  rename_i k hk j hj c hc
  interval_cases j <;> interval_cases c <;>
    simp [h0 k hk, h1 k hk, h2 k hk, h3 k hk, h4 k hk, h5 k hk, h6 k hk, h7 k hk, h8 k hk, h9 k hk, h10 k hk, h11 k hk]

theorem sub_bytes_spec (w : Array U128 8#usize) :
    aes.sub_bytes w ⦃ r => ∀ j < 8, ∀ k < 16, bt (r.val[j]!).bv k = sbox (bt (w.val[j]!).bv k) ⦄ := by
  unfold aes.sub_bytes
  step with transpose_spec as ⟨a, ha⟩
  obtain ⟨b, eb, -⟩ := spec_imp_exists (sbox_at a (p := 0) (by omega))
  rw [eb]
  simp only [bind_tc_ok]
  step with transpose_spec as ⟨r, hr⟩
  rename_i j hj k hk
  refine b8_ext fun c hc => ?_
  have s := sbox_at a (p := 8 * k + j) (by omega)
  rw [eb, spec_ok] at s
  have e (c) (hc : c < 8) : at' (8 * k + j) (a.val[c]'(by simpa using hc)) = (bt (w.val[j]!).bv k).val.getLsbD c := by
    rw [bt_bit _ _ _ hc, ← getElem!_pos]; exact ha k hk c hc j hj
  rw [e 7 (by omega), e 6 (by omega), e 5 (by omega), e 4 (by omega), e 3 (by omega), e 2 (by omega), e 1 (by omega),
    e 0 (by omega), circuit_eq] at s
  have := congrArg (·.getD c false) s
  simp only [bits8, getD_map _ _ _ (show c < (List.range 8).length by simpa using hc), List.getElem_range,
    getD_map _ _ _ (show c < b.val.length by simpa using hc)] at this
  rw [bt_bit _ _ _ hc, ← this, ← getElem!_pos]
  exact hr k hk j hj c hc
end VrfRefine.Primitives.AesProof
