import VrfRefine.AsconRing.Proof.Table
/-! # The selector of a place, keys as lanes, and strings filled from the low end -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el bitsOf words_lawful Words)
open Common (Bytes)

/-- The selector's bits for the place n after k vectors. -/
def picked (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => picked n k ||| (1 <<< digit n k % 2 ^ 64 &&& (1 <<< (radix k - 1) % 2 ^ 64 - 1)) <<< offset k % 2 ^ 64
theorem picked_bit : ∀ n < 1024, ∀ a < 9, ∀ j < radix a - 1, (picked n 9).testBit (offset a + j) = decide (digit n a = j) := by
  decide +kernel
theorem picked_selector (i : Fin 1024) (p : Σ a, Fin (c10 a)) :
    bit (picked i 9) (wire (.s p) - 1184) = selector (setup.digits i) p.1 p.2 := by
  rw [wire_s, Nat.add_sub_cancel_left, bit, picked_bit _ i.2 _ p.1.2 _ (by rw [← radix_eq]; exact p.2.2), selector]
  refine if_congr ?_ rfl rfl
  rw [decide_eq_true_iff, Fin.ext_iff]
  exact (digits_val _ _).symm ▸ Iff.rfl
theorem selector_bits_run (n : Usize) : ring.selector_bits n ⦃ r => r.val = picked n.val 9 ⦄ := by
  unfold ring.selector_bits ring.selector_bits_loop
  refine index_loop _ (fun k q => q.1.val = n.val / span k ∧ q.2.1.val = picked n.val k ∧ q.2.2.val = offset k)
    _ _ _ _ (by simp) ⟨by simp [span], rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨m, b, o⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [ring.selector_bits_loop.body, e, bind_tc_ok, lift]
    have hi : i.val < 9 := by simpa using hi
    obtain ⟨l1, l2, l3, l4, l5, -⟩ := lengths _ hi
    have size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    step as ⟨r, hr⟩
    replace hr : r.val = radix i := by rw [← l1, hr, get_bang]
    step as ⟨a, ha⟩
    step as ⟨x, hx, _⟩
    have : 1 ≤ x.val := by
      rw [hx, size]; obtain e | e : a.val = 1 ∨ a.val = 2 := by omega
      all_goals rw [e]; decide
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have := Nat.mod_lt m.val (radix_pos i)
    rw [hr] at hd
    step as ⟨y, hy, _⟩
    step as ⟨z, hz, _⟩
    step as ⟨m', hm⟩
    step as ⟨a', ha'⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by rw [span_succ, ← Nat.div_div_eq_div_mul, ← h1, ← hr]; exact hm, ?_, by dsimp only; omega⟩
    rw [picked, ← h2, ← h3, digit, ← h1, ← hd, ← hr, ← ha, ← size]
    simp [hz, hy, hc, hx]
  · rintro it it' ⟨m, b, o⟩ e ⟨-, h, -⟩
    simp only [ring.selector_bits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem Mask.or {ty} {m m' : UScalar ty} {c c' : Prop} [Decidable c] [Decidable c'] (h : Mask m c) (h' : Mask m' c') : Mask (m ||| m') (c ∨ c') := by
  show m.bv ||| m'.bv = _
  rw [h, h']; by_cases hc : c <;> by_cases hc' : c' <;> simp [hc, hc']
theorem search_run (v : alloc.vec.Vec keys.PublicKey) (k) : ring.Ring.selector_for_loop ⟨0#usize, v.len⟩ v k 0#u64 0#u64 ⦃ s f =>
    Mask f (∃ j < v.val.length, v.val[j]! = k) ∧ ((∃ j < v.val.length, v.val[j]! = k) →
      ∃ i < v.val.length, v.val[i]! = k ∧ (∀ j, i < j → j < v.val.length → v.val[j]! ≠ k) ∧ s.val = picked i 9) ⦄ := by
  unfold ring.Ring.selector_for_loop
  refine index_loop _ (fun n q => q.1 = k ∧ Mask q.2.2 (∃ j < n, v.val[j]! = k) ∧ ((∃ j < n, v.val[j]! = k) →
      ∃ i < n, v.val[i]! = k ∧ (∀ j, i < j → j < n → v.val[j]! ≠ k) ∧ q.2.1.val = picked i 9)) _ _ _ _ (by simp)
    ⟨rfl, by simp [Mask], by simp⟩ ?_ ?_
  · rintro i it it' ⟨k, s, f⟩ hi e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    simp only [ring.Ring.selector_for_loop.body, e, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨m, hm⟩
    step with selector_bits_run as ⟨b, hb⟩
    rw [get_bang] at hp
    subst hp
    refine ⟨_, rfl, rfl, (Mask.or h1 hm).congr (by rw [Nat.exists_lt_succ_right]), fun x hx ex => ?_⟩
    dsimp only
    rw [hm.swap_left]
    split_ifs with c
    · exact ⟨i, by omega, c, fun j _ _ => by omega, hb⟩
    · obtain ⟨n, hn, e1, e2, e3⟩ := h2 ((Nat.exists_lt_succ_right.1 ⟨x, hx, ex⟩).resolve_right c)
      refine ⟨n, by omega, e1, fun j a b => ?_, e3⟩
      by_cases j = i.val
      · subst j; exact c
      · exact e2 j a (by omega)
  · rintro it it' ⟨k, s, f⟩ e ⟨rfl, h⟩
    simp only [ring.Ring.selector_for_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem key_lanes (k : keys.SecretKey) (hk : k.k3.val < 2 ^ 32) :
    bitsOf k.k1 = (key k).key.k1 ∧ bitsOf k.k2 = (key k).key.k2 ∧ bitsOf k.k3 = half (key k).key.k3 := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;> have := j.val_lt <;>
    simp only [key, keyAt, KeyBits.key, half, bit, testBit_words]
  · rw [show (0 + j.val) / 64 = 0 by omega, show (0 + j.val) % 64 = j.val by omega]; rfl
  · rw [show (0 + 64 + j.val) / 64 = 1 by omega, show (0 + 64 + j.val) % 64 = j.val by omega]; rfl
  · simp only [show (0 + 128 + j.val) / 64 = 2 by omega, show (0 + 128 + j.val) % 64 = j.val by omega]
    split
    · rfl
    · exact bit_of_lt hk (by omega)
theorem start_key (k : keys.SecretKey) (hk : k.k3.val < 2 ^ 32) (a) :
    function.Key.start Words k a ⦃ t => state t = state a + (key k).key.in ⦄ := by
  obtain ⟨h1, h2, h3⟩ := key_lanes k hk
  exact spec_mono (start_run words_lawful k a) fun t h => by rw [state_eq, h, h1, h2, h3, state_eq]; rfl
theorem apply_run (k : keys.SecretKey) (hk : k.k3.val < 2 ^ 32) (a) :
    function.Key.apply Words k a ⦃ t => state t = asconF (key k).key (state a) ⦄ := by
  obtain ⟨h1, h2, -⟩ := key_lanes k hk
  unfold function.Key.apply
  step with start_key k hk as ⟨s, hs⟩
  refine spec_mono (finish_run words_lawful k s _) fun t h => ?_
  rw [state_eq, h, h1, h2, ← state_eq, hs, Vrf.Ascon.chiFwd_bits, asconF, Vrf.Ascon.perm_eq]; rfl
theorem forwards_state (s) (a b : Usize) (h : b.val ≤ 12) :
    vrf_primitives.ascon.State.forwards Words s a b ⦃ t => state t = Vrf.Ascon.fwd a.val (b.val - a.val) (state s) ⦄ := by
  simpa only [state_eq] using Primitives.ascon_refines.fwd s a b h

/-- The low n bits of w, put above a string of s bits. -/
theorem above {r a w s n : ℕ} (e : r = a ||| (w % 2 ^ n) <<< s) (h : a < 2 ^ s) : r < 2 ^ (s + n) ∧
    (∀ m < s, r.testBit m = a.testBit m) ∧ ∀ m, s ≤ m → m < s + n → r.testBit m = w.testBit (m - s) := by
  have top : ∀ m, s ≤ m → a.testBit m = false := fun m hm => Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hm))
  refine ⟨Nat.lt_pow_two_of_testBit _ fun m hm => ?_, fun m hm => ?_, fun m hm hm' => ?_⟩ <;>
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  · simp [top m (by omega), show ¬m - s < n by omega]
  · simp [show ¬s ≤ m by omega]
  · simp [top m hm, hm, show m - s < n by omega]
theorem put_state_run (b) (a : Usize) (s) (h : a.val + 320 ≤ 1216) : circuit.put_state b a s ⦃ r =>
    words r.val = words b.val ||| (words s.val % 2 ^ (64 * 5)) <<< a.val ⦄ := by
  unfold circuit.put_state circuit.put_state_loop
  have := usize_big
  refine index_loop _ (fun k q => q.2 = s ∧ words q.1.val = words b.val ||| (words s.val % 2 ^ (64 * k)) <<< a.val)
    _ _ _ _ (by simp) ⟨rfl, by simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' ⟨x, _⟩ hi e ⟨rfl, h⟩
    simp only [circuit.put_state_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only at h ⊢
    rw [bits1_post, h, Nat.or_assoc, i2_post, i1_post, i3_post, get_bang]
    refine congrArg _ (Nat.eq_of_testBit_eq fun m => ?_)
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, testBit_words]
    by_cases c : a.val + 64 * i.val ≤ m
    · by_cases c' : m < a.val + 64 * i.val + 64
      · rw [show (m - a.val) / 64 = i.val by omega, show (m - a.val) % 64 = m - (a.val + 64 * i.val) by omega]
        simp [c, show a.val ≤ m by omega, show ¬m - a.val < 64 * i.val by omega, show m - a.val < 64 * (i.val + 1) by omega,
          show m - (a.val + 64 * i.val) < 64 by omega]
      · simp [show ¬m - a.val < 64 * i.val by omega, show ¬m - a.val < 64 * (i.val + 1) by omega,
          show ¬m - (a.val + 64 * i.val) < 64 by omega]
    · by_cases c' : a.val ≤ m
      · simp [c, show m - a.val < 64 * i.val by omega, show m - a.val < 64 * (i.val + 1) by omega]
      · simp [c, c']
  · rintro it it' ⟨x, _⟩ e ⟨rfl, h⟩
    simp only [circuit.put_state_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end VrfRefine.AsconRing
