import VrfRefine.Rotatable.Proof.F320
import Vrf.Transparency.Proof.AsconCall
/-! # The cipher E on words -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Vrf.Ascon (State Lane)
open Primitives (bitsOf)
variable {long : Bool}

structure IsKey (long : Bool) (key : ascon.Key) (k : Key long) : Prop where
  (size : key.size = size long) (words : num key.words.val = numb Fin.val k)
theorem bit_key {n : ℕ} (k : Fin n → F2) (i : ℕ) : bit (numb Fin.val k) i = read k i := by
  unfold Bytes.read; split
  · exact bit_numb Fin.val_injective k ⟨i, ‹_›⟩
  · exact bit_numb_of_not Fin.val_injective k fun j e => by have := j.2; omega
theorem IsKey.bit {key k} (h : IsKey long key k) (w j : ℕ) (hj : j < 64) : bit key.words.val[w]!.val j = read k (64 * w + j) := by
  rw [← bit_key, ← h.words, bit_num, show (64 * w + j) / 64 = w by omega, show (64 * w + j) % 64 = j by omega]
theorem IsKey.word {key k} (h : IsKey long key k) (w : ℕ) : bitsOf key.words.val[w]! = Nets.word k w :=
  funext fun j => h.bit w j.val j.val_lt
theorem bitsOf_zero : bitsOf 0#u64 = 0 := by ext j; simp [bitsOf, Vrf.Ascon.lane]
@[step] theorem key_bits_spec : ascon.KeySize.bits (size long) ⦃ r => r.val = keyBits long ⦄ := by
  cases long <;> exact (spec_ok _).2 rfl
theorem keyBits_eq (long : Bool) : keyBits long = 128 ∨ keyBits long = 136 := by cases long <;> simp [keyBits]
theorem three {T : Type} (s : Array T 3#usize) : ∃ a b c, s = Array.make 3#usize [a, b, c] := by
  have : ∀ l : List T, l.length = 3 → ∃ a b c, l = [a, b, c]
    | [a, b, c], _ => ⟨a, b, c, rfl⟩
  obtain ⟨a, b, c, h⟩ := this s.val s.property
  exact ⟨a, b, c, Aeneas.Std.Array.ext _ _ (by simpa using h)⟩
theorem mask_loop (w : Array U64 3#usize) (a : Array Usize 3#usize) (h : ∀ x ∈ a.val, x.val < 5) (m) :
    ascon.Key.input_mask_loop ⟨0#usize, 3#usize⟩ w a m
      ⦃ r => r.val = ((m.val.set a.val[0]!.val w.val[0]!).set a.val[1]!.val w.val[1]!).set a.val[2]!.val w.val[2]! ⦄ := by
  unfold ascon.Key.input_mask_loop
  refine spec_mono (Rust.fold_loop _ (·.val) (fun l i => l.set a.val[i]!.val w.val[i]!) (fun _ _ => True) _ _ m (by simp) trivial
    ?_ ?_) fun r hr => hr.1
  · intro i it it' x _ hi e _
    have hi : i.val < 3 := by simpa using hi
    simp only [ascon.Key.input_mask_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    have := h j (hj ▸ List.getElem_mem _)
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, Array.set_val_eq, hy, hj, getElem!_pos _ i.val (by simpa), getElem!_pos _ i.val (by simpa)]
  · intro it it' x e
    simp only [ascon.Key.input_mask_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
variable {key : ascon.Key} {k : Key long} (h : IsKey long key k)
include h
theorem input_mask_spec : ascon.Key.input_mask key ⦃ r => F320.lanes (e320 r) = Nets.keyIn k ⦄ := by
  have w0 := h.word 0
  have w1 := h.word 1
  have w2 := h.word 2
  unfold ascon.Key.input_mask
  rw [h.size]
  cases long
  all_goals
    simp only [size, ascon.KeySize.input_lanes, if_true, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (mask_loop _ _ (by simp [Array.make]) _) fun r hr => (spec_ok _).2 ?_
    rw [lanes_e320]
    obtain ⟨a, b, c, d, e, rfl⟩ := Primitives.five r
    rw [Primitives.lanes_make]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = key.words.val[2]! ∧ b = key.words.val[0]! ∧ c = key.words.val[1]! ∧ d = 0#u64 ∧
      e = 0#u64 := by simpa [Array.make, List.replicate] using hr
    rw [w0, w1, w2, bitsOf_zero, show Nets.word k 2 = 0 from funext fun j => dif_neg (by simp)]; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = key.words.val[0]! ∧ b = 0#u64 ∧ c = key.words.val[2]! ∧ d = 0#u64 ∧
      e = key.words.val[1]! := by simpa [Array.make, List.replicate] using hr
    rw [w0, w1, w2, bitsOf_zero]; rfl
theorem output_mask_spec : ascon.Key.output_mask key ⦃ r => F320.lanes (e320 r) = Vrf.Ascon.lin (Nets.keyOut k) ⦄ := by
  unfold ascon.Key.output_mask
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (Primitives.linear_spec _ _ Primitives.words_lawful) fun r hr => (spec_ok _).2 ?_
  rw [lanes_e320, hr, Primitives.lanes_make, bitsOf_zero, ha, hb, ← getElem!_pos key.words.val 0, ← getElem!_pos key.words.val 1,
    h.word, h.word]
  rfl
theorem rounds_spec (x) (n : Usize) (hn : n.val ≤ 12) : ascon.Key.rounds key x n
    ⦃ r => F320.lanes (e320 r) = Vrf.Ascon.fwd 0 n.val (F320.lanes (e320 x) + Nets.keyIn k) ⦄ := by
  unfold ascon.Key.rounds
  refine spec_bind (input_mask_spec h) fun m hm => spec_bind (add320_spec _ _) fun y hy => ?_
  refine spec_bind (Primitives.ascon_refines.fwd y 0#usize n hn) fun r hr => (spec_ok _).2 ?_
  rw [lanes_e320, hr, ← lanes_e320, hy, map_add, hm]; rfl
theorem encrypt_spec (x) : ascon.Key.encrypt key x ⦃ r => e320 r = Nets.E k (e320 x) ⦄ := by
  unfold ascon.Key.encrypt vrf_primitives.ascon.ROUNDS
  refine spec_bind (rounds_spec h x _ (by simp)) fun y hy => spec_bind (output_mask_spec h) fun m hm => ?_
  refine spec_mono (add320_spec _ _) fun r hr => F320.lanes.injective ?_
  rw [hr, map_add, hy, hm, Nets.lanes_E, Vrf.Ascon.perm_eq]; rfl
theorem decrypt_spec (x) : ascon.Key.decrypt key x ⦃ r => e320 r = (Nets.E k).symm (e320 x) ⦄ := by
  unfold ascon.Key.decrypt vrf_primitives.ascon.ROUNDS
  refine spec_bind (output_mask_spec h) fun m hm => spec_bind (add320_spec _ _) fun y hy => ?_
  refine spec_bind (Primitives.ascon_refines.back y 0#usize 12#usize (by simp)) fun z hz => ?_
  refine spec_bind (input_mask_spec h) fun m' hm' => spec_mono (add320_spec _ _) fun r hr => ?_
  refine ((Equiv.symm_apply_eq _).2 (F320.lanes.injective ?_)).symm
  rw [Nets.lanes_E, Vrf.Ascon.perm_eq, hr, map_add, hm', add_assoc, Vrf.Ascon.add_self, add_zero, lanes_e320 z, hz, ← lanes_e320, hy, map_add, hm]
  refine Eq.trans ?_ (congrArg (· + _) (Vrf.Ascon.inverse 0 12 _).2.symm)
  rw [add_assoc, Vrf.Ascon.add_self, add_zero]
omit h
theorem key_from_bytes_spec (b : Slice U8) (hb : b.val.length = keyBits long / 8) : ascon.Key.from_bytes (size long) b
    ⦃ r => ∃ key, r = .Ok key ∧ IsKey long key (bits Fin.val (number (bytes b.val))) ⦄ := by
  have hk := keyBits_eq long
  unfold ascon.Key.from_bytes
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  rw [if_neg (by scalar_tac)]
  have : ascon.Key.from_bytes_loop ⟨0#usize, b.len⟩ b (Array.repeat 3#usize 0#u64)
      ⦃ r => ∀ i, bit (num r.val) i = if i < 8 * b.val.length then bit (number (bytes b.val)) i else 0 ⦄ := by
    unfold ascon.Key.from_bytes_loop
    refine index_loop _ (fun k r => ∀ i, bit (num r.val) i = if i < 8 * k then bit (number (bytes b.val)) i else 0) _ _ _ _ (by simp)
      (fun i => by simp [num, nats, List.replicate, Nat.ofDigits, bit]) ?_ ?_
    · intro i it it' t hi e ht
      have hi : i.val < b.val.length := by simpa using hi
      have : i.val < 17 := by omega
      simp only [ascon.Key.from_bytes_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨q, hq⟩
      step as ⟨p, hp⟩
      step as ⟨z, hz, _⟩
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      step as ⟨w, hw, _⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, fun a => ?_⟩
      have ey : y.val = x.val := by rw [hy]; simp
      have lt : x.val < 2 ^ 8 := x.bv.isLt
      have ht' := ht a
      rw [bit_num] at ht' ⊢
      by_cases c : a / 64 = j.val
      · rw [c, getElem!_pos _ _ (by simp; omega), ← hu] at ht'
        rw [ho, Array.set_val_eq, c, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hw]
        have : bit (u ||| z).val (a % 64) = if bit u.val (a % 64) = 1 ∨ bit z.val (a % 64) = 1 then 1 else 0 := by
          simp only [← testBit_iff]; simp only [UScalar.val_or, bit, Nat.testBit_or, Bool.or_eq_true]
        have ez : bit z.val (a % 64) = if p.val ≤ a % 64 then bit x.val (a % 64 - p.val) else 0 := by
          rw [hz, ey, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], bit_mod, if_pos (by omega), bit, bit, Nat.testBit_shiftLeft]
          by_cases c : p.val ≤ a % 64 <;> simp [c]
        have two : ∀ x : F2, ((if x = 1 ∨ (0 : F2) = 1 then 1 else 0) = x) ∧ (if (0 : F2) = 1 ∨ x = 1 then 1 else 0) = x := by decide
        rw [this, ht', ez]
        by_cases c1 : a < 8 * i.val
        · rw [if_pos c1, if_neg (c := p.val ≤ _) (by omega), (two _).1, if_pos (by omega)]
        · rw [if_neg c1, (two _).2, if_pos (by omega)]
          split
          · rw [bit_number, show a / 8 = i.val by omega, Rust.bytes_getD hi, hx]; congr 1; omega
          · exact bit_of_lt lt (by omega)
      · rw [ho, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, ht']
        exact if_congr (by omega) rfl rfl
    · intro it it' t e ht
      simp only [ascon.Key.from_bytes_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ht⟩
  refine spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, eq_of_bit fun i => ?_⟩
  rw [hr, bit_key, Bytes.read]
  unfold keyBits at hb hk
  split <;> split <;> first | rfl | omega
end VrfRefine.Rotatable
