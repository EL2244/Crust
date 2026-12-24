import VrfRefine.Primitives.Proof.AesBytes
import Rust.Std.Spec
/-! # Encryption over any lawful rounds -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
variable {B : Type} {I : aes.Block B} {bits : B → BitVec 128} {n : Usize} {c : aes.Aes B n} {E : BitVec 128 → BitVec 128}

/-- A loop that writes place i of a list at turn i. -/
def Wrote {T U : Type} (f : T → U) (g : ℕ → U) (l₀ : List T) (k : ℕ) (l : List T) : Prop :=
  l.length = l₀.length ∧ (∀ j (h : j < l.length), j < k → f l[j] = g j) ∧ ∀ j, k ≤ j → l[j]? = l₀[j]?
section
variable {T U : Type} {f : T → U} {g : ℕ → U} {l₀ l : List T} {k : ℕ}
theorem Wrote.zero : Wrote f g l₀ 0 l₀ := ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
theorem Wrote.succ (h : Wrote f g l₀ k l) {v : T} (hv : f v = g k) : Wrote f g l₀ (k + 1) (l.set k v) := by
  refine ⟨by simp [h.1], fun j hj hk => ?_, fun j hj => ?_⟩
  · rw [List.getElem_set]; split_ifs with e
    · rw [← e, hv]
    · exact h.2.1 j _ (by omega)
  · rw [List.getElem?_set_ne (by omega), h.2.2 j (by omega)]
theorem Wrote.read (h : Wrote f g l₀ k l) (hk : k < l.length) : l[k] = l₀[k]'(h.1 ▸ hk) := by
  have := h.2.2 k le_rfl
  rwa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (h.1 ▸ hk), Option.some_inj] at this
theorem Wrote.all (h : Wrote f g l₀ l₀.length l) : l.map f = (List.range l₀.length).map g :=
  List.ext_getElem (by simp [h.1]) fun j h1 _ => by simpa using h.2.1 j (by simpa using h1) (by simpa [h.1] using h1)
theorem map_range (l : List T) (f : T → U) (d : T) : (List.range l.length).map (fun j => f (l.getD j d)) = l.map f :=
  List.ext_getElem (by simp) fun j h1 _ => by
    have : j < l.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem getD_map (l : List T) (f : T → U) (d : U) {j : ℕ} (h : j < l.length) : (l.map f).getD j d = f l[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
end

theorem map_bits (l : List B) (f : BitVec 128 → BitVec 128) : l.map (fun b => f (bits b)) = (l.map bits).map f :=
  List.map_map.symm
theorem xor_bv (x y : U128) : U128.bv (x ^^^ y) = x.bv ^^^ y.bv := rfl
theorem or_bv (x y : U128) : U128.bv (x ||| y) = x.bv ||| y.bv := rfl
theorem and_bv (x y : U128) : U128.bv (x &&& y) = x.bv &&& y.bv := rfl
theorem not_bv (x : U128) : U128.bv (~~~x) = ~~~x.bv := rfl
theorem widen_bv (w : U32) : U128.bv (UScalar.cast .U128 w) = w.bv.setWidth 128 := rfl
theorem narrow_bv (x : U128) : U32.bv (UScalar.cast .U32 x) = x.bv.setWidth 32 := rfl
theorem keyed_iff : Keyed bits c E ↔
    2 ≤ n.val ∧ E = fun x => Faest.ofBytes 128 (Faest.encrypt 4 (n.val - 1) (flat (c.val.map bits)) (Faest.bytesOf x)) :=
  and_congr_right fun h => by rw [← cipher_iff _ (by simp; omega), List.flatMap_map]
theorem keyed_eq (h : Keyed bits c E) (x : BitVec 128) :
    E x = aesLast (after (c.val.map bits) x (n.val - 1 - 1)) ((c.val.map bits).getD (n.val - 1) 0) := by
  have := h.1
  rw [(keyed_iff.1 h).2, ← encrypt_eq _ _ (by simp; omega)]

theorem whiten_spec (hI : Rounds I bits) (hn : 2 ≤ n.val) {N : Usize} (x : Array B N) :
    aes.Aes.encrypt_parallel_loop0 I ⟨0#usize, N⟩ c x ⦃ c' y =>
      c' = c ∧ y.val.map bits = (x.val.map bits).map fun b => after (c.val.map bits) b 0 ⦄ := by
  unfold aes.Aes.encrypt_parallel_loop0
  refine index_loop _ (fun k s => s.1 = c ∧ Wrote bits (fun j => after (c.val.map bits) ((x.val.map bits).getD j 0) 0) x.val k s.2.val)
    _ _ _ _ (by simp) ⟨rfl, .zero⟩ ?_ ?_
  · rintro i it it' ⟨c', y⟩ hi e ⟨rfl, h⟩
    unfold aes.Aes.encrypt_parallel_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step with Rounds.xor hI as ⟨t2, ht2⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    refine h.succ ?_
    rw [ht2, ht, ht1, h.read, after, getD_map _ _ _ (by simpa using hi), getD_map _ _ _ (by simp; omega)]
  · rintro it it' ⟨c', y⟩ e ⟨rfl, h⟩
    unfold aes.Aes.encrypt_parallel_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [← x.property] at h
    rw [h.all, ← map_range (x.val.map bits) _ 0, List.length_map]

theorem rounds_spec (hI : Rounds I bits) {N : Usize} (hN : N.val ≤ 8) (m : Usize) (h1 : 1 ≤ m.val) (hm : m.val ≤ n.val)
    (x : List (BitVec 128)) (y : Array B N) (hy : y.val.map bits = x.map fun b => after (c.val.map bits) b 0) :
    aes.Aes.encrypt_parallel_loop1 I ⟨1#usize, m⟩ c y ⦃ c' z =>
      c' = c ∧ z.val.map bits = x.map fun b => after (c.val.map bits) b (m.val - 1) ⦄ := by
  unfold aes.Aes.encrypt_parallel_loop1
  refine index_loop _ (fun k s => s.1 = c ∧ 1 ≤ k ∧ s.2.val.map bits = x.map fun b => after (c.val.map bits) b (k - 1))
    _ _ _ _ h1 ⟨rfl, le_rfl, hy⟩ ?_ ?_
  · rintro i it it' ⟨c', y⟩ hi e ⟨rfl, h0, h⟩
    unfold aes.Aes.encrypt_parallel_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨s, back, hs, hb⟩
    step as ⟨t, ht⟩
    step with Rounds.round hI as ⟨s1, hs1⟩
    refine ⟨_, rfl, rfl, by omega, ?_⟩
    have hl : s1.val.length = N.val := by simpa [hs] using congrArg List.length hs1
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    dsimp only at h ⊢
    rw [hb, Array.from_slice_val _ _ hl, hs1, hs, map_bits _ (aesRound · (bits t)),
      h, List.map_map, ht, ← getD_map _ bits 0, hk]
    exact List.map_congr_left fun b _ => by rw [Function.comp, Nat.add_sub_cancel, Nat.add_sub_cancel, after]
  · rintro it it' ⟨c', y⟩ e ⟨rfl, -, h⟩
    unfold aes.Aes.encrypt_parallel_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

theorem parallel_spec (hI : Rounds I bits) (h : Keyed bits c E) {N : Usize} (x : Array B N) (hN : N.val ≤ 8) :
    aes.Aes.encrypt_parallel I c x ⦃ y => y.val.map bits = x.val.map fun b => E (bits b) ⦄ := by
  have hn := h.1
  unfold aes.Aes.encrypt_parallel aes.PARALLEL_BLOCKS
  step
  step with whiten_spec hI hn as ⟨c1, y, e1, hy⟩
  subst e1
  step as ⟨m, hm⟩
  step with rounds_spec hI hN m (by omega) (by omega) _ y hy as ⟨c2, z, e2, hz⟩
  subst e2
  step as ⟨s, back, hs, hb⟩
  step as ⟨m1, hm1⟩
  step as ⟨t, ht⟩
  step with Rounds.last hI as ⟨s1, hs1⟩
  have hl : s1.val.length = N.val := by simpa [hs] using congrArg List.length hs1
  rw [hb, Array.from_slice_val _ _ hl, hs1, hs, map_bits _ (aesLast · (bits t)),
    hz, List.map_map, List.map_map, ht, ← getD_map _ bits 0, hm, hm1]
  exact List.map_congr_left fun b _ => by rw [Function.comp, Function.comp, keyed_eq h]

theorem encrypt_spec (hI : Rounds I bits) (h : Keyed bits c E) (x : B) : aes.Aes.encrypt I c x ⦃ y => bits y = E (bits x) ⦄ := by
  unfold aes.Aes.encrypt
  step with parallel_spec hI h as ⟨a, ha⟩
  step as ⟨y, hy⟩
  rw [hy, ← getD_map _ bits 0, ha]; rfl

theorem cast_bv (i : Usize) : U128.bv (UScalar.cast .U128 i) = .ofNat 128 i.val := (BitVec.ofNat_toNat ..).symm

theorem counters_spec (hI : Rounds I bits) (h : Keyed bits c E) (x : B) :
    aes.Aes.encrypt_counters I c x ⦃ y => y.val.map bits = (List.range 8).map fun i => E (bits x ^^^ .ofNat 128 i) ⦄ := by
  have : aes.Aes.encrypt_counters_loop I ⟨0#usize, aes.PARALLEL_BLOCKS⟩ x (Array.repeat 8#usize x) ⦃ y =>
      y.val.map bits = (List.range 8).map fun i => bits x ^^^ .ofNat 128 i ⦄ := by
    unfold aes.Aes.encrypt_counters_loop aes.PARALLEL_BLOCKS
    refine index_loop _ (fun k s => Wrote bits (fun j => bits x ^^^ .ofNat 128 j) (Array.repeat 8#usize x).val k s.val)
      _ _ _ _ (by simp) .zero ?_ ?_
    · intro i it it' y hi e h
      unfold aes.Aes.encrypt_counters_loop.body
      simp only [e, bind_tc_ok, lift]
      step with Rounds.ofBits hI as ⟨t, ht⟩
      step with Rounds.xor hI as ⟨t1, ht1⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, ?_⟩
      rw [ha, Array.set_val_eq]
      exact h.succ (by rw [ht1, ht, cast_bv])
    · intro it it' y e h
      unfold aes.Aes.encrypt_counters_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, Wrote.all h⟩
  unfold aes.Aes.encrypt_counters
  step with this as ⟨y, hy⟩
  step with parallel_spec hI h as ⟨z, hz⟩
  rw [hz, map_bits _ E, hy, List.map_map]; rfl

theorem ofNat_split (i : ℕ) : BitVec.ofNat 128 (8 * (i / 8)) ^^^ .ofNat 128 (i % 8) = .ofNat 128 i := by
  refine Faest.bv_ext fun p hp => ?_
  have e := Nat.testBit_two_pow_mul_add (i / 8) (b := i % 8) (i := 3) (by omega) p
  have e0 := Nat.testBit_two_pow_mul_add (i / 8) (b := 0) (i := 3) (by omega) p
  rw [show 2 ^ 3 * (i / 8) + i % 8 = i by omega] at e
  rw [show 2 ^ 3 * (i / 8) + 0 = 8 * (i / 8) by omega] at e0
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and, e, e0]
  split_ifs with c
  · simp
  · rw [Nat.testBit_lt_two_pow (x := i % 8) (lt_of_lt_of_le (by omega : _ < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem fill_spec (hI : Rounds I bits) (h : Keyed bits c E) (x : U128) (out : Slice B) :
    aes.Aes.fill I c x out ⦃ y => y.val.map bits = (List.range out.val.length).map fun i => E (x.bv ^^^ .ofNat 128 i) ⦄ := by
  unfold aes.Aes.fill
  step with Rounds.ofBits hI as ⟨z, _⟩
  unfold aes.Aes.fill_loop
  refine index_loop _ (fun k s => Wrote bits (fun j => E (x.bv ^^^ .ofNat 128 j)) out.val k s.1.val ∧
    (k % 8 ≠ 0 → s.2.val.map bits = (List.range 8).map fun i => E (x.bv ^^^ .ofNat 128 (8 * (k / 8)) ^^^ .ofNat 128 i)))
    _ _ _ _ (by simp) ⟨.zero, fun h => absurd rfl h⟩ ?_ ?_
  · rintro i it it' ⟨o, y⟩ hi e ⟨h1, h2⟩
    unfold aes.Aes.fill_loop.body aes.PARALLEL_BLOCKS
    simp only [e, bind_tc_ok, lift]
    step as ⟨i1, hi1⟩
    have : (if i1 = 0#usize then do
        let t ← I.from_bits (x ^^^ UScalar.cast .U128 i)
        aes.Aes.encrypt_counters I c t else ok y) ⦃ y' =>
        y'.val.map bits = (List.range 8).map fun j => E (x.bv ^^^ .ofNat 128 (8 * (i.val / 8)) ^^^ .ofNat 128 j) ⦄ := by
      split_ifs with c0
      · step with Rounds.ofBits hI as ⟨t, ht⟩
        step with counters_spec hI h as ⟨y', hy⟩
        rw [hy, ht, show 8 * (i.val / 8) = i.val by scalar_tac, ← cast_bv]; rfl
      · exact (spec_ok _).2 (h2 (by scalar_tac))
    step with this as ⟨y', hy⟩
    step as ⟨i2, hi2⟩
    step as ⟨t, ht⟩
    have hl := h1.1
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_, fun hk => ?_⟩
    · rw [hs, Slice.set_val_eq]
      refine h1.succ ?_
      rw [ht, ← getD_map _ bits 0, hy, getD_map _ _ _ (by rw [List.length_range]; omega), List.getElem_range, BitVec.xor_assoc, hi2]
      exact congrArg (fun u => E (x.bv ^^^ u)) (ofNat_split _)
    · rw [hy, show (i.val + 1) / 8 = i.val / 8 by omega]
  · rintro it it' ⟨o, y⟩ e ⟨h, -⟩
    unfold aes.Aes.fill_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Wrote.all h⟩
end VrfRefine.Primitives.AesProof
