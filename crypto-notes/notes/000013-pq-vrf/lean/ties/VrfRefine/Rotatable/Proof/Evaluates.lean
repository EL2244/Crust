import VrfRefine.Rotatable.Proof.Keys
import VrfRefine.Rotatable.Proof.List.ShardNew
import VrfRefine.Rotatable.Proof.Trace
/-! # Secret keys and labels -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
variable {cap : ℕ} {g : Table cap} {long : Bool} [X : Ext] (hX : Computes X g)

omit X hX in
theorem write_secret {sk k} (h : IsSecret g long sk k) : keys.SecretKey.to_bytes sk
    ⦃ b => bytes b.val = le (keyBits long / 8) (numb Fin.val k.1) ++ le 16 (Pub.pair k.2).1 ⦄ := by
  have ⟨_, _⟩ := keyBits_range long
  have := Rust.usize_big
  simp only [keys.SecretKey.to_bytes, lift, bind_tc_ok, h.pub.size]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  refine spec_bind (write_spec _ _ n (by simp; omega) (by simp; omega)) fun b hb => ?_
  have := congrArg List.length hb
  refine spec_mono (Rust.extend_spec b _ (by simp [le] at this ⊢; omega)) fun r hr => ?_
  rw [hr, Rust.bytes_append, hb, Rust.to_slice_val, Rust.to_slice_val, show bytes (core.num.U128.to_le_bytes sk.public.seed).val = le 16 _ by
    simpa [core.num.U128.to_le_bytes, le_eq] using Rust.toLE_bytes 16 sk.public.seed.bv, pair_eq h.pub, h.key, hn, hi]; rfl
omit X hX in
theorem bits_take (b : Bytes) : (bits Fin.val (number (b.take (keyBits long / 8))) : Key long) = bits Fin.val (number b) := by
  funext i
  have : i.val < keyBits long := i.2
  have := keyBits_eq long
  refine (congrArg (bit · _) (number_part b 0 _)).trans ?_
  rw [bit_field, if_pos (by omega), mul_zero, zero_add]; rfl
include hX
theorem read_secret (b : Slice U8) : keys.SecretKey.from_bytes (size long) b
    ⦃ r => Matches (IsSecret g long) r (val g (readSecret long (bytes b.val))) ⦄ := by
  have ⟨_, _⟩ := keyBits_range long
  unfold keys.SecretKey.from_bytes keys.SEED_BYTES readSecret
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · rw [if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  have e : b.val.length = keyBits long / 8 + 16 := by scalar_tac
  rw [if_pos (by simpa)]
  step as ⟨s, hs, ls⟩
  refine spec_bind (key_from_bytes_spec s (by simpa [hn, hi] using ls)) ?_
  rintro _ ⟨key, rfl, hk⟩
  simp only [try_run, bind_tc_ok]
  step as ⟨x, hx⟩
  refine spec_bind (new_secret_spec hX hk x) fun sk h => (spec_ok _).2 ⟨_, ?_, h⟩
  rw [val_map, hs, hx, hn, hi, List.slice, List.drop_zero, Nat.sub_zero, Rust.bytes_take, bits_take,
    ← List.take_of_length_le (l := (bytes b.val).drop _) (i := 16) (by simp; omega), number_part]
theorem generate_spec {G : Type} (I : rng.CryptoRng G) (s s' s'' : G) (odd : Bool) (k seed : Bytes) (hk : k.length = keyBits long / 8)
    (hs : seed.length = 16) (d : Draws I s k s') (d' : Draws I s' seed s'') : keys.SecretKey.generate I (size long) (parity odd) s
      ⦃ r t => t = s'' ∧ Matches (IsSecret g long) r (some (val g (keygen long odd k seed))) ⦄ := by
  have ⟨_, _⟩ := keyBits_range long
  unfold keys.SecretKey.generate keys.SEED_BYTES
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  step as ⟨a, ha, _⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (d a.slice (by simp [show a.slice.val = a.val from rfl, ha]; omega)) ?_
  rintro ⟨_, _, kb⟩ ⟨rfl, rfl, hkb⟩
  simp only [try_run, bind_tc_ok, Std.uncurry]
  step as ⟨b, hb, _⟩
  refine spec_bind (d' b.slice (by simp [show b.slice.val = b.val from rfl, hb, hs])) ?_
  rintro ⟨_, _, sb⟩ ⟨rfl, rfl, hsb⟩
  simp only [try_run, bind_tc_ok, Std.uncurry]
  have lk : kb.val.length = keyBits long / 8 := by rw [← hk, ← hkb]; simp
  have ls : sb.val.length = 16 := by rw [← hs, ← hsb]; simp
  refine spec_bind (load_number_spec _ 0#usize (by rw [deref_val]; exact ls.ge)) fun x hx => ?_
  replace hx : x.val = number seed := by
    rw [hx, deref_val, show (⟨sb⟩ : alloc.vec.Vec U8).val = sb.val from rfl, hsb]
    exact (Nat.mod_eq_of_lt (by simpa [hs] using number_lt seed)).trans (by simp)
  have lt : x.val < 2 ^ 128 := x.bv.isLt
  have even : (x &&& ~~~1#u128).val = 2 * (x.val / 2) := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [UScalar.val_and, show (~~~1#u128 : U128).val = (2 ^ 127 - 1) * 2 ^ 1 by decide +kernel, mul_comm 2, show x.val / 2 * 2 =
      x.val / 2 ^ 1 * 2 ^ 1 from rfl]
    simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases c : 1 ≤ j
    · by_cases c' : j < 128
      · simp [c, show j - 1 < 127 by omega, show j - 1 + 1 = j by omega]
      · simp [c, show j - 1 + 1 = j by omega, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c')))]
    · simp [c]
  have rest (y : U128) (hy : y.val = 2 * (number seed / 2) + odd.toNat) : ∃ key sk, ascon.Key.from_bytes (size long)
      (alloc.vec.Vec.deref ⟨kb⟩) = ok (.Ok key) ∧ keys.SecretKey.new (size long) key y = ok sk ∧
      IsSecret g long sk (val g (keygen long odd k seed)) := by
    obtain ⟨_, e, key, rfl, h⟩ := spec_imp_exists (key_from_bytes_spec (long := long) (alloc.vec.Vec.deref ⟨kb⟩) (by rw [deref_val]; exact lk))
    obtain ⟨sk, e', h'⟩ := spec_imp_exists (new_secret_spec hX h y)
    rw [deref_val, show (⟨kb⟩ : alloc.vec.Vec U8).val = kb.val from rfl, hkb, hy] at h'
    exact ⟨key, sk, e, e', h'⟩
  cases odd
  · obtain ⟨key, sk, e, e', h⟩ := rest _ (by rw [even, hx]; rfl)
    simp only [parity, Bool.false_eq_true, if_false, bind_tc_ok, e, e', try_run, Std.uncurry]
    exact (spec_ok _).2 ⟨rfl, _, rfl, h⟩
  · obtain ⟨key, sk, e, e', h⟩ := rest ((x &&& ~~~1#u128) ||| 1#u128) (by
      rw [UScalar.val_or, even, hx]; exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) _).symm)
    simp only [parity, if_true, bind_tc_ok, e, e', try_run, Std.uncurry]
    exact (spec_ok _).2 ⟨rfl, _, rfl, h⟩
theorem rotator_keys_spec {old new k k'} (h : IsSecret g long old k) (h' : IsSecret g long new k') : rotation.Rotator.impl.new old new
    ⦃ r => (opt r).elim (k.2.odd = k'.2.odd) fun x => k.2.odd ≠ k'.2.odd ∧ x.old = old ∧ x.new = new ∧
      e320 x.remask.factor = (remask k.2 k'.2).1 ∧ e320 x.remask.offset = (remask k.2 k'.2).2 ⦄ := by
  simp only [rotation.Rotator.impl.new, keys.SecretKey.public_key, bind_tc_ok]
  refine spec_bind (rotation_new_spec hX h.pub h'.pub) ?_
  rintro (x | e) hx
  · simp only [try_run, bind_tc_ok]
    exact spec_bind (between_spec h.pub h'.pub) fun m hm => spec_bind (trace_new_spec hx.2.2.circuit) fun t _ =>
      (spec_ok _).2 ⟨hx.1, rfl, rfl, hm⟩
  · simp only [try_run, bind_tc_ok]; exact (spec_ok _).2 hx
theorem evaluates_all : Evaluates g long where
  readSecret := read_secret hX
  writeSecret _ _ := write_secret
  keygen _ := generate_spec hX
  next G I s sk k h := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (parity_spec h.pub)
    simp only [keys.SecretKey.generate_next, e, bind_tc_ok, h.pub.size]
    cases k.2.odd <;> exact bind_tc_ok ..
  label T I f x sk k hI h := by
    unfold keys.SecretKey.label
    refine spec_bind (hI x) fun s hs => spec_bind (point_spec hX h.pub s) fun a ha => spec_mono (label_of_point_spec h a) fun y hy => ?_
    rw [hy, ha, hs, Bytes.eval, val_map]; rfl
  relabel old new k k' y h h' := by
    refine spec_bind (rotator_keys_spec hX h h') ?_
    rintro (x | e) hx
    · obtain ⟨ne, rfl, rfl, hm⟩ := hx
      simp only [opt, Option.elim_some, rotation.Rotator.relabel, map_eq_pure_bind, bind_assoc, pure_bind]
      refine spec_bind (point_of_label_spec h y) fun a ha => spec_bind (apply_spec _ a) fun b hb =>
        spec_bind (label_of_point_spec h' b) fun r hr => (spec_ok _).2 ?_
      rw [if_neg ne]
      refine congrArg some (hr.trans ?_)
      have : e320 b = k'.2.α * ((e320 a - k.2.β) / k.2.α) + k'.2.β := by
        rw [hb, hm.1, hm.2, CharTwo.sub_eq_add]
        simp only [remask, Units.val_div_eq_div_val]; ring
      rw [this, ha]; rfl
    · exact (spec_ok _).2 (if_pos hx).symm
end VrfRefine.Rotatable
