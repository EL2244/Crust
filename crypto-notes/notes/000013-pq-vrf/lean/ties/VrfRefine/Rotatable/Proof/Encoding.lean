import VrfRefine.Rotatable.Proof.Gadget
import VrfRefine.Rotatable.Proof.Reading
/-! # Proofs and their bytes -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust (nextOf Span index_loop)
open Aeneas.Std.WP ControlFlow
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L} {N : ℕ}
open vole.params

theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes, le_eq] using Rust.toLE_bytes 16 x.bv
theorem le_field (k m x : ℕ) {a n : ℕ} (ha : a = 8 * k) (hn : n = 8 * m) : le k x ++ le m (field x a n) = le (k + m) x := by
  rw [ha, hn, le_add, field, le_mod]
theorem mod_xor_field (x a n : ℕ) : x % 2 ^ a ^^^ field x a n % 2 ^ n * 2 ^ a = x % 2 ^ (a + n) := eq_of_bit fun i => by
  simp only [bit_xor, bit_mod, bit_mul_pow, bit_field]
  by_cases c : i < a
  · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
  · rw [if_neg c, if_pos (by omega), zero_add]
    by_cases d : i < a + n
    · rw [if_pos d, if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel' (by omega)]
    · rw [if_neg d, if_neg (by omega)]
theorem le_dig (a : Array U8 32#usize) : le 32 (dig a) = bytes a.val := by
  have := le_number (bytes a.val)
  rwa [Rust.bytes_length, a.property] at this
section
variable {x k a n : ℕ} (out : alloc.vec.Vec U8) (h : bytes out.val = le k x) (ha : a = 8 * k)
include h
theorem out_length : out.val.length = k := by simpa using congrArg List.length h
include ha
theorem write_elements_spec (s : Slice U128) (hs : nats s.val = (List.range n).map fun i => field x (a + i * 128) 128)
    (hm : k + 16 * n ≤ 2 ^ 30) : vole.proof.write_elements out s ⦃ r => bytes r.val = le (k + 16 * n) x ⦄ := by
  obtain ⟨l, hs⟩ := of_range hs
  refine spec_mono (each_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = le (k + 16 * j) x) _ _ _ (by simp) h ?_
    fun _ _ _ e => by simp [vole.proof.write_elements_loop.body, e]) fun r hr => by simpa [l] using hr
  intro i it it' v hi e hv
  simp only [vole.proof.write_elements_loop.body, e, bind_tc_ok, lift, arch.poly.Gf128.bits]
  have := out_length v hv
  step as ⟨y, hy⟩
  step as ⟨w, hw⟩
  refine ⟨_, rfl, ?_⟩
  rw [hw, Rust.bytes_append, hv, Rust.to_slice_val, u128_to_le, hy, hs, le_field _ _ _ (by omega) rfl]; rfl
theorem seeds_spec (s : alloc.vec.Vec U128) (hs : nats s.val = (List.range n).map fun i => field x (a + i * 128) 128)
    (hm : k + 16 * n ≤ 2 ^ 30) : vole.proof.Proof.to_bytes_loop2 ⟨0#usize, s.len⟩ s out ⦃ r => bytes r.val = le (k + 16 * n) x ⦄ := by
  obtain ⟨l, hs⟩ := of_range hs
  refine spec_mono (each_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = le (k + 16 * j) x) _ _ _ (by simp) h ?_
    fun _ _ _ e => by simp [vole.proof.Proof.to_bytes_loop2.body, e]) fun r hr => by simpa [l] using hr
  intro i it it' v hi e hv
  simp only [vole.proof.Proof.to_bytes_loop2.body, e, bind_tc_ok, lift]
  have := out_length v hv
  step as ⟨y, hy⟩
  step as ⟨w, hw⟩
  refine ⟨_, rfl, ?_⟩
  rw [hw, Rust.bytes_append, hv, Rust.to_slice_val, u128_to_le, hy, hs, le_field _ _ _ (by omega) rfl]; rfl
theorem digests_spec (s : alloc.vec.Vec (Array U8 32#usize))
    (hs : s.val.map dig = (List.range n).map fun i => field x (a + i * 256) 256)
    (hm : k + 32 * n ≤ 2 ^ 30) : vole.proof.Proof.to_bytes_loop3 ⟨0#usize, s.len⟩ s out ⦃ r => bytes r.val = le (k + 32 * n) x ⦄ := by
  obtain ⟨l, hs⟩ := of_range hs
  refine spec_mono (each_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = le (k + 32 * j) x) _ _ _ (by simp) h ?_
    fun _ _ _ e => by simp [vole.proof.Proof.to_bytes_loop3.body, e]) fun r hr => by simpa [l] using hr
  intro i it it' v hi e hv
  simp only [vole.proof.Proof.to_bytes_loop3.body, e, bind_tc_ok, lift]
  have := out_length v hv
  step as ⟨y, hy⟩
  step as ⟨w, hw⟩
  refine ⟨_, rfl, ?_⟩
  rw [hw, Rust.bytes_append, hv, Rust.to_slice_val, ← le_dig, hy, hs, le_field _ _ _ (by omega) rfl]; rfl
end
theorem to_bytes_spec (hF : Numbered g F N) {p x} (h : Spells F p x) :
    vole.proof.Proof.to_bytes p ⦃ v => bytes v.val = le F.length x ⦄ := by
  obtain ⟨⟨e1, e2⟩, ⟨h0, s0⟩, ⟨h1, s1⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := spells_iff.1 h
  have := hF.bytes; have := hF.short; have := hF.few; have := Rust.usize_big
  rw [length_eq hF]
  rw [← e1, ← e2] at *
  obtain ⟨l0, h0⟩ := of_range h0
  obtain ⟨l1, h1⟩ := of_range h1
  unfold vole.proof.Proof.to_bytes vole.proof.Proof.to_bytes_loop0 vole.proof.Proof.to_bytes_loop1
  have ⟨_, _, p1, _, _, _, p2⟩ := params
  step as ⟨m, hm⟩
  rw [← hm] at h1 s1 h2 h3 h4 h5 h6 h7 h8 h9
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [p1] at ha
  rw [p2] at hb
  step as ⟨c, hc⟩
  step as ⟨z0, hz, hz'⟩
  unfold Sized at *
  refine spec_bind (each_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = z0.val.length ∧
    num r.val = x % 2 ^ (k * p.shape.witness_bits.val)) _ _ _ (by simp) (by simp [hz', Nat.mod_one]) ?_
    fun _ _ _ e => by simp [vole.proof.Proof.to_bytes_loop0.body, e]) fun z1 ⟨k1, k1'⟩ => ?_
  · rintro i it it' v hi e ⟨l, hv⟩
    simp only [vole.proof.Proof.to_bytes_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have := Nat.mul_le_mul_right p.shape.witness_bits.val (show i.val + 1 ≤ 11 by omega)
    rw [Nat.succ_mul] at this
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    have := s0 y (hy ▸ List.getElem_mem _)
    refine spec_bind (put_all_spec _ _ _ _ (show _ ≤ 64 * v.val.length by omega) (by omega) (by rw [Rust.deref_val]; omega))
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, r1.trans l, r2.trans ?_⟩
    rw [Rust.deref_val, hy, h0, hj, Nat.succ_mul, ← mod_xor_field, ← hv]; rfl
  refine spec_bind (each_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = z0.val.length ∧
    num r.val = x % 2 ^ (p.shape.witness_bits.val * 11 + k * m.val)) _ _ _ (by simp) ⟨k1, by simp [k1', p1, Nat.mul_comm]⟩ ?_
    fun _ _ _ e => by simp [vole.proof.Proof.to_bytes_loop1.body, e]) fun z2 ⟨k2, k2'⟩ => ?_
  · rintro i it it' v hi e ⟨l, hv⟩
    simp only [vole.proof.Proof.to_bytes_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have := Nat.mul_le_mul_right m.val (show i.val + 1 ≤ 312 by omega)
    rw [Nat.succ_mul] at this
    step as ⟨t, ht⟩
    rw [p1] at ht
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    have := s1 y (hy ▸ List.getElem_mem _)
    refine spec_bind (put_all_spec _ _ _ _ (show _ ≤ 64 * v.val.length by omega) (by omega) (by rw [Rust.deref_val]; omega))
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, r1.trans l, r2.trans ?_⟩
    rw [Rust.deref_val, hy, h1, hu, ht, hj, Nat.succ_mul, ← Nat.add_assoc, ← mod_xor_field, ← hv]; rfl
  step as ⟨_, _⟩
  step as ⟨s, hs⟩
  refine spec_bind (write_spec _ _ _ (by rw [Rust.deref_val]; omega) (by simp; omega)) fun o1 ho1 => ?_
  rw [Rust.deref_val, k2', p2, show _ + 312 * m.val = 8 * s.val by omega, le_mod] at ho1
  refine spec_bind (write_elements_spec o1 ho1 (by omega) _ ((congrArg nats (Rust.deref_val _)).trans h2) (by omega)) fun o2 ho2 => ?_
  refine spec_bind (write_elements_spec o2 ho2 (by omega) _ ((congrArg nats (Rust.deref_val _)).trans h3) (by omega)) fun o3 ho3 => ?_
  refine spec_bind (write_elements_spec o3 ho3 (by omega) _ ((congrArg nats (Rust.deref_val _)).trans h4) (by omega)) fun o4 ho4 => ?_
  refine spec_bind (seeds_spec o4 ho4 (by omega) _ h5 (by omega)) fun o5 ho5 => ?_
  refine spec_bind (digests_spec o5 ho5 (by omega) _ h6 (by omega)) fun o6 ho6 => ?_
  simp only [lift, bind_tc_ok]
  have := out_length o6 ho6
  refine spec_bind (Rust.extend_spec _ _ (by simp; omega)) fun o7 ho7 => ?_
  refine spec_bind (Rust.extend_spec _ _ (by simp [ho7]; omega)) fun o8 ho8 => ?_
  refine spec_mono (Rust.extend_spec _ _ (by simp [ho8, ho7]; omega)) fun o9 ho9 => ?_
  simp only [ho9, ho8, ho7, Rust.bytes_append, Rust.to_slice_val, ho6, u128_to_le, Rust.u32_to_le, ← le_eq, h7, h8, h9]
  rw [le_field _ _ _ (by omega) rfl, le_field _ _ _ (by omega) rfl, le_field _ _ _ (by omega) rfl]
  congr 1; omega

theorem field_join (lay : List (ℕ × ℕ)) (fields : List (List ℕ)) (h : fields.length = lay.length)
    (fit : ∀ n < lay.length, fields[n]!.length ≤ lay[n]!.2 ∧ ∀ y ∈ fields[n]!, y < 2 ^ lay[n]!.1) (n i : ℕ) (hn : n < lay.length)
    (hi : i < lay[n]!.2) : field ((lay.zip fields).foldr (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0)
      (((lay.take n).map fun y => y.1 * y.2).sum + i * (lay.getD n 0).1) (lay.getD n 0).1 = fields[n]!.getD i 0 := by
  induction lay generalizing fields n with
  | nil => simp at hn
  | cons y lay ih =>
    obtain _ | ⟨l, fields⟩ := fields
    · simp at h
    obtain ⟨w, c⟩ := y
    obtain ⟨f1, f2⟩ : l.length ≤ c ∧ ∀ y ∈ l, y < 2 ^ w := fit 0 (by simp)
    have lt : Nat.ofDigits (2 ^ w) l < 2 ^ (w * c) :=
      (ofDigits_lt l f2).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ f1))
    rw [List.zip_cons_cons, List.foldr_cons]
    refine eq_of_bit fun j => ?_
    rw [bit_field, bit_add lt]
    cases n with
    | zero =>
      change (if j < w then if 0 + i * w + j < w * c then bit _ (0 + i * w + j) else _ else _) = bit (l.getD i 0) j
      have hi : (i + 1) * w ≤ c * w := Nat.mul_le_mul_right w hi
      split
      · next b =>
        rw [if_pos (by linarith), bit_ofDigits (by omega) _ f2, Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.add_mul_mod_self_right, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, Nat.zero_add]
      · refine (bit_of_lt (k := w) ?_ (by omega)).symm
        rw [List.getD_eq_getElem?_getD]
        cases e : l[i]?
        exacts [Nat.two_pow_pos w, f2 _ (List.mem_of_getElem? e)]
    | succ n =>
      have := congrArg (bit · j) (ih fields (by simpa using h) (fun k hk => by simpa using fit (k + 1) (by simpa using hk)) n
        (by simpa using hn) (by simpa using hi))
      simp only [bit_field] at this
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, List.getElem!_cons_succ, Nat.add_assoc,
        Nat.add_sub_cancel_left, Nat.not_lt.2 (Nat.le_add_right ..), if_false] at this ⊢
      exact this
omit [Fintype W] in
/-- The number that lists of items give, as in Form.encode. A short list is filled with zeros. -/
theorem item_join (F : Form cap L) (fields : List (List ℕ)) (h : fields.length = 9)
    (fit : ∀ n < 9, fields[n]!.length ≤ F.layout[n]!.2 ∧ ∀ y ∈ fields[n]!, y < 2 ^ F.layout[n]!.1) (n i : ℕ) (hn : n < 9)
    (hi : i < F.layout[n]!.2) : F.item ((F.layout.zip fields).foldr
      (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0) n i = fields[n]!.getD i 0 :=
  field_join F.layout fields h fit n i hn hi
end VrfRefine.Rotatable
