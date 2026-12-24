import VrfRefine.Rotatable.Proof.Numbers
/-! # Bits and strings -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust (nextOf Span index_loop)
open Aeneas.Std.WP ControlFlow

/-- A loop on a range that returns its state. -/
theorem each_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : ℕ → σ → Prop) (a b : Usize) (s : σ)
    (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) : loop body (⟨a, b⟩, s) ⦃ I b.val ⦄ :=
  index_loop body I _ a b s hab h0 hs fun it it' s e h => by rw [hd it it' s e, spec_ok]; exact ⟨s, rfl, h⟩
@[simp] theorem branch_ok {α ε : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
@[simp] theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem low_bit {ty} (x : UScalar ty) {y n i : ℕ} (h : x.val = y >>> i) (hn : 0 < n) : x.val % 2 ^ n &&& 1 = (bit y i).val := by
  rw [bit_val, Nat.and_one_is_mod, h, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hn.ne')
theorem cast64 {ty} (x : UScalar ty) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := UScalar.cast_val_eq _ x

@[step] theorem bit_of_spec (s : Slice U64) (i : Usize) (h : i.val / 64 < s.val.length) :
    bits.Bit.of s i ⦃ b => IsBit b (bit (num s.val) i.val) ⦄ := by
  unfold bits.Bit.of
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  step as ⟨x, hx, _⟩
  simp only [lift, bind_tc_ok, spec_ok, IsBit]
  rw [bit_num, bit_val, UScalar.val_and, hx, hw, hr, ← ha, getElem!_pos s.val a.val (by omega), Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _
@[step] theorem of_number_spec (x : U128) (i : Usize) (h : i.val < 128) :
    bits.Bit.of_number x i ⦃ b => IsBit b (bit x.val i.val) ⦄ := by
  unfold bits.Bit.of_number
  step as ⟨y, hy, _⟩
  simp only [lift, bind_tc_ok, spec_ok, IsBit]
  rw [UScalar.val_and, cast64]
  exact low_bit y hy (by omega)
@[step] theorem dot_bit_spec (a b : U128) :
    bits.Bit.dot a b ⦃ r => IsBit r (∑ i ∈ Finset.range 128, bit a.val i * bit b.val i) ⦄ := by
  unfold bits.Bit.dot bits.Bit.dot_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (each_loop _ (fun k x => ∀ j, bit x.val j = ∑ i ∈ Finset.range (2 ^ k), bit (a &&& b).val (j + i)) _ _ _
    (by simp) (by simp) ?_ fun _ _ _ e => by simp [bits.Bit.dot_loop.body, e]) fun x hx => ?_
  · intro i it it' x hi e h
    simp only [bits.Bit.dot_loop.body, e, bind_tc_ok, lift]
    have hi' : i.val < 7 := hi
    have : i.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    have p : 2 ^ i.val ≤ 2 ^ 6 := Nat.pow_le_pow_right two_pos (by omega)
    step as ⟨k, hk, _⟩
    have hk : k.val = 2 ^ i.val := by rw [hk, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨y, hy, _⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_xor, bit_xor, hy, Nat.shiftRight_eq_div_pow, bit_div, h, h, hk, pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc, Nat.add_left_comm]
  · rw [spec_ok, IsBit, UScalar.val_and, cast64]
    refine (low_bit x (y := x.val) (i := 0) rfl (by omega)).trans ?_
    simp [hx, bit_and]
theorem IsBit.cases {b v} (h : IsBit b v) : (v = 0 ∧ b.val = 0) ∨ (v = 1 ∧ b.val = 1) := by
  rw [h]; clear h; revert v; decide
@[step] theorem is_set_spec {v} (b : U64) (h : IsBit b v) : bits.Bit.is_set b ⦃ r => r = decide (v = 1) ⦄ := by
  rcases h.cases with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp [bits.Bit.is_set, UScalar.eq_equiv, e]
@[step] theorem mask_spec {v} (b : U64) (h : IsBit b v) : bits.Bit.mask b ⦃ r => r.val = v.val * (2 ^ 64 - 1) ⦄ := by
  unfold bits.Bit.mask
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx]
  rcases h.cases with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> rfl
@[step] theorem words_spec (n : Usize) : bits.words n ⦃ r => r.val = (n.val + 63) / 64 ⦄ := by
  unfold bits.words
  step as ⟨x, hx⟩
  exact hx
@[step] theorem zeros_spec (n : Usize) : bits.zeros n ⦃ r => Sized n.val r.val ∧ num r.val = 0 ⦄ := by
  unfold bits.zeros
  step as ⟨x, hx⟩
  step as ⟨v, hv, _⟩
  rw [hv]; exact ⟨by simp [Sized, hx], num_zeros _⟩
@[step] theorem put_spec {v} (s : Slice U64) (i : Usize) (b : U64) (hb : IsBit b v) (h : i.val / 64 < s.val.length) :
    bits.put s i b ⦃ r => r.val.length = s.val.length ∧ num r.val = num s.val ^^^ v.val * 2 ^ i.val ⦄ := by
  unfold bits.put
  step as ⟨r, hr⟩
  step as ⟨x, hx, _⟩
  step as ⟨q, hq⟩
  step as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  have lt : v.val * 2 ^ r.val < 2 ^ 64 := by
    have : 2 ^ r.val < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ v.val_lt)).trans_lt (by omega)
  rw [ht, Slice.set_val_eq, num_set_xor _ (by omega) lt, Nat.mul_assoc, ← pow_add, hr, hq, Nat.mod_add_div]
  · simp
  · rw [UScalar.val_xor, hw, hx, hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using lt)]
@[step] theorem put_all_spec (s : Slice U64) (a : Usize) (o : Slice U64) (n : Usize) (hs : a.val + n.val ≤ 64 * s.val.length)
    (hm : a.val + n.val ≤ Usize.max) (ho : n.val ≤ 64 * o.val.length) : bits.put_all s a o n
    ⦃ r => r.val.length = s.val.length ∧ num r.val = num s.val ^^^ num o.val % 2 ^ n.val * 2 ^ a.val ⦄ := by
  refine each_loop _ (fun k (r : Slice U64) => r.val.length = s.val.length ∧ num r.val = num s.val ^^^ num o.val % 2 ^ k * 2 ^ a.val)
    _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ fun _ _ _ e => by simp [bits.put_all_loop.body, e]
  rintro i it it' x hi e ⟨h1, h2⟩
  simp only [bits.put_all_loop.body, e, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  step as ⟨y, hy, hy'⟩
  refine ⟨_, rfl, hy.trans h1, ?_⟩
  rw [hy', h2, mod_succ_xor, xor_mul_pow, Nat.xor_assoc, hj, Nat.mul_assoc, ← pow_add, Nat.add_comm]
@[step] theorem add_spec (s o : Slice U64) (h : o.val.length ≤ s.val.length) :
    bits.add s o ⦃ r => r.val.length = s.val.length ∧ num r.val = num s.val ^^^ num o.val ⦄ := by
  unfold bits.add bits.add_loop
  dsimp only
  step as ⟨p, back, hp, hl, hb⟩
  refine spec_bind (each_loop _ (fun k (r : Slice U64) => r.val.length = o.val.length ∧ num r.val = num p.val ^^^ num (o.val.take k))
    _ _ _ (by simp) ⟨by simpa using hl, by simp⟩ ?_ fun _ _ _ e => by simp [bits.add_loop.body, e]) fun x ⟨h1, h2⟩ => ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [bits.add_loop.body, e, bind_tc_ok, lift]
    have hi : i.val < o.val.length := by simpa using hi
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], ?_⟩
    rw [hy, Slice.set_val_eq, num_set_xor _ (by omega) u.hBounds (by rw [UScalar.val_xor, hw]), h2, Nat.xor_assoc,
      List.take_succ_eq_append_getElem hi, num_append, ← hu, add_eq_xor, num_cons, List.length_take_of_le hi.le]
    · simp [Nat.mul_comm]
    · intro j
      rw [Nat.mul_comm (2 ^ _), bit_mul_pow]; split
      · exact .inl (bit_of_lt (num_lt _) ‹_›)
      · exact .inr rfl
  · rw [spec_ok, hb]
    have e : s.val.setSlice! 0 x.val = x.val ++ s.val.drop o.val.length := by simp [List.setSlice!, h1, h]
    refine ⟨by simp, eq_of_bit fun i => ?_⟩
    rw [e, num_append, bit_add (num_lt _), h2, hp, bit_xor, bit_xor, num_drop, bit_div, h1]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, Slice.len_val, Slice.length, List.take_length, num_take, bit_mod]
    split
    · rfl
    · rw [bit_of_lt (num_lt o.val) (by omega), add_zero, Nat.add_sub_cancel' (by omega)]
@[step] theorem cut_spec (s : Slice U64) (n : Usize) (h : (n.val + 63) / 64 ≤ s.val.length) :
    bits.cut s n ⦃ r => Sized n.val r.val ∧ num r.val = num s.val % 2 ^ n.val ⦄ := by
  unfold bits.cut
  step as ⟨w, hw⟩
  step as ⟨p, hp, hl⟩
  step as ⟨v, hv⟩
  have e : v.val = s.val.take w.val := by rw [show v.val = p.val by rw [hv]; rfl, hp]; simp [List.slice]
  have l : v.val.length = w.val := by rw [e]; simp; omega
  step as ⟨r, hr⟩
  split
  · have c : r.val ≠ 0 := by scalar_tac
    step as ⟨r', hr'⟩
    step as ⟨o, ho, _⟩
    have ho : o.val = 2 ^ (n.val % 64) := by
      rw [ho, hr', Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right one_lt_two (show n.val % 64 < 64 by omega))
    have := Nat.two_pow_pos (n.val % 64)
    step as ⟨m, hm⟩
    step as ⟨q, hq⟩
    step as ⟨x, back, hx, hb⟩
    simp only [lift, bind_tc_ok, spec_ok, hb, alloc.vec.Vec.set_val_eq]
    refine ⟨by simp [Sized, l, hw], eq_of_bit fun i => ?_⟩
    rw [bit_num_set _ (by omega), Rust.Scalar.and_low (k := n.val % 64) (by rw [hm, ho]), bit_mod, bit_mod]
    have b : ∀ i, bit (num v.val) i = if i < 64 * w.val then bit (num s.val) i else 0 := fun i => by rw [e, num_take, bit_mod]
    by_cases c : i / 64 = q.val
    · have := b i
      rw [bit_num, c, getElem!_pos v.val q.val (by omega), ← hx, if_pos (by omega)] at this
      rw [if_pos c, this]; exact if_congr (by omega) rfl rfl
    · rw [if_neg c, b]; exact if_congr (by omega) rfl rfl
  · have c : r.val = 0 := by scalar_tac
    rw [spec_ok, e, num_take, show 64 * w.val = n.val by omega]
    exact ⟨by rw [← e, Sized, l, hw], rfl⟩
@[step] theorem read_spec (b : Slice U8) (a n : Usize) (h : a.val + n.val ≤ 8 * b.val.length) (hm : a.val + n.val ≤ Usize.max) :
    bits.read b a n ⦃ r => Sized n.val r.val ∧ num r.val = field (number (bytes b.val)) a.val n.val ⦄ := by
  unfold bits.read
  step as ⟨z, hz, hz'⟩
  refine each_loop _ (fun k (r : alloc.vec.Vec U64) => Sized n.val r.val ∧ num r.val = field (number (bytes b.val)) a.val k)
    _ _ _ (by simp) ⟨hz, by simp [hz', field, Nat.mod_one]⟩ ?_ fun _ _ _ e => by simp [bits.read_loop.body, e]
  rintro i it it' x hi e ⟨h1, h2⟩
  simp only [bits.read_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step as ⟨j, hj⟩
  step as ⟨q, hq⟩
  step as ⟨y, hy⟩
  step as ⟨j', hj'⟩
  step as ⟨r, hr⟩
  step as ⟨t, ht, _⟩
  have hb : IsBit (UScalar.cast .U64 t &&& 1#u64) (bit (number (bytes b.val)) (a.val + i.val)) := by
    rw [IsBit, UScalar.val_and, cast64, bit_number, Rust.bytes_getD (by omega)]
    refine low_bit t ?_ (by omega)
    simp only [ht, hy, hr, hj', hq, hj]
  unfold Sized at h1
  step with put_spec _ _ _ hb (show i.val / 64 < x.val.length by omega) as ⟨u, hu, hu'⟩
  refine ⟨_, rfl, hu.trans h1, hu'.trans ?_⟩
  rw [field, mod_succ_xor, bit_div, ← field, ← h2]; rfl
@[step] theorem write_spec (out : alloc.vec.Vec U8) (s : Slice U64) (n : Usize) (h : n.val ≤ 8 * s.val.length)
    (hm : out.val.length + n.val ≤ Usize.max) : bits.write out s n ⦃ r => bytes r.val = bytes out.val ++ le n.val (num s.val) ⦄ := by
  refine each_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ le k (num s.val))
    _ _ _ (by simp) (by simp [le]) ?_ fun _ _ _ e => by simp [bits.write_loop.body, e]
  rintro i it it' x hi e h
  simp only [bits.write_loop.body, e, bind_tc_ok, lift]
  have l := congrArg List.length h
  simp only [Rust.bytes_length, List.length_append, le_length] at l
  step as ⟨q, hq⟩
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  step as ⟨m, hm⟩
  step as ⟨t, ht, _⟩
  step as ⟨y, hy⟩
  refine ⟨_, rfl, ?_⟩
  rw [hy, Rust.bytes_append, h, le_add, List.append_assoc]
  congr 2
  refine number_inj (by simp) (eq_of_bit fun j => ?_)
  rw [number_le, number_eq, Rust.bytes_cons, Rust.bytes_nil, Rust.number_one, UScalar.cast_val_eq, bit_mod, bit_mod, ht,
    Nat.shiftRight_eq_div_pow, bit_div, bit_div, bit_num]
  refine ite_congr rfl (fun c => ?_) fun _ => rfl
  have c : j < 8 := c
  rw [show (8 * i.val + j) / 64 = q.val by omega, getElem!_pos s.val q.val (by omega), hw]
  congr 1; omega
@[step] theorem take_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + N.val ≤ b.val.length) :
    bits.take N b a ⦃ r => r.val = (b.val.drop a.val).take N.val ⦄ := by
  unfold bits.take
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨e, he⟩
  step as ⟨p, hp, hl⟩
  have : (Array.repeat N 0#u8).to_slice.length = p.length := by rw [hl, he]; simp
  step as ⟨q, hq⟩
  rw [Array.from_slice_val _ _ (by simp_all), hq, hp, he]
  simp [List.slice]
@[step] theorem load_spec (b : Slice U8) (a : Usize) (h : a.val + 8 ≤ b.val.length) :
    bits.load b a ⦃ r => r.val = field (number (bytes b.val)) (8 * a.val) 64 ⦄ := by
  unfold bits.load
  step as ⟨x, hx⟩
  rw [Rust.u64_from_le, hx, Rust.bytes_take, Rust.bytes_drop]
  exact number_part _ _ 8
@[step] theorem load_number_spec (b : Slice U8) (a : Usize) (h : a.val + 16 ≤ b.val.length) :
    bits.load_number b a ⦃ r => r.val = field (number (bytes b.val)) (8 * a.val) 128 ⦄ := by
  unfold bits.load_number
  step as ⟨x, hx⟩
  rw [Rust.u128_from_le, hx, Rust.bytes_take, Rust.bytes_drop]
  exact number_part _ _ 16
@[step] theorem numbers_spec {G : Type} (I : rng.CryptoRng G) (s : G) (n : Usize) {s' b} (hn : n.val ≤ 2 ^ 20)
    (hb : b.length = 16 * n.val) (h : Draws I s b s') : rng.numbers I s n
    ⦃ r t => t = s' ∧ ∃ v, r = .Ok v ∧ nats v.val = (List.range n.val).map fun i => (coins b i).val ⦄ := by
  unfold rng.numbers rng.numbers_loop
  step as ⟨m, hm⟩
  step as ⟨z, _, hz⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (h z.slice (by rw [hb, ← hm]; exact hz)) ?_
  rintro ⟨_, _, o⟩ ⟨rfl, rfl, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (each_loop _ (fun k (v : alloc.vec.Vec U128) => nats v.val = (List.range k).map fun i => (coins (bytes o.val) i).val)
    _ _ _ (by simp) rfl ?_ fun _ _ _ e => by simp [rng.numbers_loop.body, e]) fun v hv => by simpa using hv
  rintro i it it' x hi e h
  simp only [rng.numbers_loop.body, e, bind_tc_ok]
  have l := congrArg List.length h
  simp only [Rust.nats_length, List.length_map, List.length_range, Rust.bytes_length] at l hb
  step as ⟨j, hj⟩
  refine spec_bind (load_number_spec _ j (by simp; omega)) fun y hy => ?_
  step as ⟨w, hw⟩
  refine ⟨_, rfl, ?_⟩
  rw [hw, Rust.nats_append, h, List.range_succ, List.map_append]
  congr 1
  simp only [nats, List.map_singleton, hy, coins, word, Fin.val_ofNat, Nat.mod_eq_of_lt (field_lt ..), Rust.deref_val, Rust.vec_mk_val]
  rw [hj, ← Nat.mul_assoc]
end VrfRefine.Rotatable
