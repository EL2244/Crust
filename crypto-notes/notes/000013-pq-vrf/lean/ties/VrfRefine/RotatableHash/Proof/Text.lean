import VrfRefine.RotatableHash.Proof.Decimal
/-! # The parts of a text -/
namespace VrfRefine.RotatableHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow rotatable_hash Vrf.Transparency.Bytes Vrf.Math
open Rust (bytes nats byte nextOf Span index_loop)
open Common (Bytes)
open Rotatable
variable {M : Bytes}

@[step] theorem number_spec (t) (x : U128) (h : Says t M) : hash.Text.number t x ⦃ r => Says r (M ++ decimal x.val) ⦄ := by
  unfold hash.Text.number
  simp only [lift, bind_tc_ok]
  step as ⟨y, hy, _⟩
  refine spec_mono (decimal_spec _ _ h (by simp)) fun r hr => ?_
  have : x.val < 2 ^ 128 := x.hBounds
  rw [Nat.shiftRight_eq_div_pow] at hy
  convert hr
  simp only [Rust.to_slice_val, Array.make_val, num_cons, num_nil, cast64]; omega
theorem short {n : Usize} (a : Array U64 n) (h : n.val ≤ 16 := by simp) : Short a.to_slice.val := by
  simp only [Short, Rust.to_slice_val, a.property]; omega
@[step] theorem public_key_spec (t) (s y) (h : Says t M) :
    hash.Text.public_key t s y ⦃ r => Says r (M ++ (pair (s.val, num y.val)).repr) ⦄ := by
  unfold hash.Text.public_key
  simp only [lift, bind_tc_ok]
  have := short y
  step*
  convert ‹Says _ _› using 1
  simp [pair, Py.repr, Py.commas, Fin.ext_iff]
theorem wide (x : Usize) : (UScalar.cast .U128 x).val = x.val := by have := Rust.usize_small; scalar_tac
@[step] theorem place_spec (t) (s) (p : Usize) (h : Says t M) :
    hash.Text.place t s p ⦃ r => Says r (M ++ decimal s.val ++ [44, 32] ++ decimal p.val ++ [44, 32]) ⦄ := by
  unfold hash.Text.place
  simp only [lift, bind_tc_ok]
  step*
  convert ‹Says _ _› using 1
  simp only [wide]; simp [Fin.ext_iff]
def sep (i : ℕ) : Bytes := if 0 < i then [44, 32] else []
@[step] theorem separate_spec (t) (i : Usize) (h : Says t M) : hash.Text.separate t i ⦃ r => Says r (M ++ sep i.val) ⦄ := by
  unfold hash.Text.separate sep
  simp only [lift, bind_tc_ok]
  split
  · rw [if_pos (by scalar_tac)]; exact put_spec _ _ h
  · rw [if_neg (by scalar_tac), List.append_nil]; exact (spec_ok _).2 h
theorem commas_concat (l : List Py) (a : Py) : Py.commas (l ++ [a]) = Py.commas l ++ sep l.length ++ a.repr := by
  induction l with
  | nil => simp [Py.commas, sep]
  | cons b l ih => cases l <;> simp_all [Py.commas, sep]
/-- A loop that writes the items of a list. -/
theorem commas_loop {α : Type} (body : Span × hash.Text → Result (ControlFlow (Span × hash.Text) hash.Text)) (l : List α) (f : α → Py)
    (n : Usize) (hn : n.val = l.length) (t) (h : Says t M)
    (hs : ∀ (i : Usize) it it' t M, (hi : i.val < l.length) → nextOf it = ok (some i, it') → Says t M →
      body (it, t) ⦃ r => ∃ t', r = cont (it', t') ∧ Says t' (M ++ sep i.val ++ (f l[i.val]).repr) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, n⟩, t) ⦃ r => Says r (M ++ Py.commas (l.map f)) ⦄ := by
  refine spec_mono (each_loop body (fun k t => Says t (M ++ Py.commas ((l.take k).map f))) _ _ _ (by simp)
    (by simpa [Py.commas] using h) ?_ hd) fun r hr => by simpa [hn] using hr
  intro i it it' t hi e h
  refine spec_mono (hs i it it' t _ (hn ▸ hi) e h) fun r ⟨t', e, h⟩ => ⟨t', e, ?_⟩
  rwa [List.take_succ_eq_append_getElem (hn ▸ hi), List.map_append, List.map_singleton, commas_concat, List.length_map,
    List.length_take_of_le (hn ▸ hi.le), ← List.append_assoc, ← List.append_assoc]

/-! ## Words that are put together from bytes -/
theorem or_step {l : List U64} {x k j s : ℕ} (h : num l = x % 2 ^ k) (hj : j < l.length) (hk : k = 64 * j + s) (hs : s + 8 ≤ 64)
    {y : U64} (e : y.val = l[j].val ||| field x k 8 <<< s % U64.size) : num (l.set j y) = x % 2 ^ (k + 8) := by
  have b : ∀ i < 64, bit l[j].val i = if i < s then bit x (64 * j + i) else 0 := fun i hi => by
    rw [← getElem!_pos l j hj, num_word, bit_field, if_pos hi, h, bit_mod]; exact if_congr (by omega) rfl rfl
  have lt : l[j].val < 2 ^ s := lt_of_bit fun i c => by
    by_cases d : i < 64
    exacts [by rw [b i d, if_neg (by omega)], bit_word _ (by omega)]
  have : field x k 8 * 2 ^ s < 2 ^ 64 := (Nat.mul_lt_mul_of_pos_right (field_lt x k 8) (Nat.two_pow_pos s)).trans_le (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this), Nat.mul_comm, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt lt, Nat.add_comm] at e
  refine eq_of_bit fun i => ?_
  rw [bit_num_set l hj, e, bit_add lt, bit_field, h, bit_mod, bit_mod, b _ (Nat.mod_lt _ (by omega))]
  split_ifs <;> first | omega | rfl | (congr 1; omega)
@[step] theorem digest_spec (t) (d) (h : Says t M) : hash.Text.digest t d ⦃ r => Says r (M ++ decimal (dig d)) ⦄ := by
  unfold hash.Text.digest hash.Text.digest_loop
  refine spec_bind (each_loop _ (fun k (w : Array U64 4#usize) => num w.val = dig d % 2 ^ (8 * k)) _ _ _ (by simp)
    (by simpa [Nat.mod_one] using num_zeros 4) ?_ fun _ _ _ e => by simp [hash.Text.digest_loop.body, e]) fun w hw => ?_
  · intro i it it' w hi e h
    simp only [hash.Text.digest_loop.body, e, bind_tc_ok, lift]
    step as ⟨b, hb⟩; step as ⟨r, hr⟩; step as ⟨s, hs⟩; step as ⟨y, hy, _⟩; step as ⟨q, hq⟩; step as ⟨u, hu⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    refine or_step (s := s.val) h (by scalar_tac) (by omega) (by omega) ?_
    rw [UScalar.val_or, hu, hy, U8.cast_U64_val_eq, dig, ← number_byte, Rust.bytes_getD, hb]
  · simp only [lift, bind_tc_ok]
    refine spec_mono (decimal_spec _ _ h (short w)) fun r hr => ?_
    rwa [Rust.to_slice_val, hw, Nat.mod_eq_of_lt (by simpa [dig] using number_lt (bytes d.val))] at hr
theorem spread_digits (x : ℕ) : ∀ d ∈ Nat.digits 2 x, d < 2 ^ 8 := fun _ m => (Nat.digits_lt_base (by omega) m).trans (by omega)
theorem field_spread (x k : ℕ) : field (spread x) (8 * k) 8 = (bit x k).val := eq_of_bit fun i => by
  rw [bit_field, bit_val, ← Nat.getD_digits x k le_rfl]; split
  · refine (bit_ofDigits (w := 8) (by omega) _ (spread_digits x) _).trans ?_
    rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
  · rw [Nat.getD_digits x k le_rfl]; exact (bit_of_lt (k := 1) (Nat.mod_lt _ two_pos) (by omega)).symm
theorem spread_lt (x : U128) {n : ℕ} (h : n = 128) : spread x.val < 2 ^ (8 * n) := (ofDigits_lt (w := 8) _ (spread_digits x.val)).trans_le
  (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ ((Nat.digits_length_le_iff one_lt_two _).2 (h ▸ x.hBounds))))
@[step] theorem spread_spec (t) (l : Slice U128) (h : Says t M) :
    hash.Text.spread t l ⦃ r => Says r (M ++ (Py.lst (ints ((nats l.val).map spread))).repr) ⦄ := by
  unfold hash.Text.spread hash.Text.spread_loop0
  simp only [lift, bind_tc_ok]
  step as ⟨t1, h1⟩
  refine spec_bind (commas_loop _ l.val (fun x => .int (spread x.val)) _ (by simp) _ h1 ?_
    fun _ _ _ e => by simp [hash.Text.spread_loop0.body, e]) fun t2 h2 => ?_
  · intro i it it' t M hi e h
    simp only [hash.Text.spread_loop0.body, e, bind_tc_ok, lift, hash.Text.spread_loop0_loop0]
    step as ⟨t1, h1⟩
    refine spec_bind (each_loop _ (fun k (w : Array U64 16#usize) => num w.val = spread l.val[i.val].val % 2 ^ (8 * k)) _ _ _ (by simp)
      (by simpa [Nat.mod_one] using num_zeros 16) ?_ fun _ _ _ e => by simp [hash.Text.spread_loop0_loop0.body, e]) fun w hw => ?_
    · intro j it it' w hj e h
      simp only [hash.Text.spread_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨b, hb⟩; step as ⟨c, hc, _⟩; step as ⟨r, hr⟩; step as ⟨s, hs⟩; step as ⟨y, hy, _⟩; step as ⟨q, hq⟩; step as ⟨u, hu⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, ?_⟩
      rw [ha, Array.set_val_eq]
      refine or_step (s := s.val) h (by scalar_tac) (by omega) (by omega) ?_
      rw [UScalar.val_or, hu, hy, field_spread, ← hb, ← low_bit c (n := 64) hc (by omega), UScalar.val_and, cast64]; rfl
    · refine spec_bind (decimal_spec _ _ h1 (short w)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [Rust.to_slice_val, hw, Nat.mod_eq_of_lt (spread_lt _ (by simp))] at hr
  · step as ⟨t3, h3⟩
    convert h3 using 1
    simp [Py.repr, ints, nats, Function.comp_def, Fin.ext_iff]

/-! ## Lists of numbers -/
@[step] theorem strings_spec (t) (l : Slice (alloc.vec.Vec U64)) (h : Says t M) (hl : ∀ s ∈ l.val, Short s.val) :
    hash.Text.strings t l ⦃ r => Says r (M ++ [44, 32] ++ (Py.lst (ints (l.val.map (num ·.val)))).repr) ⦄ := by
  unfold hash.Text.strings hash.Text.strings_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t1, h1⟩
  refine spec_bind (commas_loop _ l.val (fun x => .int (num x.val)) _ (by simp) _ h1 ?_
    fun _ _ _ e => by simp [hash.Text.strings_loop.body, e]) fun t2 h2 => ?_
  · intro i it it' t M hi e h
    simp only [hash.Text.strings_loop.body, e, bind_tc_ok]
    step as ⟨t1, h1⟩
    step as ⟨v, hv⟩
    refine spec_bind (decimal_spec _ _ h1 (by rw [Rust.deref_val, hv]; exact hl _ (List.getElem_mem _))) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, by rwa [Rust.deref_val, hv] at hr⟩
  · step as ⟨t3, h3⟩
    convert h3 using 1
    simp [Py.repr, ints, Function.comp_def, Fin.ext_iff]
@[step] theorem small_numbers_spec (t) (l : Slice U32) (h : Says t M) :
    hash.Text.small_numbers t l ⦃ r => Says r (M ++ Py.commas (ints (nats l.val))) ⦄ := by
  unfold hash.Text.small_numbers hash.Text.small_numbers_loop
  rw [ints, nats, List.map_map]
  refine commas_loop _ l.val _ _ (by simp) _ h ?_ fun _ _ _ e => by simp [hash.Text.small_numbers_loop.body, e]
  intro i it it' t M hi e h
  simp only [hash.Text.small_numbers_loop.body, e, bind_tc_ok, lift]
  step as ⟨t1, h1⟩
  step as ⟨v, hv⟩
  refine spec_bind (decimal_spec _ _ h1 (short _)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
  simpa [num_cons, hv, Py.repr] using hr
/-- What follows the statement in a first hash. -/
def tail (f : rotatable_vrf.vole.proof.First) : List Py :=
  [.int f.salt.val, .lst ((f.layout.val.map fun x => (x.val[0]!.val, x.val[1]!.val)).map pair), .lst (ints (f.commitments.val.map dig)),
    .lst (ints (f.corrections.val.map (num ·.val))), .lst (ints (f.garbled.val.map (num ·.val)))]
@[step] theorem first_spec (t) (f) (h : Says t M) (hf : Fits f) :
    hash.Text.first t (here f) ⦃ r => Says r (M ++ [44, 32] ++ Py.commas (tail f)) ⦄ := by
  unfold hash.Text.first hash.Text.first_loop0 hash.Text.first_loop1 here
  simp only [lift, bind_tc_ok]
  step as ⟨t1, h1⟩; step as ⟨t2, h2⟩; step as ⟨t3, h3⟩
  refine spec_bind (commas_loop _ f.layout.val (fun x => pair (x.val[0]!.val, x.val[1]!.val)) _ (by simp) _ h3 ?_
    fun _ _ _ e => by simp [hash.Text.first_loop0.body, e]) fun t4 h4 => ?_
  · intro i it it' t M hi e h
    simp only [hash.Text.first_loop0.body, e, bind_tc_ok, lift]
    have hi' : i.val < 9 := by simpa using hi
    step*
    convert ‹Says _ _› using 1
    simp [pair, Py.repr, Py.commas, wide, *]; rfl
  step as ⟨t5, h5⟩
  refine spec_bind (commas_loop _ f.commitments.val (fun x => .int (dig x)) _ (by simp) _ h5 ?_
    fun _ _ _ e => by simp [hash.Text.first_loop1.body, e]) fun t6 h6 => ?_
  · intro i it it' t M hi e h
    simp only [hash.Text.first_loop1.body, e, bind_tc_ok]
    step as ⟨t1, h1⟩; step as ⟨v, hv⟩; step as ⟨t2, h2⟩
    exact ⟨_, rfl, hv ▸ h2⟩
  step as ⟨t7, h7⟩
  refine spec_bind (strings_spec _ _ h7 fun s m => hf s (List.mem_append_left _ (by simpa using m))) fun t8 h8 => ?_
  refine spec_mono (strings_spec _ _ h8 fun s m => hf s (List.mem_append_right _ (by simpa using m))) fun t9 h9 => ?_
  convert h9 using 1
  simp [tail, Py.repr, Py.commas, ints, Function.comp_def, Fin.ext_iff]

/-! ## Bytes -/
@[step] theorem hex_spec (d : U8) (h : d.val < 16) : hash.hex d ⦃ r => byte r = hex d.val ⦄ := by
  unfold hash.hex hex
  split <;> step* <;> refine Fin.ext ?_ <;> simp <;> split <;> scalar_tac
theorem byte_eq {a : U8} {b : U8} : a = b ↔ byte a = byte b := Rust.byte_injective.eq_iff.symm
@[step] theorem escape_spec (t) (b q : U8) (h : Says t M) :
    hash.Text.escape t b q ⦃ r => Says r (M ++ escape (byte q) (byte b)) ⦄ := by
  have lo : (b &&& 15#u8).val = b.val % 2 ^ 4 := Rust.Scalar.and_low (by simp)
  have hi : (byte b).val / 16 = b.val >>> 4 := by rw [Nat.shiftRight_eq_div_pow]; rfl
  have x : (do
      let i ← b >>> 4#i32
      let i1 ← hash.hex i
      let i3 ← hash.hex (b &&& 15#u8)
      hash.Text.put t (Array.make 4#usize [92#u8, 120#u8, i1, i3]).to_slice)
      ⦃ r => Says r (M ++ [92, 120, hex (byte b / 16), hex (byte b % 16)]) ⦄ := by
    step as ⟨i, hi', _⟩
    have : i.val < 16 := by rw [hi', Nat.shiftRight_eq_div_pow]; scalar_tac
    step as ⟨u, hu⟩
    refine spec_bind (hex_spec _ (by omega)) fun v hv => spec_mono (put_spec _ _ h) fun r hr => ?_
    rw [hi, ← hi', ← hu, show (byte b).val % 16 = _ from lo.symm, ← hv]
    exact hr
  unfold hash.Text.escape escape
  simp only [lift, bind_tc_ok, byte_eq, show b < 32#u8 ↔ byte b < 32 from UScalar.lt_equiv .., show b ≥ 127#u8 ↔ 127 ≤ byte b from
    UScalar.le_equiv .., show byte 92#u8 = 92 from rfl, show byte 9#u8 = 9 from rfl, show byte 10#u8 = 10 from rfl,
    show byte 13#u8 = 13 from rfl]
  split_ifs <;> first | exact put_spec _ _ h | exact x | tauto
@[step] theorem byte_string_spec (t) (x : Slice U8) (h : Says t M) :
    hash.Text.byte_string t x ⦃ r => Says r (M ++ (Py.bytes (bytes x.val)).repr) ⦄ := by
  unfold hash.Text.byte_string hash.Text.byte_string_loop0 hash.Text.byte_string_loop1
  refine spec_bind (each_loop _ (fun k (s : Bool × Bool) => (s.1 ↔ 39#u8 ∈ x.val.take k) ∧ (s.2 ↔ 34#u8 ∈ x.val.take k)) _ _ _ (by simp)
    (by simp) ?_ fun _ _ _ e => by simp [hash.Text.byte_string_loop0.body, e]) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    simp only [hash.Text.byte_string_loop0.body, e, bind_tc_ok]
    have hi : i.val < x.val.length := by simpa using hi
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_append, ← h1, ← h2, hu, hv]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_singleton, eq_comm (a := x.val[i.val]), and_self]
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  have m : ∀ c, byte c ∈ bytes x.val ↔ c ∈ x.val := fun c => List.mem_map_of_injective Rust.byte_injective
  simp only [Slice.len_val, Slice.length, List.take_length, ← m] at h1 h2
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (show _ ⦃ q => byte q = quote (bytes x.val) ⦄ by
    have : quote (bytes x.val) = if a ∧ ¬ b then 34 else 39 := if_congr (and_congr h1.symm h2.not.symm) rfl rfl
    rw [this]; cases a <;> cases b <;> exact (spec_ok _).2 rfl) fun q hq => ?_
  step as ⟨t1, h1⟩
  refine spec_bind (each_loop _ (fun k t => Says t (M ++ [98, byte q] ++ (bytes (x.val.take k)).flatMap (escape (byte q)))) _ _ _
    (by simp) (by simp; exact h1) ?_ fun _ _ _ e => by simp [hash.Text.byte_string_loop1.body, e]) fun t2 h2 => ?_
  · intro i it it' t hi e h
    simp only [hash.Text.byte_string_loop1.body, e, bind_tc_ok]
    have hi : i.val < x.val.length := by simpa using hi
    step as ⟨u, hu⟩; step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, Rust.bytes_append, List.flatMap_append, ← hu, ← List.append_assoc]
    simpa using hr
  · step as ⟨t3, h3⟩
    simpa [Py.repr, hq] using h3
end VrfRefine.RotatableHash
