import VrfRefine.RotatableHash.Statement
import VrfRefine.Rotatable.Proof.Bits
/-! # Numbers in decimal -/
namespace VrfRefine.RotatableHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow rotatable_hash Vrf.Transparency.Bytes Vrf.Math
open Rust (bytes nats byte nextOf Span index_loop)
open Common (Bytes)
open Rotatable

/-! ## Limbs of nine digits -/
def limbs (l : List U64) : ℕ := Nat.ofDigits (10 ^ 9) (nats l)
def Small (l : List U64) : Prop := ∀ x ∈ l, x.val < 10 ^ 9
theorem limbs_cons (a : U64) (l : List U64) : limbs (a :: l) = a.val + 10 ^ 9 * limbs l := Nat.ofDigits_cons
theorem limbs_concat (l : List U64) (a : U64) : limbs (l ++ [a]) = limbs l + (10 ^ 9) ^ l.length * a.val := by
  simp only [limbs, Rust.nats_append, Nat.ofDigits_append, Rust.nats_length]; simp [nats]
theorem limbs_lt {l : List U64} (h : Small l) : limbs l < (10 ^ 9) ^ l.length := by
  rw [← Rust.nats_length]
  exact Nat.ofDigits_lt_base_pow_length (by omega) fun d m => by obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; exact h x m'
theorem base_val : hash.BASE.val = 10 ^ 9 := by simp [hash.BASE]
theorem digits_val : hash.DIGITS.val = 9 := by simp [hash.DIGITS]
@[step] theorem shift_in_spec (l : alloc.vec.Vec U64) (c : U64) (hl : Small l.val) (hc : c.val < 2 ^ 32) (hn : l.val.length ≤ 2 ^ 23) :
    hash.shift_in l c ⦃ r => Small r.val ∧ r.val.length ≤ l.val.length + 2 ∧ limbs r.val = 2 ^ 32 * limbs l.val + c.val ⦄ := by
  unfold hash.shift_in hash.shift_in_loop0 hash.shift_in_loop1
  have B := base_val
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U64 × U64) => s.1.val.length = l.val.length ∧ Small s.1.val ∧
    s.2.val < 2 ^ 32 ∧ limbs (s.1.val.take k) + (10 ^ 9) ^ k * (s.2.val + 2 ^ 32 * limbs (s.1.val.drop k)) =
      2 ^ 32 * limbs l.val + c.val) (fun s => s.1.val.length = l.val.length ∧ Small s.1.val ∧ s.2.val < 2 ^ 32 ∧
      limbs s.1.val + (10 ^ 9) ^ s.1.val.length * s.2.val = 2 ^ 32 * limbs l.val + c.val) _ _ _ (by simp)
      ⟨rfl, hl, hc, by simp [limbs, nats, Nat.add_comm]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, d⟩ hi e ⟨h1, h2, h3, h4⟩
    simp only [hash.shift_in_loop0.body, e, bind_tc_ok] at *
    have hi : i.val < v.val.length := by simpa [h1] using hi
    step as ⟨x, hx⟩
    have := h2 x (hx ▸ List.getElem_mem _)
    step as ⟨y, hy, _⟩
    have hy : y.val = 2 ^ 32 * x.val := by
      rw [hy, Nat.shiftLeft_eq, Nat.mul_comm]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨q, hq⟩
    rw [B] at hr hq
    refine ⟨_, rfl, by simp [hb, h1], fun z m => ?_, by dsimp only; omega, ?_⟩
    · rcases List.mem_or_eq_of_mem_set (by simpa [hb] using m) with m | rfl
      exacts [h2 z m, by omega]
    · have e1 : (v.val.set i.val r).take (i.val + 1) = v.val.take i.val ++ [r] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi), List.take_set_of_le le_rfl, List.getElem_set_self]
      rw [← h4, List.drop_eq_getElem_cons hi, limbs_cons, ← hx]
      simp only [hb, alloc.vec.Vec.set_val_eq, e1, limbs_concat, List.drop_set_of_lt (Nat.lt_succ_self _),
        List.length_take_of_le hi.le]
      rw [pow_succ (10 ^ 9), Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
      congr 2; simp only [Nat.succ_eq_add_one]; omega
  · rintro it it' ⟨v, d⟩ e ⟨h1, h2, h3, h4⟩
    simp only [hash.shift_in_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, ?_⟩
    simpa [← show v.val.length = _ from h1, limbs, nats] using h4
  · rintro ⟨v, d⟩ ⟨h1, h2, h3, h4⟩
    refine loop.spec_decr_nat (fun s => s.2.val) (fun (s : alloc.vec.Vec U64 × U64) => Small s.1.val ∧
      (s.1.val.length ≤ l.val.length ∧ s.2.val < 2 ^ 32 ∨ s.1.val.length ≤ l.val.length + 1 ∧ s.2.val < 10 ^ 9 ∨
        s.1.val.length ≤ l.val.length + 2 ∧ s.2.val = 0) ∧
      limbs s.1.val + (10 ^ 9) ^ s.1.val.length * s.2.val = 2 ^ 32 * limbs l.val + c.val) _ _ _ ?_ ⟨h2, .inl ⟨h1.le, h3⟩, h4⟩
    rintro ⟨v, d⟩ ⟨h1, h2, h3⟩
    simp only [hash.shift_in_loop1.body] at *
    split
    · have : 0 < d.val := by scalar_tac
      step as ⟨r, hr⟩
      step as ⟨w, hw⟩
      step as ⟨q, hq⟩
      rw [B] at hr hq
      refine ⟨fun z m => ?_, by simp [hw]; omega, ?_, by omega⟩
      · rcases List.mem_append.1 (hw ▸ m) with m | m
        exacts [h1 z m, by rw [List.mem_singleton.1 m]; omega]
      · rw [← h3, hw, limbs_concat, List.length_append, List.length_singleton, pow_succ (10 ^ 9), Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
        congr 2; omega
    · have : d.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨h1, by omega, by simpa [this] using h3⟩
@[step] theorem to_limbs_spec (w : Slice U64) (h : Short w.val) :
    hash.to_limbs w ⦃ r => Small r.val ∧ r.val.length ≤ 2 ^ 22 ∧ limbs r.val = num w.val ⦄ := by
  unfold hash.to_limbs hash.to_limbs_loop
  have h : w.val.length ≤ 2 ^ 20 := h
  dsimp only
  step as ⟨_, _⟩
  refine spec_mono (each_loop _ (fun k (r : alloc.vec.Vec U64) => Small r.val ∧ r.val.length ≤ 4 * k ∧
    limbs r.val = num (w.val.drop (w.val.length - k))) _ _ _ (by simp) ⟨nofun, by simp, by simp; rfl⟩ ?_
    fun _ _ _ e => by simp [hash.to_limbs_loop.body, e]) fun r ⟨h1, h2, h3⟩ => ⟨h1, by simp at h2; omega, by simpa using h3⟩
  rintro i it it' v hi e ⟨h1, h2, h3⟩
  simp only [hash.to_limbs_loop.body, e, bind_tc_ok, lift]
  have hi : i.val < w.val.length := by simpa using hi
  step as ⟨a, ha⟩
  step as ⟨j, hj⟩
  have hj : j.val + 1 = w.val.length - i.val := by scalar_tac
  step as ⟨x, hx⟩
  step as ⟨y, hy, _⟩
  have : x.val < 2 ^ 64 := x.hBounds
  rw [Nat.shiftRight_eq_div_pow] at hy
  step as ⟨v1, a1, a2, a3⟩
  have lo : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := Rust.Scalar.and_low (by simp)
  refine spec_bind (shift_in_spec _ _ a1 (by omega) (by omega)) fun v2 ⟨b1, b2, b3⟩ => (spec_ok _).2 ⟨_, rfl, b1, by omega, ?_⟩
  rw [show w.val.length - (i.val + 1) = j.val by omega, List.drop_eq_getElem_cons (by omega), num_cons, ← hx, hj, ← h3]
  omega

/-! ## Digits -/
def dg (x e : ℕ) : ℕ := x / 10 ^ e % 10
theorem dg_lt (x e : ℕ) : dg x e < 10 := Nat.mod_lt _ (by omega)
theorem dg_of_lt {x k e : ℕ} (h : x < 10 ^ k) (l : k ≤ e) : dg x e = 0 := by
  rw [dg, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) l))]
theorem dg_add {a k : ℕ} (h : a < 10 ^ k) (b e : ℕ) : dg (a + 10 ^ k * b) e = if e < k then dg a e else dg b (e - k) := by
  unfold dg; split
  · obtain ⟨d, rfl⟩ : ∃ d, k = e + (d + 1) := ⟨k - e - 1, by omega⟩
    rw [pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · obtain ⟨d, rfl⟩ : ∃ d, e = k + d := ⟨e - k, by omega⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add,
      Nat.add_sub_cancel_left]
/-- The digits of x, without the leading zeros. -/
theorem drop_eq_decimal {d : List U8} {x s : ℕ} (hx : x < 10 ^ d.length) (hd : ∀ j < d.length, d[j]!.val = 48 + dg x (d.length - 1 - j))
    (hs : s < d.length) (zeros : ∀ j < s, d[j]!.val = 48) (stop : s + 1 = d.length ∨ d[s]!.val ≠ 48) :
    bytes (d.drop s) = decimal x := by
  have g : ∀ e, (Nat.digits 10 x).getD e 0 = dg x e := fun e => Nat.getD_digits x e (by omega)
  have get : ∀ j (h : j < (bytes (d.drop s)).length), ((bytes (d.drop s))[j]).val = 48 + dg x (d.length - s - 1 - j) := fun j h => by
    have h' : s + j < d.length := by simp at h; omega
    have := hd _ h'
    rw [getElem!_pos d _ h', show d.length - 1 - (s + j) = d.length - s - 1 - j by omega] at this
    simpa [bytes] using this
  unfold decimal; split
  · next z =>
    have := hd s hs
    simp only [z, dg, Nat.zero_div] at get this
    refine List.ext_getElem (by simp; omega) fun j h h' => Fin.ext ?_
    rw [get]; simp
  · next z =>
    have l : (Nat.digits 10 x).length = d.length - s := by
      have n := Nat.digits_ne_nil_iff_ne_zero (b := 10).2 z
      have p := List.length_pos_iff.2 n
      have top : dg x ((Nat.digits 10 x).length - 1) ≠ 0 := by
        rw [← g, List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem n]; exact Nat.getLast_digit_ne_zero 10 z
      have le := (Nat.digits_length_le_iff (by omega) x).2 hx
      refine le_antisymm (by_contra fun c => top ?_) (by_contra fun c => ?_)
      · have := hd (d.length - (Nat.digits 10 x).length) (by omega)
        rw [zeros _ (by omega), show d.length - 1 - (d.length - (Nat.digits 10 x).length) = (Nat.digits 10 x).length - 1 by omega]
          at this
        omega
      · have := hd s hs
        rw [← g, List.getD_eq_default _ _ (by omega)] at this
        omega
    refine List.ext_getElem (by simp [l]) fun j h h' => Fin.ext ?_
    have := dg_lt x (d.length - s - 1 - j)
    rw [get, List.getElem_map, List.getElem_reverse, List.getElem_eq_getD 0, g, l, Fin.val_ofNat]
    omega
theorem get_set' {T : Type} [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) (y : T) (j : ℕ) :
    (l.set i y)[j]! = if j = i then y else l[j]! := by
  split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem write_limb_spec (d : Slice U8) (a : Usize) (x : U64) (h : a.val + 9 ≤ d.val.length) : hash.write_limb d a x ⦃ r =>
    r.val.length = d.val.length ∧ ∀ j, r.val[j]!.val = if a.val ≤ j ∧ j < a.val + 9 then 48 + dg x.val (a.val + 8 - j) else d.val[j]!.val ⦄ := by
  have D := digits_val
  refine index_loop _ (fun k (s : Slice U8 × U64) => s.2.val = x.val / 10 ^ k ∧ s.1.val.length = d.val.length ∧ ∀ j, s.1.val[j]!.val =
    if a.val + 9 - k ≤ j ∧ j < a.val + 9 then 48 + dg x.val (a.val + 8 - j) else d.val[j]!.val) _ _ _ _ (by simp)
    ⟨by simp, rfl, fun j => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' ⟨s, y⟩ hi e ⟨h1, h2, h3⟩
    simp only [hash.write_limb_loop.body, e, bind_tc_ok, lift] at *
    step as ⟨r, hr⟩
    have c : (UScalar.cast .U8 r).val = r.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    step as ⟨p1, hp1⟩
    step as ⟨p2, hp2⟩
    step as ⟨t, ht⟩
    step as ⟨q, hq⟩
    refine ⟨_, rfl, by rw [hq, h1, pow_succ, Nat.div_div_eq_div_mul], by simp [ht, h2], fun j => ?_⟩
    rw [ht, Slice.set_val_eq, get_set' _ (by omega)]; split
    · rw [if_pos (by omega), hb, c, hr, h1, show a.val + 8 - j = i.val by omega]; rfl
    · rw [h3]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, y⟩ e ⟨h1, h2, h3⟩
    simp only [hash.write_limb_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, fun j => (h3 j).trans (if_congr (by omega) rfl rfl)⟩
/-- t has taken the text M. -/
def Says (t : hash.Text) (M : Bytes) : Prop := Primitives.Took t.xof 136 M
@[step] theorem put_spec {M} (t s) (h : Says t M) : hash.Text.put t s ⦃ r => Says r (M ++ bytes s.val) ⦄ :=
  spec_bind (Primitives.absorb_spec _ s h) fun _ h => (spec_ok _).2 h
@[step] theorem decimal_spec {M} (t) (w : Slice U64) (h : Says t M) (hw : Short w.val) :
    hash.Text.decimal t w ⦃ r => Says r (M ++ decimal (num w.val)) ⦄ := by
  unfold hash.Text.decimal hash.Text.decimal_loop0 hash.Text.decimal_loop1
  have D := digits_val
  step as ⟨l, l1, l2, l3⟩
  step as ⟨m, hm⟩
  have hm : m.val = l.val.length + 1 := by simpa using hm
  step as ⟨n, hn⟩
  rw [D] at hn
  step as ⟨z, hz, _⟩
  refine spec_bind (each_loop _ (fun k (d : alloc.vec.Vec U8) => d.val.length = n.val ∧
    ∀ j < n.val, d.val[j]!.val = 48 + dg (limbs (l.val.take k)) (n.val - 1 - j)) _ _ _ (by simp)
    ⟨by simp [hz], fun j hj => by simp [hz, hj, limbs, nats, dg]⟩ ?_ fun _ _ _ e => by simp [hash.Text.decimal_loop0.body, e])
    fun d ⟨d1, d2⟩ => ?_
  · rintro i it it' d hi e ⟨h1, h2⟩
    simp only [hash.Text.decimal_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have hi : i.val < l.val.length := by simpa using hi
    step as ⟨a, ha⟩
    have ha : a.val + i.val = l.val.length := by scalar_tac
    step as ⟨b, hb⟩
    rw [D] at hb
    step as ⟨x, hx⟩
    refine spec_bind (write_limb_spec _ _ _ (show _ ≤ d.val.length by omega)) fun r ⟨r1, r2⟩ =>
      (spec_ok _).2 ⟨_, rfl, r1.trans h1, fun j hj => (r2 j).trans ?_⟩
    have lt := limbs_lt (l := l.val.take i.val) fun x m => l1 x (List.mem_of_mem_take m)
    rw [List.length_take_of_le hi.le, ← pow_mul] at lt
    rw [List.take_succ_eq_append_getElem hi, limbs_concat, List.length_take_of_le hi.le, ← pow_mul, dg_add lt, ← hx]
    split
    · rw [if_neg (by omega)]; congr 2; omega
    · refine (h2 j hj).trans ?_
      split
      · rfl
      · rw [dg_of_lt lt (by omega), dg_of_lt (l1 x (hx ▸ List.getElem_mem _)) (by omega)]
  refine spec_bind (loop.spec_decr_nat (fun s : Usize => n.val - s.val) (fun s => s.val < n.val ∧ ∀ j < s.val, d.val[j]!.val = 48)
    (fun s => (s.val < n.val ∧ ∀ j < s.val, d.val[j]!.val = 48) ∧ (s.val + 1 = n.val ∨ d.val[s.val]!.val ≠ 48)) _ _ ?_
    ⟨by simp; omega, by simp⟩) fun s ⟨⟨s1, s2⟩, s3⟩ => ?_
  · rintro s ⟨s1, s2⟩
    simp only [hash.Text.decimal_loop1.body]
    step as ⟨u, hu⟩
    split
    · step as ⟨x, hx⟩
      rw [← getElem!_pos] at hx
      split
      · step as ⟨u', hu'⟩
        refine ⟨by scalar_tac, fun j hj => ?_, by omega⟩
        by_cases c : j = s.val
        · rw [c, ← hx]; scalar_tac
        · exact s2 j (by omega)
      · exact (spec_ok _).2 ⟨s1, s2, .inr (by rw [← hx]; scalar_tac)⟩
    · exact (spec_ok _).2 ⟨s1, s2, .inl (by scalar_tac)⟩
  · step as ⟨p, hp, _⟩
    step as ⟨r, hr⟩
    rw [← d1] at d2 s1 s3
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length, l3] at d2
    rwa [hp, drop_eq_decimal (l3 ▸ (limbs_lt l1).trans_le ?_) d2 s1 s2 s3] at hr
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
end VrfRefine.RotatableHash
