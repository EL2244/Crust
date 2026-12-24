import VrfRefine.Rotatable.Proof.Field
import Vrf.Transparency.Proof.BytesField
/-! # The labels' field -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Finset
set_option exponentiation.threshold 400

/-- The first n words as a polynomial, in the field. -/
def wide (n : ℕ) (l : List U64) : F320 :=
  ∑ i ∈ range n, AdjoinRoot.mk f320 (poly l[i]!.val) * AdjoinRoot.root f320 ^ (64 * i)
theorem e320_eq (a : Array U64 5#usize) : e320 a = wide 5 a.val :=
  el_words _ (fun i => a.val[i]!.val) (fun i => a.val[i]!.bv.isLt) fun i _ j _ => by
    rw [bit_num, show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega]
theorem num320_lt' (a : Array U64 5#usize) : num a.val < 2 ^ 320 := by simpa using num_lt a.val
theorem num320_e320 (a : Array U64 5#usize) : num320 (e320 a) = num a.val := by
  rw [e320, num320_el, Nat.mod_eq_of_lt (num320_lt' a)]
theorem lanes_e320 (a : Array U64 5#usize) : F320.lanes (e320 a) = Primitives.lanes Primitives.bitsOf a := by
  ext i j
  have := j.val_lt
  rw [lanes_el, bit_num, show (64 * i + j.val) / 64 = i by omega, show (64 * i + j.val) % 64 = j.val by omega,
    getElem!_pos a.val i.val (by simp)]
  rfl
theorem poly_halves (p : ℕ) : poly p = poly (p % 2 ^ 64) + poly (p >>> 64) * Polynomial.X ^ 64 := by
  rw [← poly_shiftLeft, ← poly_xor]
  congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < 64
  · simp [h, h.not_ge]
  · simp [h, Nat.le_of_not_gt h]
theorem wide_set (n : ℕ) (l : List U64) (i : ℕ) (x y : U64) (hi : i < l.length) (hn : i < n) (e : y.val = l[i].val ^^^ x.val) :
    wide n (l.set i y) = wide n l + AdjoinRoot.mk f320 (poly x.val) * AdjoinRoot.root f320 ^ (64 * i) := by
  rw [wide, wide, ← add_sum_erase _ _ (mem_range.2 hn), ← add_sum_erase _ _ (mem_range.2 hn), add_right_comm, ← add_mul, ← map_add,
    ← poly_xor, getElem!_pos l i hi, ← e, getElem!_pos _ i (by simpa), List.getElem_set_self]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (mem_erase.1 hk).1.symm]
@[step] theorem add_product320_spec (w : Array U64 10#usize) (i : Usize) (a b : U64) (h : i.val < 9) :
    field.gf320.add_product w i a b ⦃ r => ∀ n, i.val + 1 < n → wide n r.val = wide n w.val +
      AdjoinRoot.mk f320 (poly a.val) * AdjoinRoot.mk f320 (poly b.val) * AdjoinRoot.root f320 ^ (64 * i.val) ⦄ := by
  unfold field.gf320.add_product
  step as ⟨p, hp⟩
  step as ⟨lo, hlo⟩
  step as ⟨x, hx⟩
  step as ⟨x', hx'⟩
  step as ⟨w1, hw1⟩
  step as ⟨q, hq⟩
  step as ⟨hi, hhi⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  step as ⟨y', hy'⟩
  step as ⟨w2, hw2⟩
  rename_i n hn
  have e1 : lo.val = p.val % 2 ^ 64 := by rw [hlo]; simp
  have e2 : hi.val = p.val >>> 64 := by
    have := p.bv.isLt
    rw [hhi]; simp [hq, Nat.shiftRight_eq_div_pow]; scalar_tac
  rw [hw2, Array.set_val_eq, wide_set n _ _ hi _ (by simp; omega) (by omega) (by rw [hy', hy]; simp), hw1, Array.set_val_eq,
    wide_set n _ _ lo _ (by simp; omega) (by omega) (by rw [hx', hx]; simp), ← map_mul, ← poly_clmul, ← hp, poly_halves p.val,
    e1, e2, hj]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X]; ring
theorem mul_inner (a b : Array U64 5#usize) (w) (i : Usize) (h : i.val < 5) :
    field.gf320.Gf320.mul_loop0_loop0 ⟨0#usize, 5#usize⟩ a b w i ⦃ r => r.1 = a ∧ r.2.1 = b ∧ wide 10 r.2.2.val = wide 10 w.val +
      AdjoinRoot.mk f320 (poly a.val[i.val]!.val) * AdjoinRoot.root f320 ^ (64 * i.val) * wide 5 b.val ⦄ := by
  unfold field.gf320.Gf320.mul_loop0_loop0
  refine index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ wide 10 s.2.2.val = wide 10 w.val +
    AdjoinRoot.mk f320 (poly a.val[i.val]!.val) * AdjoinRoot.root f320 ^ (64 * i.val) * wide k b.val) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp [wide]⟩ ?_ ?_
  · rintro j it it' ⟨_, _, t⟩ hj e ⟨rfl, rfl, ht⟩
    have hj : j.val < 5 := by simpa using hj
    simp only [field.gf320.Gf320.mul_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    dsimp only at ht ⊢
    rw [hu 10 (by omega), ht, wide, wide, wide, sum_range_succ _ j.val, hk, hx, hy, getElem!_pos _ i.val (by simpa),
      getElem!_pos _ j.val (by simpa)]
    ring
  · rintro it it' ⟨_, _, t⟩ e h
    simp only [field.gf320.Gf320.mul_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem mul320_spec (a b) : field.gf320.Gf320.mul a b ⦃ r => e320 r = e320 a * e320 b ⦄ := by
  unfold field.gf320.Gf320.mul
  have h0 : field.gf320.Gf320.mul_loop0 ⟨0#usize, 5#usize⟩ a b (Array.repeat 10#usize 0#u64)
      ⦃ r => wide 10 r.val = wide 5 a.val * wide 5 b.val ⦄ := by
    unfold field.gf320.Gf320.mul_loop0
    refine index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ wide 10 s.2.2.val = wide k a.val * wide 5 b.val) _ _ _ _ (by simp)
      ⟨rfl, rfl, by simp [wide, sum_range_succ]⟩ ?_ ?_
    · rintro j it it' ⟨_, _, t⟩ hj e ⟨rfl, rfl, ht⟩
      simp only [field.gf320.Gf320.mul_loop0.body, e, bind_tc_ok]
      step with mul_inner as ⟨x, y, u, hx, hy, hu⟩
      refine ⟨_, rfl, hx, hy, ?_⟩
      dsimp only at ht ⊢
      rw [hu, ht, ← add_mul]; congr 1; exact (sum_range_succ ..).symm
    · rintro it it' ⟨_, _, t⟩ e h
      simp only [field.gf320.Gf320.mul_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.2.2⟩
  have h1 (w) : field.gf320.Gf320.mul_loop1 ⟨0#usize, 5#usize⟩ w ⦃ r => wide 5 r.val = wide 10 w.val ⦄ := by
    unfold field.gf320.Gf320.mul_loop1
    refine index_loop _ (fun k s => wide (10 - k) s.val = wide 10 w.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' t hj e ht
      have hj : j.val < 5 := by simpa using hj
      simp only [field.gf320.Gf320.mul_loop1.body, e, bind_tc_ok]
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      step as ⟨m, hm⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_⟩
      rw [hu _ (by omega), ← ht, show 10 - j.val = k.val + 1 by omega, show 10 - (j.val + 1) = k.val by omega, wide, wide,
        sum_range_succ, getElem!_pos _ k.val (by simp; omega), ← hx, show 64 * k.val = 320 + 64 * m.val by omega, pow_add,
        root_320, mul_assoc]
    · rintro it it' t e h
      simp only [field.gf320.Gf320.mul_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with h0 as ⟨w, hw⟩
  step with h1 as ⟨u, hu⟩
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  step as ⟨x4, e4⟩
  rw [e320_eq, e320_eq, e320_eq, ← hw, ← hu]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [getElem!_pos u.val i (by simp; omega)]
  interval_cases i <;> simp [*]
@[step] theorem add320_spec (a b) : field.gf320.Gf320.add a b ⦃ r => e320 r = e320 a + e320 b ⦄ := by
  unfold field.gf320.Gf320.add field.gf320.Gf320.add_loop
  refine index_loop _ (fun k s => s.2 = b ∧ wide 5 s.1.val = wide 5 a.val + wide k b.val) _ _ _ _ (by simp)
    ⟨rfl, by simp [wide]⟩ ?_ ?_
  · rintro j it it' ⟨t, _⟩ hj e ⟨rfl, ht⟩
    have hj : j.val < 5 := by simpa using hj
    simp only [field.gf320.Gf320.add_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only at ht ⊢
    rw [hu, Array.set_val_eq, wide_set _ _ _ x _ (by simpa) hj (by rw [hz, hy]; simp), ht, add_assoc, hx,
      ← getElem!_pos _ j.val (by simpa)]
    congr 1; exact (sum_range_succ ..).symm
  · rintro it it' ⟨t, _⟩ e h
    simp only [field.gf320.Gf320.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [e320_eq] using h.2⟩
theorem e320_one : e320 (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]) = 1 := by
  simp [e320_eq, wide, sum_range_succ]
theorem e320_two : e320 (Array.make 5#usize [2#u64, 0#u64, 0#u64, 0#u64, 0#u64]) = AdjoinRoot.root f320 := by
  simp [e320_eq, wide, sum_range_succ, poly_two]
@[step] theorem invert320_spec (a) : field.gf320.Gf320.invert a ⦃ r => e320 r = (e320 a)⁻¹ ⦄ := by
  unfold field.gf320.Gf320.invert field.gf320.Gf320.invert_loop field.gf320.Gf320.BITS
  refine index_loop _ (fun k s => 1 ≤ k ∧ e320 s.1 = e320 a ^ 2 ^ (k - 1) ∧ e320 s.2 = e320 a ^ (2 ^ k - 2)) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp [e320_one]⟩ ?_ ?_
  · rintro j it it' ⟨t, u⟩ hj e ⟨h1, ht, hu⟩
    simp only [field.gf320.Gf320.invert_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
    rw [hk] at ht hu ⊢
    dsimp only at ht hu
    have : e320 x = e320 a ^ 2 ^ (k + 1) := by rw [hx, ht, ← pow_add, pow_succ, Nat.add_sub_cancel, mul_two]
    refine ⟨_, rfl, by omega, this, ?_⟩
    have := Nat.one_le_two_pow (n := k)
    rw [hy, hu, ‹e320 x = _›, ← pow_add]; congr 1; simp only [pow_succ]; omega
  · rintro it it' ⟨t, u⟩ e h
    simp only [field.gf320.Gf320.invert_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2.2.trans (inv_eq_pow _)⟩
open Classical in
@[step] theorem is_zero320_spec (a) : field.gf320.Gf320.is_zero a ⦃ r => r = decide (e320 a = 0) ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := Primitives.five a
  simp only [field.gf320.Gf320.is_zero, Primitives.idx, bind_tc_ok, lift, spec_ok, decide_eq_decide]
  rw [← F320.lanes.map_eq_zero_iff, lanes_e320,
    show (0 : Vrf.Ascon.State F2) = Primitives.lanes Primitives.bitsOf (Array.make 5#usize [0#u64, 0#u64, 0#u64, 0#u64, 0#u64]) by
      ext i j; fin_cases i <;> simp [Primitives.lanes, Primitives.bitsOf, Vrf.Ascon.lane]]
  constructor
  · intro h
    have : a.bv ||| b.bv ||| c.bv ||| d.bv ||| e.bv = 0#64 := congrArg UScalar.bv h
    simp only [BitVec.or_eq_zero_iff] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    rw [Rust.Scalar.ueq (y := 0#u64) h1, Rust.Scalar.ueq (y := 0#u64) h2, Rust.Scalar.ueq (y := 0#u64) h3,
      Rust.Scalar.ueq (y := 0#u64) h4, Rust.Scalar.ueq (y := 0#u64) h5]
  · intro h
    have : [a, b, c, d, e] = [0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := congrArg (·.val) (Primitives.lanes_inj h)
    simp only [List.cons.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := this
    rfl
@[step] theorem bit320_spec (a) (i : Usize) (h : i.val < 320) :
    field.gf320.Gf320.bit a i ⦃ b => IsBit b (bit (num a.val) i.val) ⦄ := by
  unfold field.gf320.Gf320.bit
  step as ⟨s, hs⟩
  step as ⟨b, hb⟩
  simpa [hs] using hb
@[step] theorem from_bytes320_spec (b) : field.gf320.Gf320.from_bytes b ⦃ r => num r.val = number (bytes b.val) ⦄ := by
  unfold field.gf320.Gf320.from_bytes field.gf320.Gf320.from_bytes_loop
  have := Rust.fill_loop (fun x => field.gf320.Gf320.from_bytes_loop.body b x.1 x.2)
    (fun i x => x.val = field (number (bytes b.val)) (64 * i) 64) 0#usize 5#usize (Array.repeat 5#usize 0#u64) (by simp) (by simp)
    (fun i it it' x _ hi e _ _ => by
      have hi : i.val < 5 := by simpa using hi
      simp only [field.gf320.Gf320.from_bytes_loop.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      step as ⟨u, hu⟩
      exact ⟨y, by rw [hy, hs, hk, ← mul_assoc, Rust.to_slice_val, show 8 * 8 = 64 from rfl], by rw [hu]⟩)
    (fun it it' x e => by simp only [field.gf320.Gf320.from_bytes_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl)
  step with this as ⟨r, h, _⟩
  refine eq_of_bit fun i => ?_
  by_cases c : i < 320
  · rw [bit_num, h _ (Nat.zero_le _) (show i / 64 < 5 by omega), bit_field, if_pos (by omega)]; congr 1; omega
  · rw [bit_of_lt (num320_lt' r) (by omega), bit_of_lt (number_lt _) (by simp; omega)]
@[step] theorem to_bytes320_spec (a) : field.gf320.Gf320.to_bytes a ⦃ r => bytes r.val = le 40 (num a.val) ⦄ := by
  unfold field.gf320.Gf320.to_bytes field.gf320.Gf320.to_bytes_loop field.gf320.Gf320.BYTES
  refine index_loop _ (fun k s => s.1 = a ∧ ∀ j < k, s.2.val[j]!.val = num a.val / 256 ^ j % 256) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨_, t⟩ hj e ⟨rfl, ht⟩
    have hj : j.val < 40 := by simpa using hj
    simp only [field.gf320.Gf320.to_bytes_loop.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    step as ⟨x, hx⟩
    step as ⟨m, hm⟩
    step as ⟨n, hn⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    by_cases c : k = j.val
    · subst c
      have e1 : z.val = y.val % 2 ^ 8 := by rw [hz]; simp
      rw [hu, Array.set_val_eq, getElem!_pos _ _ (by simpa), List.getElem_set_self, e1, hy, hx]
      refine eq_of_bit fun i => ?_
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
      refine (bit_mod ..).trans (Eq.trans ?_ (bit_field _ (8 * j.val) 8 i).symm)
      split
      · rw [bit_num, show (8 * j.val + i) / 64 = q.val by omega, show (8 * j.val + i) % 64 = n.val + i by omega,
          getElem!_pos _ _ (by simp; omega), bit, bit, Nat.testBit_shiftRight]
      · rfl
    · rw [hu, ← ht k (by omega)]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' ⟨_, t⟩ e h
    simp only [field.gf320.Gf320.to_bytes_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [le]) fun i h1 h2 => Fin.ext ?_⟩
    have h3 : i < 40 := by simpa [le] using h2
    have := h.2 i h3
    rw [getElem!_pos _ _ (by simpa)] at this
    simpa [bytes, le] using this
end VrfRefine.Rotatable
