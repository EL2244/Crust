import VrfRefine.Primitives.Statement
import VrfRefine.Primitives.Proof.Comb
import Rust.Std.Spec
/-! # Carry-less products and the field -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives Polynomial Vrf.Math

theorem val_bit {ty} (x : UScalar ty) (p : ℕ) : x.val.testBit p = x.bv.getLsbD p := rfl
theorem comb_bits : ∀ k < 5, ∀ p < 128, (U128.bv field.COMB <<< k).getLsbD p = decide (p % 5 = k) := by
  unfold field.COMB; decide +kernel
theorem comb_bits64 : ∀ k < 5, ∀ p < 64, (U64.bv (UScalar.cast .U64 field.COMB) <<< k).getLsbD p = decide (p % 5 = k) := by
  unfold field.COMB; decide +kernel
/-- y holds the bits of x at the places k modulo 5. -/
def Teeth (x : U64) (k : ℕ) (y : U128) : Prop := ∀ s, y.val.testBit s = (x.val.testBit s && decide (s % 5 = k))
theorem high_bit {ty} (x : UScalar ty) {s : ℕ} (h : ty.numBits ≤ s) : x.val.testBit s = false := BitVec.getLsbD_of_ge _ _ h
theorem Teeth.comb {x k y} (h : Teeth x k y) : Comb y.val k := fun s e => by
  rw [h] at e
  by_cases c : s < 64
  · simp_all
  · simp [high_bit x (s := s) (by simpa using c)] at e
theorem Teeth.lt {x k y} (h : Teeth x k y) : y.val < 2 ^ 64 :=
  Nat.lt_pow_two_of_testBit _ fun s hs => by rw [h, high_bit x (s := s) hs]; rfl
theorem teeth_run (x : U64) (k : U32) (hk : k.val < 5) : field.teeth x k ⦃ y => Teeth x k.val y ⦄ := by
  unfold field.teeth
  step as ⟨a, ha⟩
  step as ⟨b, _, hb⟩
  step as ⟨c, _, hc⟩
  intro s
  have e : U64.bv c = U64.bv x &&& U64.bv (UScalar.cast .U64 field.COMB) <<< k.val := by rw [← ha, ← hb]; exact hc
  rw [show (UScalar.cast .U128 c).val = c.val by simp, show c.val.testBit s = (U64.bv c).getLsbD s from rfl, e,
    BitVec.getLsbD_and]
  by_cases h : s < 64
  · rw [comb_bits64 _ hk s h]; rfl
  · rw [high_bit x (s := s) (by simpa using h), BitVec.getLsbD_of_ge (U64.bv x) s (by simpa using h)]; rfl
theorem teeth_sum {x y0 y1 y2 y3 y4} (h0 : Teeth x 0 y0) (h1 : Teeth x 1 y1) (h2 : Teeth x 2 y2) (h3 : Teeth x 3 y3)
    (h4 : Teeth x 4 y4) : poly x.val = poly y0.val + poly y1.val + poly y2.val + poly y3.val + poly y4.val := by
  ext s
  simp only [coeff_add, coeff_poly, bit, h0 s, h1 s, h2 s, h3 s, h4 s]
  have : s % 5 < 5 := Nat.mod_lt _ (by omega)
  generalize s % 5 = r at *
  cases x.val.testBit s <;> interval_cases r <;> simp
theorem times_run {a b i j} {x y : U128} (hx : Teeth a i x) (hy : Teeth b j y) : x * y ⦃ (z : U128) => ∀ p,
    (p % 5 = (i + j) % 5 → bit z.val p = (poly x.val * poly y.val).coeff p) ∧
    (128 ≤ p ∨ p % 5 ≠ (i + j) % 5 → (poly x.val * poly y.val).coeff p = 0) ⦄ := by
  have := Nat.mul_lt_mul'' hx.lt hy.lt
  step as ⟨z, hz⟩
  rw [hz]; exact comb_product hx.comb hy.comb _
theorem bit_xor' (x y : U128) (p : ℕ) : bit (x ^^^ y).val p = bit x.val p + bit y.val p := by rw [← bit_xor]; rfl
theorem mask_run (k : I32) (n : ℕ) (hn : n < 5) (hk : k.val = n) : field.COMB <<< k ⦃ (m : U128) => ∀ z : U128, ∀ p < 128,
    bit (z &&& m).val p = if p % 5 = n then bit z.val p else 0 ⦄ := by
  step as ⟨m, _, hm, z, p, hp⟩
  have e : U128.bv (z &&& m) = U128.bv z &&& U128.bv field.COMB <<< n := by
    rw [← show k.val.toNat = n by omega]; exact congrArg (U128.bv z &&& ·) hm
  rw [bit, show (z &&& m).val.testBit p = (U128.bv (z &&& m)).getLsbD p from rfl, e, BitVec.getLsbD_and, comb_bits n hn p hp,
    bit, val_bit]
  by_cases c : p % 5 = n <;> simp [c]
theorem mask_zero (z : U128) (p) (hp : p < 128) : bit (z &&& field.COMB).val p = if p % 5 = 0 then bit z.val p else 0 := by
  have := comb_bits 0 (by omega) p hp
  rw [BitVec.shiftLeft_zero] at this
  rw [bit, val_bit, show (z &&& field.COMB).bv = z.bv &&& U128.bv field.COMB from rfl, BitVec.getLsbD_and, this, bit, val_bit]
  by_cases c : p % 5 = 0 <;> simp [c]

theorem clmul_run (a b : U64) : field.clmul a b ⦃ c => poly c.val = poly a.val * poly b.val ⦄ := by
  unfold field.clmul
  simp only [lift, bind_tc_ok]
  refine spec_bind (teeth_run a 0#u32 (by simp)) fun a0 (ha0 : Teeth a 0 a0) => ?_
  refine spec_bind (teeth_run a 1#u32 (by simp)) fun a1 (ha1 : Teeth a 1 a1) => ?_
  refine spec_bind (teeth_run a 2#u32 (by simp)) fun a2 (ha2 : Teeth a 2 a2) => ?_
  refine spec_bind (teeth_run a 3#u32 (by simp)) fun a3 (ha3 : Teeth a 3 a3) => ?_
  refine spec_bind (teeth_run a 4#u32 (by simp)) fun a4 (ha4 : Teeth a 4 a4) => ?_
  refine spec_bind (teeth_run b 0#u32 (by simp)) fun b0 (hb0 : Teeth b 0 b0) => ?_
  refine spec_bind (teeth_run b 1#u32 (by simp)) fun b1 (hb1 : Teeth b 1 b1) => ?_
  refine spec_bind (teeth_run b 2#u32 (by simp)) fun b2 (hb2 : Teeth b 2 b2) => ?_
  refine spec_bind (teeth_run b 3#u32 (by simp)) fun b3 (hb3 : Teeth b 3 b3) => ?_
  refine spec_bind (teeth_run b 4#u32 (by simp)) fun b4 (hb4 : Teeth b 4 b4) => ?_
  refine spec_bind (times_run ha0 hb0) fun z00 h00 => ?_
  refine spec_bind (times_run ha1 hb4) fun z14 h14 => ?_
  refine spec_bind (times_run ha2 hb3) fun z23 h23 => ?_
  refine spec_bind (times_run ha3 hb2) fun z32 h32 => ?_
  refine spec_bind (times_run ha4 hb1) fun z41 h41 => ?_
  refine spec_bind (times_run ha0 hb1) fun z01 h01 => ?_
  refine spec_bind (times_run ha1 hb0) fun z10 h10 => ?_
  refine spec_bind (times_run ha2 hb4) fun z24 h24 => ?_
  refine spec_bind (times_run ha3 hb3) fun z33 h33 => ?_
  refine spec_bind (times_run ha4 hb2) fun z42 h42 => ?_
  refine spec_bind (times_run ha0 hb2) fun z02 h02 => ?_
  refine spec_bind (times_run ha1 hb1) fun z11 h11 => ?_
  refine spec_bind (times_run ha2 hb0) fun z20 h20 => ?_
  refine spec_bind (times_run ha3 hb4) fun z34 h34 => ?_
  refine spec_bind (times_run ha4 hb3) fun z43 h43 => ?_
  refine spec_bind (times_run ha0 hb3) fun z03 h03 => ?_
  refine spec_bind (times_run ha1 hb2) fun z12 h12 => ?_
  refine spec_bind (times_run ha2 hb1) fun z21 h21 => ?_
  refine spec_bind (times_run ha3 hb0) fun z30 h30 => ?_
  refine spec_bind (times_run ha4 hb4) fun z44 h44 => ?_
  refine spec_bind (times_run ha0 hb4) fun z04 h04 => ?_
  refine spec_bind (times_run ha1 hb3) fun z13 h13 => ?_
  refine spec_bind (times_run ha2 hb2) fun z22 h22 => ?_
  refine spec_bind (times_run ha3 hb1) fun z31 h31 => ?_
  refine spec_bind (times_run ha4 hb0) fun z40 h40 => ?_
  refine spec_bind (mask_run 1#i32 1 (by omega) rfl) fun m1 hm1 => ?_
  refine spec_bind (mask_run 2#i32 2 (by omega) rfl) fun m2 hm2 => ?_
  refine spec_bind (mask_run 3#i32 3 (by omega) rfl) fun m3 hm3 => ?_
  refine spec_bind (mask_run 4#i32 4 (by omega) rfl) fun m4 hm4 => ?_
  rw [spec_ok, teeth_sum ha0 ha1 ha2 ha3 ha4, teeth_sum hb0 hb1 hb2 hb3 hb4]
  ext p
  simp only [mul_add, add_mul, coeff_add, coeff_poly]
  specialize h00 p; specialize h01 p; specialize h02 p; specialize h03 p; specialize h04 p; specialize h10 p
  specialize h11 p; specialize h12 p; specialize h13 p; specialize h14 p; specialize h20 p; specialize h21 p
  specialize h22 p; specialize h23 p; specialize h24 p; specialize h30 p; specialize h31 p; specialize h32 p
  specialize h33 p; specialize h34 p; specialize h40 p; specialize h41 p; specialize h42 p; specialize h43 p
  specialize h44 p
  by_cases hp : p < 128
  · simp only [bit_xor', mask_zero _ p hp, hm1 _ p hp, hm2 _ p hp, hm3 _ p hp, hm4 _ p hp]
    have : p % 5 < 5 := Nat.mod_lt _ (by omega)
    have hp' : ¬ 128 ≤ p := by omega
    generalize p % 5 = r at *
    interval_cases r <;> simp only [hp', false_or, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ne_eq, not_true_eq_false,
      not_false_eq_true, forall_const, false_imp_iff, true_and, and_true, if_true, if_false] at * <;> simp only [*] <;> ring
  · rw [bit, high_bit _ (by simpa using hp)]
    simp only [show 128 ≤ p by omega, true_or, forall_const] at *
    simp [*]

/-- A number as an element of the field. -/
noncomputable def evN (w : ℕ) : Gf 128 := Gf.ev (poly w)
theorem el_eq (x : U128) : el x = evN x.val := (Gf.ev_rep (el x)).symm
theorem el_xor (x y : U128) : el (x ^^^ y) = el x + el y := rfl
theorem x64_eq : (Gf.ofWord (2 ^ 64) : Gf 128) = Gf.ev (X ^ 64) := by rw [← Gf.ev_poly, poly_two_pow]
theorem halves (x : U128) (h : U128) (hh : h.val = x.val >>> 64) :
    poly x.val = poly (UScalar.cast .U64 x).val + X ^ 64 * poly (UScalar.cast .U64 h).val := by
  have e : (UScalar.cast .U64 h).val = x.val >>> 64 := by
    rw [← hh]; simp; rw [hh, Nat.shiftRight_eq_div_pow]; scalar_tac
  rw [e, show (UScalar.cast .U64 x).val = x.val % 2 ^ 64 by simp]
  ext p
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  by_cases c : 64 ≤ p <;> simp [c, bit, Nat.testBit_mod_two_pow, -Nat.reducePow, show (p < 64) = ¬ 64 ≤ p by simp]
theorem times_x64_run (x : U128) : field.times_x64 x ⦃ y => el y = .ofWord (2 ^ 64) * el x ⦄ := by
  unfold field.times_x64
  simp only [lift, bind_tc_ok]
  step as ⟨h, hh, _⟩
  step as ⟨l, hl, _⟩
  step as ⟨h1, e1, _⟩
  step as ⟨h2, e2, _⟩
  step as ⟨h7, e7, _⟩
  have lt : h.val < 2 ^ 64 := by rw [hh, Nat.shiftRight_eq_div_pow]; scalar_tac
  have sh : ∀ k ≤ 7, h.val <<< k % U128.size = h.val <<< k := fun k hk => Nat.mod_eq_of_lt <| by
    have := Nat.mul_lt_mul_of_lt_of_le lt (Nat.pow_le_pow_right two_pos hk) (by positivity)
    rw [Nat.shiftLeft_eq]; scalar_tac
  have hc : (UScalar.cast .U64 h).val = h.val := by simp; omega
  have hl' : l.val = (UScalar.cast .U64 x).val <<< 64 := by
    rw [hl]; simp [Nat.shiftLeft_eq, U128.size, U128.numBits]; omega
  simp only [el_xor]
  simp only [el_eq, evN, x64_eq]
  rw [e1, e2, e7, sh _ (by simp), sh _ (by simp), sh _ (by simp), hl', halves x h hh, hc]
  simp only [poly_shiftLeft, ← map_add, ← map_mul]
  have m := Gf.ev_modulus (n := 128)
  rw [modulus_128] at m
  have := CharTwo.two_eq_zero (R := (ZMod 2)[X])
  have key : ∀ c h : (ZMod 2)[X], c * X ^ 64 + h + h * X ^ 1 + h * X ^ 2 + h * X ^ 7 =
      X ^ 64 * (c + X ^ 64 * h) + h * (X ^ 128 + X ^ 7 + X ^ 2 + X + 1) := fun c h => by
    linear_combination (-(h * X ^ 128)) * this
  rw [key, map_add _ (X ^ 64 * _), map_mul _ (poly h.val), m, mul_zero, add_zero]
theorem add_run {s} (u : field.Unreduced) (a b : U128) (h : Sums u s) :
    field.Unreduced.add_product u a b ⦃ v => Sums v (s + el a * el b) ⦄ := by
  unfold field.Unreduced.add_product
  simp only [lift, bind_tc_ok]
  step as ⟨a1, ha, _⟩
  step as ⟨b1, hb, _⟩
  step with clmul_run as ⟨c0, h0⟩
  step with clmul_run as ⟨c1, h1⟩
  step with clmul_run as ⟨c2, h2⟩
  step with clmul_run as ⟨c3, h3⟩
  rw [h]
  simp only [Sums, el_xor]
  simp only [el_eq, evN, x64_eq, h0, h1, h2, h3, halves a a1 ha, halves b b1 hb, map_add, map_mul]
  ring
theorem reduce_run {s} (u : field.Unreduced) (h : Sums u s) : field.Unreduced.reduce u ⦃ c => el c = s ⦄ := by
  unfold field.Unreduced.reduce
  simp only [lift, bind_tc_ok]
  step with times_x64_run as ⟨a, ha⟩
  step with times_x64_run as ⟨b, hb⟩
  rw [h, el_xor, hb, el_xor, ha]
theorem zero_run : field.Unreduced.zero ⦃ u => Sums u 0 ⦄ := by
  refine (spec_ok _).2 ?_
  simp [Sums, show el 0#u128 = 0 from rfl]
theorem fieldAll : Field where
  clmul a b := spec_mono (clmul_run a b) fun c h => poly_injective (by rw [h, poly_clmul])
  mul a b := by
    unfold field.mul
    step with zero_run as ⟨u, hu⟩
    step with add_run u a b hu as ⟨v, hv⟩
    simpa using reduce_run v hv
  zero := zero_run
  add u s a b := add_run u a b
  reduce u s := reduce_run u
end VrfRefine.Primitives
