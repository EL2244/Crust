import VrfRefine.LatticeVrf.Proof.Abs
/-! # Arithmetic modulo q on signed words -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice
open Rust.Scalar ring.field

namespace Ntt
abbrev Zq := ZMod 281474305622017
theorem prime_val : params.PRIME.val = (281474305622017 : ℤ) := by unfold params.PRIME; rfl
theorem cast_of {a b k : ℤ} (h : a = b + k * (281474305622017 : ℤ)) : (a : Zq) = b := by
  rw [h, Int.cast_add, Int.cast_mul, show (((281474305622017 : ℤ) : ℤ) : Zq) = 0 by decide +kernel, mul_zero, add_zero]

/-! ## Words -/
section
variable {ty ty' : IScalarTy}
theorem shr_spec (x : IScalar ty) (y : IScalar ty') (k : ℕ) (hy : y.val = k) (hk : k < ty.numBits) :
    x >>> y ⦃ z => z.val = x.val / 2 ^ k ⦄ :=
  spec_mono (IScalar.ShiftRight_IScalar_spec x y (by omega) (by omega)) fun z h => by
    rw [h.1, shr_eq, show y.toNat = k by simp [IScalar.toNat, hy]]
theorem shl_core (x : IScalar ty) (k : ℕ) (h : -2 ^ (ty.numBits - 1) ≤ x.val * 2 ^ k ∧ x.val * 2 ^ k < 2 ^ (ty.numBits - 1)) :
    Int.bmod (x.val <<< k) (2 ^ ty.numBits) = x.val * 2 ^ k := by
  rw [Int.shiftLeft_eq]; exact Arith.Int.bmod_pow2_eq_of_inBounds' _ _ ty.numBits_nonzero h.1 h.2
theorem shl_spec (x : IScalar ty) (y : IScalar ty') (k : ℕ) (hy : y.val = k) (hk : k < ty.numBits)
    (h : -2 ^ (ty.numBits - 1) ≤ x.val * 2 ^ k ∧ x.val * 2 ^ k < 2 ^ (ty.numBits - 1)) : x <<< y ⦃ z => z.val = x.val * 2 ^ k ⦄ :=
  spec_mono (IScalar.ShiftLeft_IScalar_spec x y (by omega) (by omega)) fun z e => by
    rw [e.1, show y.toNat = k by simp [IScalar.toNat, hy], shl_core x k h]
theorem shl_u_spec {u : UScalarTy} (x : IScalar ty) (y : UScalar u) (hk : y.val < ty.numBits)
    (h : -2 ^ (ty.numBits - 1) ≤ x.val * 2 ^ y.val ∧ x.val * 2 ^ y.val < 2 ^ (ty.numBits - 1)) :
    x <<< y ⦃ z => z.val = x.val * 2 ^ y.val ⦄ :=
  spec_mono (IScalar.ShiftLeft_spec x y hk) fun z e => by rw [e.1, shl_core x _ h]
end
theorem narrow_spec (x : I128) (h0 : -2 ^ 63 ≤ x.val) (h1 : x.val < 2 ^ 63) : lift (IScalar.cast .I64 x) ⦃ y => y.val = x.val ⦄ :=
  IScalar.cast_inBounds_spec _ _ ⟨by scalar_tac, by scalar_tac⟩
/-- A mask of the k low bits keeps the remainder mod 2^k, for any sign. After Rust.Scalar.i32_and_low. -/
theorem i64_and_low (x m : I64) {k : ℕ} (hk : k < 64) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 64 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 64 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl

/-! ## Places of arrays -/
section
variable {T : Type} [Inhabited T] {N : Usize}
theorem aread (a : Array T N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by have := a.property; scalar_tac)) fun _ e => by
    rw [e, getElem!_pos]
theorem sread (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem vread (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, e⟩
  rw [e, getElem!_pos]
theorem lset (l : List T) (i j : ℕ) (v : T) (h : i < l.length) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem aset (a : Array T N) (i : Usize) (v : T) (j : ℕ) (h : i.val < N.val) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  rw [Array.set_val_eq, lset _ _ _ _ (by have := a.property; omega)]
theorem arepeat (v : T) (j : ℕ) (h : j < N.val) : (Array.repeat N v).val[j]! = v := by
  rw [Array.repeat_val, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
/-- Writing place i of a vector. -/
theorem vwrite (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_mut_usize i ⦃ x back =>
      x = a.val[i.val]! ∧ ∀ v, (back v).val = a.val.set i.val v ⦄ := by
  step as ⟨x, back, e, eb⟩
  exact ⟨by rw [e, getElem!_pos], fun v => by simp [eb]⟩
end
end Ntt
open Ntt

@[step] theorem centre_spec (x : I64) (h0 : 0 ≤ x.val) (h : x.val < qq) :
    ring.centre x ⦃ r => r.val = if x.val ≤ qq / 2 then x.val else x.val - qq ⦄ := by
  have hp := prime_val
  unfold ring.centre qq at *
  step as ⟨i, ei⟩
  have vi : i.val = (281474305622017 : ℤ) / 2 := by rw [ei, hp]; rfl
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  have v2 : i2.val = if i1.val < 0 then -1 else 0 := by rw [e2]; exact shr_sign i1 rfl
  step as ⟨i3, e3, _⟩
  have v3 := (sign_and v2 params.PRIME).1
  rw [← e3] at v3
  rw [hp] at v3
  split_ifs at v3 <;> (step as ⟨r, er⟩; omega)
@[step] theorem raise_spec (x : I64) (h0 : -qq ≤ x.val) (h : x.val < qq) : ring.raise x ⦃ r => r.val = x.val % qq ⦄ := by
  have hp := prime_val
  unfold ring.raise qq at *
  step as ⟨i2, e2, _⟩
  have v2 : i2.val = if x.val < 0 then -1 else 0 := by rw [e2]; exact shr_sign x rfl
  step as ⟨i3, e3, _⟩
  have v3 := (sign_and v2 params.PRIME).1
  rw [← e3] at v3
  rw [hp] at v3
  split_ifs at v3 <;> (step as ⟨r, er⟩; omega)

/-! ## The field -/
namespace Ntt
/-- c holds w, centred, with its ratio to q. -/
def IsConst (c : Constant) (w : Zq) : Prop := (c.value.val : Zq) = w ∧ |c.value.val * 2 ^ 64 - c.ratio.val * (281474305622017 : ℤ)| ≤ (281474305622017 : ℤ)
/-- x is at most B in size, and stands for w. -/
def Rep {ty : IScalarTy} (B : ℤ) (x : IScalar ty) (w : Zq) : Prop := -B ≤ x.val ∧ x.val ≤ B ∧ (x.val : Zq) = w
theorem Rep.mono {ty : IScalarTy} {B B' : ℤ} {x : IScalar ty} {w} (h : Rep B x w) (e : B ≤ B') : Rep B' x w :=
  ⟨by linarith [h.1], h.2.1.trans e, h.2.2⟩

theorem const_spec (w : I64) (h0 : 0 ≤ w.val) (h : w.val < (281474305622017 : ℤ)) : Constant.new w ⦃ c => IsConst c w.val ⦄ := by
  have hp := prime_val
  unfold Constant.new
  step as ⟨v, ev⟩
  unfold qq at ev
  have hv : -((281474305622017 : ℤ) / 2) ≤ v.val ∧ v.val ≤ (281474305622017 : ℤ) / 2 := by split_ifs at ev <;> omega
  have cv : (v.val : Zq) = w.val := by
    split_ifs at ev
    · rw [ev]
    · exact cast_of (k := -1) (by omega)
  step with IScalar.cast_inBounds_spec as ⟨i, ei⟩
  step with (shl_spec (k := 64)) as ⟨i1, e1⟩
  step with IScalar.cast_inBounds_spec as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e2, hp, e1, ei] at e3
  have a := Int.mul_tdiv_add_tmod (v.val * 2 ^ 64) (281474305622017 : ℤ)
  have b := Int.tmod_lt_of_pos (v.val * 2 ^ 64) (show 0 < (281474305622017 : ℤ) by decide)
  have c := Int.lt_tmod_of_pos (v.val * 2 ^ 64) (show 0 < (281474305622017 : ℤ) by decide)
  rw [← e3] at a
  step with narrow_spec as ⟨r, er⟩
  exact ⟨cv, abs_le.2 ⟨by simp only; omega, by simp only; omega⟩⟩

theorem mul_spec (x : I64) (c : Constant) {w : Zq} (hc : IsConst c w) :
    Fq.Insts.CoreOpsArithMulConstantFq.mul x c ⦃ r => Rep (2 * (281474305622017 : ℤ)) r (x.val * w) ⦄ := by
  have hp := prime_val
  obtain ⟨rfl, hc⟩ := hc
  have bx : |x.val| ≤ 2 ^ 63 := abs_le.2 ⟨by scalar_tac, by scalar_tac⟩
  have br : |c.ratio.val| ≤ 2 ^ 63 := abs_le.2 ⟨by scalar_tac, by scalar_tac⟩
  have b1 : |x.val * c.ratio.val| ≤ 2 ^ 63 * 2 ^ 63 := by rw [abs_mul]; gcongr
  have b2 : |x.val * (c.value.val * 2 ^ 64 - c.ratio.val * (281474305622017 : ℤ))| ≤ 2 ^ 63 * (281474305622017 : ℤ) := by rw [abs_mul]; gcongr
  rw [abs_le] at b1 b2
  unfold Fq.Insts.CoreOpsArithMulConstantFq.mul
  step with IScalar.cast_inBounds_spec as ⟨i, ei⟩
  step with IScalar.cast_inBounds_spec as ⟨i1, e1⟩
  rw [← ei, ← e1] at b1
  step as ⟨i2, e2⟩
  step with (shr_spec (k := 64)) as ⟨i3, e3⟩
  step with narrow_spec as ⟨t, et⟩
  simp only [lift, bind_tc_ok, spec_ok]
  rw [ei, e1] at e2
  rw [show x.val * (c.value.val * 2 ^ 64 - c.ratio.val * (281474305622017 : ℤ)) = x.val * c.value.val * 2 ^ 64 - i2.val * (281474305622017 : ℤ) by rw [e2]; ring] at b2
  have b3 : -(2 * (281474305622017 : ℤ)) ≤ x.val * c.value.val - t.val * (281474305622017 : ℤ) ∧ x.val * c.value.val - t.val * (281474305622017 : ℤ) ≤ 2 * (281474305622017 : ℤ) := by omega
  have e : (core.num.I64.wrapping_sub (core.num.I64.wrapping_mul x c.value) (core.num.I64.wrapping_mul t params.PRIME)).val =
      x.val * c.value.val - t.val * (281474305622017 : ℤ) := by
    rw [core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_mul_val_eq, core.num.I64.wrapping_mul_val_eq, Int.bmod_sub_bmod,
      Int.sub_bmod_bmod, hp]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  generalize core.num.I64.wrapping_sub _ _ = r at e ⊢
  refine ⟨e ▸ b3.1, e ▸ b3.2, ?_⟩
  rw [cast_of (b := x.val * c.value.val) (k := -t.val) (by rw [e]; ring)]; push_cast; rfl

theorem add_spec (x y : I64) {B B' : ℤ} {v w} (hx : Rep B x v) (hy : Rep B' y w) (h : B + B' < 2 ^ 63) :
    Fq.Insts.CoreOpsArithAddFqFq.add x y ⦃ r => Rep (B + B') r (v + w) ⦄ := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  unfold Fq.Insts.CoreOpsArithAddFqFq.add
  step as ⟨i, ei⟩
  exact ⟨by omega, by omega, by rw [ei]; push_cast; rfl⟩
theorem sub_spec (x y : I64) {B B' : ℤ} {v w} (hx : Rep B x v) (hy : Rep B' y w) (h : B + B' < 2 ^ 63) :
    Fq.Insts.CoreOpsArithSubFqFq.sub x y ⦃ r => Rep (B + B') r (v - w) ⦄ := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  unfold Fq.Insts.CoreOpsArithSubFqFq.sub
  step as ⟨i, ei⟩
  exact ⟨by omega, by omega, by rw [ei]; push_cast; rfl⟩
theorem canonical_spec (x : I64) {w} (hx : Rep (2 ^ 60) x w) :
    Fq.canonical x ⦃ r => 0 ≤ r.val ∧ r.val < (281474305622017 : ℤ) ∧ (r.val : Zq) = w ⦄ := by
  have hp := prime_val
  obtain ⟨a, b, rfl⟩ := hx
  unfold Fq.canonical
  step with (shl_spec (k := 47)) as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step with (shr_spec (k := 48)) as ⟨t, et⟩
  have ht : -2 ^ 13 ≤ t.val ∧ t.val ≤ 2 ^ 13 := by scalar_tac
  have : I64.min ≤ t.val * params.PRIME.val ∧ t.val * params.PRIME.val ≤ I64.max := by rw [hp]; scalar_tac
  step as ⟨i2, e2⟩
  rw [hp] at e2
  step as ⟨i3, e3⟩
  step as ⟨r, er⟩
  unfold qq at er
  refine ⟨by omega, by omega, cast_of (k := -t.val - i3.val / (281474305622017 : ℤ)) (by omega)⟩
theorem finish_spec (s : I128) {w} (hs : Rep (2 ^ 110) s w) : Accumulator.finish s ⦃ r => Rep (4 * (281474305622017 : ℤ)) r w ⦄ := by
  have hp := prime_val
  obtain ⟨a, b, rfl⟩ := hs
  unfold Accumulator.finish Accumulator.finish.TWO_TO_48
  step with (shr_spec (k := 48)) as ⟨i, ei⟩
  step with narrow_spec as ⟨hi, eh⟩
  simp only [lift, bind_tc_ok]
  step with (shl_spec (k := 48)) as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have lo := i64_and_low (IScalar.cast .I64 s) i3 (k := 48) (by omega) (by scalar_tac)
  rw [IScalar.cast_val_eq] at lo
  have e : Int.bmod s.val (2 ^ min IScalarTy.I64.numBits IScalarTy.I128.numBits) % 2 ^ 48 = s.val % 2 ^ 48 := by
    rw [← Int.emod_emod_of_dvd _ (show (2 ^ 48 : ℤ) ∣ ((2 ^ 64 : ℕ) : ℤ) by decide), ← Int.emod_emod_of_dvd s.val (show (2 ^ 48 : ℤ) ∣ ((2 ^ 64 : ℕ) : ℤ) by decide)]
    exact congrArg (· % 2 ^ 48) Int.bmod_emod
  rw [e] at lo
  step with (shl_spec (k := 48)) as ⟨j, ej⟩
  step as ⟨j1, f1⟩
  step with const_spec as ⟨c, hc⟩
  apply spec_bind (mul_spec hi c hc)
  intro f hf
  refine spec_mono (add_spec f _ hf (B' := 2 * (281474305622017 : ℤ)) ⟨by omega, by omega, rfl⟩ (by decide)) fun r ⟨r1, r2, r3⟩ => ⟨by omega, by omega, ?_⟩
  rw [r3, ← Int.cast_mul, ← Int.cast_add, lo]
  refine cast_of (k := -hi.val) ?_
  rw [f1, hp, ej]; scalar_tac
theorem add_product_spec (s : I128) (x y : I64) {B : ℤ} {u v w} (hs : Rep B s u) (hx : Rep (18 * (281474305622017 : ℤ)) x v) (hy : Rep (18 * (281474305622017 : ℤ)) y w)
    (h : B ≤ 2 ^ 110) : Accumulator.add_product s x y ⦃ r => Rep (B + 324 * (281474305622017 : ℤ) ^ 2) r (u + v * w) ⦄ := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy; obtain ⟨e, f, rfl⟩ := hs
  have b1 : |x.val * y.val| ≤ (18 * (281474305622017 : ℤ)) * (18 * (281474305622017 : ℤ)) := by
    rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨a, b⟩) (abs_le.2 ⟨c, d⟩) (abs_nonneg _) (by decide)
  rw [abs_le] at b1
  unfold Accumulator.add_product
  step with IScalar.cast_inBounds_spec as ⟨i, ei⟩
  step with IScalar.cast_inBounds_spec as ⟨i1, e1⟩
  rw [← ei, ← e1] at b1
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  exact ⟨by omega, by omega, by rw [e3, e2, ei, e1]; push_cast; rfl⟩
end Ntt
end VrfRefine.LatticeVrf
