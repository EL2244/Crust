import Verifier.ProofLayers.RabinIrreducibility
import Verifier.BinaryFieldArithmetic
/-! The checker's field routines compute in fields. -/
open Polynomial Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists.BuiltInstances SampledLists.TerminalLayers FieldLiftQuotients
theorem bneg {w} (a : BitVec w) (i) : (0#w - (a &&& 1#w)).getLsbD i = (decide (i < w) && a.getLsbD 0) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  have : (1#1).setWidth w = 1#w := BitVec.eq_of_toNat_eq (by simp)
  cases a.getLsbD 0 <;> simp [this, BitVec.neg_one_eq_allOnes]
theorem t64 (a : UInt64) {i} (h : i < 64) : ((a >>> i.toUInt64) &&& 1 == 1) = a.toBitVec.getLsbD i := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj]
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, show BitVec.toNat _ = i by simp; omega, Nat.add_zero]
  cases a.toBitVec.getLsbD i <;> decide
namespace F
theorem bit_eq (a : F) (i) : a.bit i = if i < 64 then a.lo.toBitVec.getLsbD i else a.hi.toBitVec.getLsbD (i - 64) := by
  unfold bit; split
  · exact t64 _ ‹_›
  · by_cases h : i < 128
    · rw [t64 _ (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_false h, BitVec.getLsbD_of_ge _ _ (by omega)]; rfl
theorem bit_add (a b : F) (i) : (a + b).bit i = (a.bit i ^^ b.bit i) := by
  simp only [bit_eq]; split <;> exact BitVec.getLsbD_xor
theorem bit_zero (i) : (0 : F).bit i = false := by rw [bit_eq]; split <;> exact BitVec.getLsbD_zero
theorem bit_ge (a : F) {i} (h : 128 ≤ i) : a.bit i = false := by rw [bit_eq, if_neg (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
theorem bit_pow2 : ∀ i < 128, ∀ j < 128, (pow2 i).bit j = decide (i = j) := by decide +kernel
theorem ext {a b : F} (h : ∀ i < 128, a.bit i = b.bit i) : a = b := by
  cases a; cases b; simp only [bit_eq] at h
  congr 1 <;> refine UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i e => ?_)
  · simpa only [e, ite_true] using h i (by omega)
  · simpa only [Nat.not_lt.2 (Nat.le_add_left ..), ite_false, Nat.add_sub_cancel] using h (i + 64) (by omega)
theorem isZero_iff (a : F) : a.isZero = true ↔ a = 0 := by
  cases a; simp [isZero, show (0 : F) = ⟨0, 0⟩ from rfl]
theorem bit_shr (a : F) {n} (h : n < 128) (i) : (a.shr n).bit i = a.bit (n + i) := by
  have e : ∀ {n}, n < 64 → (n.toUInt64.toBitVec % 64).toNat = n := fun h => by simp; omega
  unfold shr; split
  · simp [*]
  split <;> simp (disch := omega) only [bit_eq, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, if_pos h] <;> split
  · split
    · simp [show i < 64 - n by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), show i - (64 - n) = n + i - 64 by omega]; simp [*, show ¬ i < 64 - n by omega]
  · rw [if_neg (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]; congr 1; omega
  · rw [if_neg (by omega), BitVec.getLsbD_of_ge _ (n + i - 64) (by omega)]; exact BitVec.getLsbD_zero
theorem bit_ofNat (n) {i} (h : i < 128) : (ofNat n).bit i = n.testBit i := by
  rw [bit_eq]; split
  · exact (BitVec.getLsbD_ofNat 64 n i).trans (by simp [*])
  · exact (BitVec.getLsbD_ofNat 64 (n >>> 64) _).trans (by simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega])
end F
section
variable {R : Type} [AddCommMonoid R] {ι : F → R} (h0 : ι 0 = 0) (ha : ∀ a b, ι (a + b) = ι a + ι b)
include h0 ha
theorem tbl_ok (v) : ∀ k, (tbl v k).size = 2 ^ k ∧ ∀ j < 2 ^ k, ι (tbl v k)[j]! = ∑ i ∈ range k, if j.testBit i then ι (v i) else 0
  | 0 => ⟨rfl, fun j e => by obtain rfl : j = 0 := by omega
                             exact h0⟩
  | k + 1 => by
    obtain ⟨p, q⟩ := tbl_ok v k
    refine ⟨by simp [tbl, p]; omega, fun j e => ?_⟩
    rw [tbl, getElem!_pos _ j (by simp; omega), Array.getElem_append, sum_range_succ]
    split
    · rw [← getElem!_pos, q j (by omega), Nat.testBit_lt_two_pow (by omega)]; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ k ≤ j by omega)
      rw [Array.getElem_map, ha, ← getElem!_pos, p, Nat.add_sub_cancel_left, q j (by omega), Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
      exact congrArg₂ _ (sum_congr rfl fun i y => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 y)]) rfl
/-- a map is the sum of the images of the bits -/
theorem map_ok (im : Array F) (a : F) : ι (Map.build im a) = ∑ c ∈ range im.size, if a.bit c then ι im[c]! else 0 := by
  have t : ∀ n, let t := Nat.fold n (fun i _ t => t ++ tbl (fun k => im.getD (8 * i + k) 0) 8) #[]
      t.size = 256 * n ∧ ∀ i < n, ∀ j < 256, t[256 * i + j]! = (tbl (fun k => im.getD (8 * i + k) 0) 8)[j]! := fun n => by
    induction n with
    | zero => exact ⟨rfl, nofun⟩
    | succ n ih =>
      have z := (tbl_ok h0 ha (fun k => im.getD (8 * n + k) 0) 8).1
      simp only [Nat.fold_succ]
      generalize Nat.fold n _ _ = t at ih
      refine ⟨by rw [Array.size_append]; omega, fun i e j y => ?_⟩
      rw [getElem!_pos _ _ (by rw [Array.size_append]; omega), Array.getElem_append]
      split
      · rw [← getElem!_pos, ih.2 i (by omega) j y]
      · obtain rfl : i = n := by omega
        rw [← getElem!_pos, ih.1, Nat.add_sub_cancel_left]
  have g : ∀ n i (x r : F), i + n ≤ (im.size + 7) / 8 → ι (Map.go (Map.build im).t n (256 * i) x.lo x.hi r.lo r.hi) =
      ι r + ∑ c ∈ range (8 * n), if x.bit c then ι (im.getD (8 * i + c) 0) else 0 := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ => (add_zero _).symm
    | succ n ih =>
      intro i x r e
      have y : (x.lo &&& 255).toNat = x.lo.toNat % 2 ^ 8 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
      refine (ih (i + 1) (x.shr 8) (r + _) (by omega)).trans ?_
      rw [ha, show 8 * (n + 1) = 8 + 8 * n by omega, sum_range_add, add_assoc]
      congr 2
      · refine ((congrArg ι ((t _).2 i (by omega) _ (by omega))).trans ((tbl_ok h0 ha _ 8).2 _ (by omega))).trans (sum_congr rfl fun c z => ?_)
        have z := mem_range.1 z
        rw [y, Nat.testBit_mod_two_pow, F.bit_eq, if_pos (show c < 64 by omega), decide_eq_true z]; rfl
      · exact sum_congr rfl fun c _ => by rw [F.bit_shr _ (by omega), show 8 * (i + 1) + c = 8 * i + (8 + c) by omega]
  refine (g _ 0 a 0 (Nat.zero_add _).le).trans ?_
  rw [h0, zero_add, ← sum_subset (range_subset_range.2 (show im.size ≤ _ by omega)) fun c _ e => by simp [show ¬ c < im.size by simpa using e, h0]]
  exact sum_congr rfl fun c e => by simp [mem_range.1 e]
end
namespace GF
variable (f : GF)
abbrev K := KK f.s f.low.toBitVec.getLsbD
noncomputable abbrev x : f.K := rt _ _
noncomputable def i (a : F) : f.K := FieldLiftQuotients.ev f.x f.s a.bit
def wf (a : F) : Prop := ∀ j, f.s ≤ j → a.bit j = false
variable {f}
theorem i_inj {a b} (p : f.wf a) (q : f.wf b) (h : f.i a = f.i b) : a = b :=
  F.ext fun j _ => if e : j < f.s then ev_inj h j e else by rw [p j (by omega), q j (by omega)]
@[simp] theorem i_zero : f.i 0 = 0 := by simp [i, FieldLiftQuotients.ev, F.bit_zero]
theorem wf_zero : f.wf 0 := fun _ _ => F.bit_zero _
theorem wf_add {a b} (p : f.wf a) (q : f.wf b) : f.wf (a + b) := fun j e => by rw [F.bit_add, p j e, q j e]; rfl
theorem i_ne {a} (p : f.wf a) (h : (!a.isZero) = true) : f.i a ≠ 0 := fun e => by
  rw [(F.isZero_iff a).2 (i_inj p wf_zero (e.trans i_zero.symm))] at h; cases h
variable [k : Fact (f.ok = true)]
theorem oks : (((((64 < f.s ∧ f.s ≤ 128 ∧ f.sh.toNat = 128 - f.s) ∧ ∀ i < f.s, f.FB[i]! = .pow2 i) ∧
    ∀ i < f.s * f.s, f.mul f.FB[i]! f.FB[i]! = f.FB[(i + f.s) % (f.s * f.s)]!) ∧
    ∀ d < f.s, f.s % d ≠ 0 ∨ f.mul (f.FB[d * f.s + 1]! + 2) (f.inv (f.FB[d * f.s + 1]! + 2)) = 1) ∧ f.dualOf f.bs[f.s - 1]! = f.bs) ∧ ∀ i < f.s, ∀ j < f.s,
      Map.build (.ofFn (n := f.s) fun c => f.s.fold (fun t _ y => y + f.FB[t * f.s + c]!) 0) (f.tpow f.bs[i]! f.s)[j]! = if i = j then 1 else 0 := by
  simpa only [ok, Bool.and_eq_true, decide_eq_true_eq, nall, Bool.or_eq_true] using k.out
theorem sz : 64 < f.s ∧ f.s ≤ 128 ∧ f.sh.toNat = 128 - f.s := oks.1.1.1.1.1
instance : CharP f.K 2 := chr (by have := sz (f := f); omega)
@[simp] theorem i_add (a b) : f.i (a + b) = f.i a + f.i b := ev_xor fun _ _ => F.bit_add ..
theorem i_pow2 {j} (h : j < f.s) : f.i (.pow2 j) = f.x ^ j := have := sz (f := f); ev_one h fun _ _ => F.bit_pow2 _ (by omega) _ (by omega)
@[simp] theorem i_one : f.i 1 = 1 := (i_pow2 (j := 0) (by have := sz (f := f); omega)).trans (pow_zero _)
@[simp] theorem i_two : f.i 2 = f.x := (i_pow2 (j := 1) (by have := sz (f := f); omega)).trans (pow_one _)
theorem msk (l h : UInt64) (j) : F.bit ⟨l, h &&& (0xffffffffffffffff >>> f.sh)⟩ j = (F.bit ⟨l, h⟩ j && decide (j < f.s)) := by
  have := sz (f := f)
  simp only [F.bit_eq]; split
  · rw [decide_eq_true (by omega), Bool.and_true]
  · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show BitVec.toNat _ = 128 - f.s by simp; omega]
    exact congrArg _ ((BitVec.getLsbD_allOnes (v := 64)).trans (decide_eq_decide.2 (by omega)))
theorem wf_mx (a) : f.wf (f.mx a) := fun j e => by rw [mx, msk, decide_eq_false (by omega), Bool.and_false]
@[simp] theorem i_mx (a) : f.i (f.mx a) = f.x * f.i a := by
  have z := sz (f := f)
  have p := rt_pow (s := f.s) (l := f.low.toBitVec.getLsbD) (by omega)
  have q : ((63 - f.sh).toBitVec % 64).toNat = f.s - 1 - 64 := by simp [UInt64.toNat_sub]; omega
  have : ∀ j < f.s, (f.mx a).bit j = ((decide (0 < j) && a.bit (j - 1)) ^^ (f.low.toBitVec.getLsbD j && a.bit (f.s - 1))) := fun j e => by
    rw [mx, msk, decide_eq_true e, Bool.and_true]
    simp only [F.bit_eq, UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, if_neg (show ¬ f.s - 1 < 64 by omega)]
    split
    · rw [if_pos (by omega)]
      refine congrArg₂ _ (by cases j <;> simp [*, -BitVec.getLsbD_eq_getElem]) (congrArg _ ((bneg ..).trans ?_))
      rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, q]; simp [*]
    · rw [BitVec.getLsbD_of_ge f.low.toBitVec _ (by omega)]
      by_cases y : j = 64
      · simp [y, -BitVec.getLsbD_eq_getElem]
      · simp [show ¬ j - 1 < 64 by omega, show j - 64 < 64 by omega, show 0 < j by omega, show j - 64 ≠ 0 by omega, Nat.sub_right_comm,
          BitVec.getLsbD_of_ge a.lo.toBitVec (63 + (j - 64)) (by omega), -BitVec.getLsbD_eq_getElem]
  exact ev_mx (by omega) p this
theorem go_ok : ∀ n x y u v l h, f.wf (f.go n x y u v l h) ∧ f.i (f.go n x y u v l h) = f.i ⟨l, h⟩ + FieldLiftQuotients.ev f.x n (F.bit ⟨x, y⟩) * f.i ⟨u, v⟩
  | 0, _, _, _, _, _, _ => ⟨fun j e => by rw [go, msk, decide_eq_false (by omega), Bool.and_false],
      (ev_congr fun j e => by rw [go, msk, decide_eq_true e, Bool.and_true]).trans (by simp [FieldLiftQuotients.ev, i])⟩
  | n + 1, x, y, u, v, l, h => by
    rw [go]
    refine (go_ok n ..).imp id fun e => e.trans ?_
    have z := sz (f := f)
    rw [show F.mk (l ^^^ _) (h ^^^ _) = ⟨l, h⟩ + ⟨_, _⟩ from rfl, show F.mk (x >>> 1 ||| y <<< 63) (y >>> 1) = F.shr ⟨x, y⟩ 1 from rfl, i_add, i_mx, ev_succ,
      ev_congr fun j _ => (F.bit_shr _ (n := 1) (by omega) j).trans (by rw [Nat.add_comm]), i.eq_1 _ ⟨_ &&& _, _⟩,
      ev_and (γ := F.bit ⟨u, v⟩) (F.bit ⟨x, y⟩ 0) fun j e => ?_]
    · split <;> simp [i] <;> ring
    · simp only [F.bit_eq, UInt64.toBitVec_and, UInt64.toBitVec_sub, BitVec.getLsbD_and]
      split <;> exact congrArg _ ((bneg ..).trans (by rw [decide_eq_true (by omega)]; rfl))
@[simp] theorem i_mac (a b c) : f.i (f.mac a b c) = f.i c + f.i a * f.i b := by rw [mac, (go_ok ..).2]; rfl
@[simp] theorem i_mul (a b) : f.i (f.mul a b) = f.i a * f.i b := by simp [mul]
theorem wf_mul (a b) : f.wf (f.mul a b) := by rw [mul, mac]; exact (go_ok ..).1
theorem i_dot (a p b q n) : f.i (f.dot a p b q n) = ∑ j ∈ range n, f.i a[p + j]! * f.i b[q + j]! :=
  by rw [dot, fold_sum f.i (fun j => f.i a[p + j]! * f.i b[q + j]!) _ _ _ fun _ _ _ => i_mac _ _ _, i_zero, zero_add]
theorem i_FB {c} (e : c < f.s) : ∀ t ≤ f.s, f.i f.FB[(t * f.s + c) % (f.s * f.s)]! = (f.x ^ c) ^ 2 ^ t
  | 0, _ => by rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by nlinarith), oks.1.1.1.1.2 c e, i_pow2 e]; simp
  | t + 1, h => by
    have y : t * f.s + c < f.s * f.s := by nlinarith
    rw [show (t + 1) * f.s + c = t * f.s + c + f.s by ring, ← oks.1.1.1.2 _ y, i_mul, ← Nat.mod_eq_of_lt y, i_FB e t (by omega)]; ring
theorem i_FB' {c t} (e : c < f.s) (h : t < f.s) : f.i f.FB[t * f.s + c]! = (f.x ^ c) ^ 2 ^ t := by
  rw [← i_FB e t h.le, Nat.mod_eq_of_lt (by nlinarith)]
instance : Fact (Irreducible (pol f.s f.low.toBitVec.getLsbD)) := ⟨by
  have z := sz (f := f)
  refine pol_irr (by omega) ?_ fun d e h => ?_
  · simpa using (i_FB (f := f) (c := 1) (by omega) _ le_rfl).symm.trans (by rw [Nat.add_mod_left]; simpa using i_FB (f := f) (c := 1) (by omega) 0 (by omega))
  · have := congrArg f.i ((oks.1.1.2 d e).resolve_left (by simpa using Nat.mod_eq_zero_of_dvd h))
    rw [i_mul, i_add, i_FB' (by omega) e, i_one, i_two, pow_one] at this
    exact IsUnit.of_mul_eq_one _ this⟩
@[simp] theorem i_inv (a) : f.i (f.inv a) = (f.i a)⁻¹ := by
  have z := sz (f := f)
  refine inv_fin card_KK ((inv_rep i_mul a 1 i_one _).2.trans (by rw [Nat.sub_add_cancel (by omega)])) fun e => ?_
  rw [inv, show f.s - 1 = f.s - 2 + 1 by omega, Nat.repeat]
  simp [(inv_rep i_mul a 1 i_one _).1, e]
theorem i_frob (a t) : f.i (f.frob a t) = f.i a ^ 2 ^ (t % f.s) := by
  have z := sz (f := f)
  rw [frob, fold_sum f.i (fun c => if a.bit c then (f.x ^ c) ^ 2 ^ (t % f.s) else 0) _ _ _ fun c e r => by
    split <;> simp [i_FB' e (Nat.mod_lt t (by omega))], i_zero, zero_add, i, FieldLiftQuotients.ev, sum_pow_char_pow]
  exact sum_congr rfl fun c _ => by split <;> simp
theorem i_tpow (a) {n j} (h : j < n) : f.i (f.tpow a n)[j]! = f.x ^ j * f.i a := by
  rw [tpow, (iter_get f.mx a n n).2.2 j h]
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', i_mx, ih (by omega)]; ring
theorem i_pows (a) {n j} (h : j < n) : f.i (f.pows a n)[j]! = f.i a ^ j := by
  rw [pows, (iter_get (f.mul · a) 1 n n).2.2 j h]
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', i_mul, ih (by omega)]; ring
theorem i_map (im a) : f.i (Map.build im a) = ∑ c ∈ range im.size, if a.bit c then f.i im[c]! else 0 := map_ok i_zero i_add im a
/-- a table of images of the X^c is that linear map -/
theorem map_lin {R : Type} [AddCommMonoid R] {ι : F → R} (h0 : ι 0 = 0) (ha : ∀ a b, ι (a + b) = ι a + ι b) (T : f.K →+ R) {im : Array F} (h : im.size = f.s)
    (e : ∀ c < f.s, ι im[c]! = T (f.x ^ c)) (a) : ι (Map.build im a) = T (f.i a) := by
  rw [map_ok h0 ha, h, i, FieldLiftQuotients.ev, map_sum]
  exact sum_congr rfl fun c y => by split <;> simp [e c (mem_range.1 y)]
theorem i_dual (w) {j} (h : j < f.s) : f.i (f.dual w)[j]! = f.i w * f.i f.bs[j]! := by
  have g : ∀ n, let p := fun w0 => Nat.fold n (fun j _ (p : Array F × F) => (p.1.push p.2,
      if f.s - 1 - j < 64 && (f.low >>> (f.s - 1 - j).toUInt64) &&& 1 == 1 then f.mx p.2 + w0 else f.mx p.2)) (.mkEmpty f.s, w0)
      (p (f.mul w f.bs[f.s - 1]!)).1.map f.i = (p f.bs[f.s - 1]!).1.map (f.i w * f.i ·) ∧ f.i (p (f.mul w f.bs[f.s - 1]!)).2 = f.i w * f.i (p f.bs[f.s - 1]!).2 ∧
        (p f.bs[f.s - 1]!).1.size = n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.fold_succ, Array.map_push, Array.size_push, ih, true_and, and_true]
      split <;> simp only [i_add, i_mx, i_mul, ih] <;> ring
  have e : (f.dual w).map f.i = (f.dualOf f.bs[f.s - 1]!).map (f.i w * f.i ·) := by
    simp only [dual, dualOf, Array.map_reverse]; exact congrArg _ (g _).1
  have y : (f.dualOf f.bs[f.s - 1]!).size = f.s := Array.size_reverse.trans (g _).2.2
  rw [oks.1.2] at e y
  have z := congrArg Array.size e
  simp only [Array.size_map] at z
  simpa [show j < f.bs.size by omega, show j < (f.dual w).size by omega] using congrArg (·[j]?) e
variable (f) in
/-- basis X^i, dual basis bs -/
noncomputable def fb (hs) (h : Steps 1 f.s hs) : SampledLists.TerminalLayers.FB f.K (Fin f.s) where
  e := bas _ _
  es c := f.i f.bs[c.1]!
  dual c c' := (algebraMap Z2 f.K).injective (by
    have := map_lin (f := f) i_zero i_add (∑ t ∈ range f.s, (iterateFrobenius f.K 2 t).toAddMonoidHom)
      (im := .ofFn (n := f.s) fun c => f.s.fold (fun t _ y => y + f.FB[t * f.s + c]!) 0) Array.size_ofFn (fun c e => by
      rw [getElem!_pos _ c (by simpa), Array.getElem_ofFn, fold_sum f.i (fun t => (f.x ^ c) ^ 2 ^ t) _ _ (fun t _ y => y + f.FB[t * f.s + c]!) fun t y r => by rw [i_add, i_FB' e y]]
      simp [iterateFrobenius_def]) (f.tpow f.bs[c.1]! f.s)[c'.1]!
    rw [oks.2 _ c.2 _ c'.2, i_tpow _ c'.2, apply_ite f.i] at this
    rw [FiniteField.algebraMap_trace_eq_sum_pow, rank_KK, bas_eq, mul_comm]
    simpa [iterateFrobenius_def, Fin.ext_iff] using this.symm)
  fr := frobeniusEquiv f.K 2
  hfr o a := by simpa using SampledLists.frob_pow 2 o a
  hs := hs
  steps := by rwa [rank_KK]
theorem i_neg (a t) : f.i (f.frob a (f.neg t)) = ((frobeniusEquiv f.K 2)⁻¹ ^ t : RingAut _) (f.i a) := by
  have z := sz (f := f)
  rw [← SampledLists.inv_pow_pow (frobeniusEquiv f.K 2) t (f.i _), SampledLists.frob_pow, i_frob, ← pow_mul, ← pow_add]
  obtain ⟨u, e⟩ : f.s ∣ f.neg t % f.s + t := Nat.dvd_of_mod_eq_zero (by
    rw [neg, Nat.mod_mod, Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.mod_lt _ (by omega)).le, Nat.mod_self])
  rw [e, pow_mul, ← card_KK, FiniteField.pow_card_pow]
theorem wf_coin (a) : f.wf (f.coin a) := fun j e => by have z := sz (f := f); rw [coin, F.bit_shr _ (by omega), F.bit_ge _ (by omega)]
theorem i_coin (a) : f.i (f.coin a) = FieldLiftQuotients.ev f.x f.s fun j => a.bit (128 - f.s + j) := by
  have z := sz (f := f); exact ev_congr fun j _ => by rw [coin, F.bit_shr _ (by omega), z.2.2]
/-- the points 0, 1, .. -/
noncomputable def pt (n : ℕ) : f.K := f.i (.ofNat n)
theorem pt_inj {N} (h : N < 2 ^ 64) : Set.InjOn (pt (f := f)) (Set.Iic N) := fun a p b q e => Nat.eq_of_testBit_eq fun j => by
  have z := sz (f := f)
  by_cases y : j < 64
  · rw [← F.bit_ofNat a (by omega), ev_inj e j (by omega), F.bit_ofNat b (by omega)]
  · have := Nat.pow_le_pow_right two_pos (not_lt.1 y)
    rw [Nat.testBit_lt_two_pow (p.out.trans_lt (h.trans_le this)), Nat.testBit_lt_two_pow (q.out.trans_lt (h.trans_le this))]
theorem i_lag (n z) (u : Fin (n + 1)) : f.i ((Lg.pts f (n + 1)).ev f z)[u.1]! = lag pt n (f.i z) u := by
  have g : ∀ z y, f.i (Nat.fold ((Array.range (n + 1)).map F.ofNat).size (fun j _ r => if u.1 = j then r else f.mul r (z + ((Array.range (n + 1)).map F.ofNat)[j])) y) =
      f.i y * ∏ j ∈ univ.erase u, (f.i z - pt j.1) := fun z y => by
    refine (fold_prod f.i (fun j => if u.1 = j then (1 : f.K) else f.i z - pt j) _ _ _ fun j e r => ?_).trans (congrArg (f.i y * ·) ?_)
    · split <;> simp [pt, CharTwo.sub_eq_add]
    · rw [Array.size_map, Array.size_range, Finset.prod_range, ← filter_ne, prod_filter]
      simp [Fin.ext_iff]
  rw [getElem!_pos _ _ (by simpa [Lg.ev, Lg.pts, Lg.init] using u.2)]
  simp only [Lg.ev, Lg.pts, Lg.init, Array.getElem_mapIdx, g, i_inv]
  simp [lag, lagP, Lagrange.basis, Lagrange.basisDivisor, eval_prod, prod_mul_distrib, pt]
theorem i_surj (y : f.K) : ∃ a, f.wf a ∧ f.i a = y := by
  have : ∀ s : Finset (Fin f.s), ∃ a, f.i a = ∑ j ∈ s, (bas _ _).repr y j • bas _ _ j := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert j s n ih =>
      obtain ⟨a, e⟩ := ih
      rw [sum_insert n, ← e, bas_eq, ← i_pow2 j.2]
      rcases (by decide : ∀ c : Z2, c = 0 ∨ c = 1) ((bas _ _).repr y j) with z | z <;> rw [z]
      exacts [⟨a, by simp⟩, ⟨.pow2 j + a, by simp⟩]
  obtain ⟨a, e⟩ := this univ
  exact ⟨f.mul a 1, wf_mul _ _, by simp [e]⟩
end GF
/-- the basis and its dual change places -/
noncomputable def FieldLiftQuotients.swap {K U : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype U] [DecidableEq U] [Nonempty U] (B : FB K U) : FB K U :=
  { B with
    e := basisOfLinearIndependentOfCardEqFinrank (b := B.es) (Fintype.linearIndependent_iff.2 fun g h c => by
      simpa [sum_mul, B.dual] using congrArg (fun y => Algebra.trace Z2 K (y * B.e c)) h) (finrank_eq_card_basis B.e).symm
    es := B.e
    dual c c' := by simp [mul_comm, B.dual, eq_comm] }
namespace Sm
variable (f : Sm)
abbrev K := KK f.L f.low.toBitVec.getLsbD
noncomputable abbrev x : f.K := rt _ _
noncomputable def i (a : UInt32) : f.K := FieldLiftQuotients.ev f.x f.L a.toBitVec.getLsbD
variable {f}
@[simp] theorem i_zero : f.i 0 = 0 := by simp [i, FieldLiftQuotients.ev]
variable [k : Fact (f.ok = true)]
theorem oks : ((2 ≤ f.L ∧ f.L ≤ 32 ∧ f.s.toNat = f.L ∧ f.mask.toNat = 2 ^ f.L - 1) ∧ Nat.repeat (fun a => f.mul a a) f.L 2 = 2) ∧ ∀ d < f.L, f.L % d ≠ 0 ∨
    f.mul (Nat.repeat (fun a => f.mul a a) d 2 ^^^ 2) (f.inv (Nat.repeat (fun a => f.mul a a) d 2 ^^^ 2)) = 1 := by
  simpa only [ok, Bool.and_eq_true, decide_eq_true_eq, nall, Bool.or_eq_true] using k.out
instance : CharP f.K 2 := chr (by have := (oks (f := f)).1.1; omega)
@[simp] theorem i_add (a b) : f.i (a ^^^ b) = f.i a + f.i b := ev_xor fun _ _ => BitVec.getLsbD_xor
@[simp] theorem i_one : f.i 1 = 1 := have := (oks (f := f)).1.1; (ev_one (i := 0) (by omega) fun j _ => by simp [eq_comm]).trans (pow_zero _)
@[simp] theorem i_two : f.i 2 = f.x := have := (oks (f := f)).1.1
  (ev_one (i := 1) (by omega) fun j _ => (by decide : ∀ j < 32, (2 : UInt32).toBitVec.getLsbD j = decide (1 = j)) j (by omega)).trans (pow_one _)
theorem msk {j} (e : j < f.L) : f.mask.toBitVec.getLsbD j = true := by
  rw [BitVec.getLsbD, UInt64.toNat_toBitVec, oks.1.1.2.2.2, Nat.testBit_two_pow_sub_one, decide_eq_true e]
theorem i_msk (a : UInt64) : f.i (a &&& f.mask).toUInt32 = FieldLiftQuotients.ev f.x f.L a.toBitVec.getLsbD := ev_congr fun j e => by
  have := (oks (f := f)).1.1
  simp [msk e, show j < 32 by omega, -BitVec.getLsbD_eq_getElem]
theorem i_msk' (a : UInt32) : f.i (a &&& f.mask.toUInt32) = f.i a := ev_congr fun j e => by
  have := (oks (f := f)).1.1
  simp [msk e, show j < 32 by omega, -BitVec.getLsbD_eq_getElem]
@[simp] theorem i_mx (a) : f.i (f.mx a) = f.x * f.i a := by
  have z := (oks (f := f)).1.1
  have q : ((f.s.toUInt32 - 1).toBitVec % 32).toNat = f.L - 1 := by simp [UInt32.toNat_sub]; omega
  rw [mx, i_msk']
  refine ev_mx (by omega) (rt_pow (by omega)) fun j e => ?_
  have : j < 32 := by omega
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_sub, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  refine congrArg₂ _ (by cases j <;> simp [*, -BitVec.getLsbD_eq_getElem]) (congrArg₂ _ (by simp [*, -BitVec.getLsbD_eq_getElem]) ((bneg ..).trans ?_))
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, q]; simp [*]
theorem go_ok : ∀ n a b c, f.i (f.go n a b c) = f.i c + FieldLiftQuotients.ev f.x n a.toBitVec.getLsbD * f.i b
  | 0, _, _, _ => by simp [go, i_msk', FieldLiftQuotients.ev]
  | n + 1, a, b, c => by
    have z := (oks (f := f)).1.1
    rw [go, go_ok, i_add, i_mx, ev_succ, ev_congr (γ := fun j => a.toBitVec.getLsbD (j + 1)) fun j _ => by simp [Nat.add_comm], i.eq_1 _ (_ &&& _),
      ev_and (γ := b.toBitVec.getLsbD) (a.toBitVec.getLsbD 0) fun j e => ?_]
    · split <;> simp [i] <;> ring
    · simp only [UInt32.toBitVec_and, UInt32.toBitVec_sub, BitVec.getLsbD_and]
      exact congrArg _ ((bneg ..).trans (by rw [decide_eq_true (by omega)]; rfl))
@[simp] theorem i_mac (a b c) : f.i (f.mac a b c) = f.i c + f.i a * f.i b := go_ok ..
@[simp] theorem i_mul (a b) : f.i (f.mul a b) = f.i a * f.i b := by simp [mul]
theorem i_dot (a p b q n) : f.i (f.dot a p b q n) = ∑ j ∈ range n, f.i a[p + j]! * f.i b[q + j]! :=
  by rw [dot, fold_sum f.i (fun j => f.i a[p + j]! * f.i b[q + j]!) _ _ _ fun _ _ _ => i_mac _ _ _, i_zero, zero_add]
instance : Fact (Irreducible (pol f.L f.low.toBitVec.getLsbD)) := ⟨by
  have z := (oks (f := f)).1.1
  have r : ∀ d, f.i (Nat.repeat (fun a => f.mul a a) d 2) = f.x ^ 2 ^ d := fun d => by
    induction d with
    | zero => simp [Nat.repeat]
    | succ d ih => rw [Nat.repeat, i_mul, ih]; ring
  refine pol_irr (by omega) (by rw [← r, oks.1.2, i_two]) fun d e h => ?_
  have := congrArg f.i ((oks.2 d e).resolve_left (by simpa using Nat.mod_eq_zero_of_dvd h))
  rw [i_mul, i_add, r, i_one, i_two] at this
  exact IsUnit.of_mul_eq_one _ this⟩
/-- distinct numbers below 2^L are distinct points -/
theorem pt_inj : Set.InjOn (fun n : ℕ => f.i n.toUInt32) (Set.Iio (2 ^ f.L)) := fun a p b q e => Nat.eq_of_testBit_eq fun j => by
  have z := (oks (f := f)).1.1
  by_cases y : j < f.L
  · simpa [show j < 32 by omega] using (BitVec.getLsbD_ofNat 32 a j).symm.trans ((ev_inj e j y).trans (BitVec.getLsbD_ofNat 32 b j))
  · have := Nat.pow_le_pow_right two_pos (not_lt.1 y)
    rw [Nat.testBit_lt_two_pow (p.out.trans_le this), Nat.testBit_lt_two_pow (q.out.trans_le this)]
end Sm
/-- Horner -/
theorem FieldLiftQuotients.horner {W R : Type} [CommRing R] {ι : W → R} {κ : UInt32 → R} {g : UInt32 → W → W} {o : W} {z : R} (h0 : ι o = 0) (h : ∀ c r, ι (g c r) = ι r * z + κ c)
    (a : Poly) : ι (a.foldr g o) = ∑ j ∈ range a.size, κ a[j]! * z ^ j := by
  obtain ⟨l⟩ := a
  rw [← Array.foldr_toList]
  induction l with
  | nil => simpa
  | cons c l ih => simp [h, sum_range_succ', pow_succ, ← mul_assoc, ← sum_mul] at ih ⊢; rw [ih]
end TerminalVerifier
