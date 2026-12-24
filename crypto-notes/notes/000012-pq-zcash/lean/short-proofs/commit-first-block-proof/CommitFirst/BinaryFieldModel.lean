import Verifier.ProofLayers.FieldCodeCorrectness
import CommitFirst.DenseVerifierTests
import CommitFirst.RandomOracleLog
/-! TerminalVerifier.F with the checker's own operations is the field GF(2^128); no run-time test. -/
set_option autoImplicit false
set_option linter.deprecated false
open Finset Polynomial
namespace CommitFirst.ByteVerifier
open TerminalVerifier TerminalVerifier.FieldLiftQuotients SampledLists.BuiltInstances
open TerminalVerifier.GF hiding i_add i_pow2 i_one i_two msk wf_mx i_mx go_ok i_mac i_mul sz pows inv
theorem sz : 64 < gf.s ∧ gf.s ≤ 128 ∧ gf.sh.toNat = 128 - gf.s := by decide
instance : CharP gf.K 2 := chr (by have := sz; omega)
@[simp] theorem i_add (a b) : gf.i (a + b) = gf.i a + gf.i b := ev_xor fun _ _ => F.bit_add ..
theorem i_pow2 {j} (h : j < gf.s) : gf.i (.pow2 j) = gf.x ^ j := have := sz; ev_one h fun _ _ => F.bit_pow2 _ (by omega) _ (by omega)
@[simp] theorem i_one : gf.i 1 = 1 := (i_pow2 (j := 0) (by have := sz; omega)).trans (pow_zero _)
@[simp] theorem i_two : gf.i 2 = gf.x := (i_pow2 (j := 1) (by have := sz; omega)).trans (pow_one _)
theorem msk (l h : UInt64) (j) : F.bit ⟨l, h &&& (0xffffffffffffffff >>> gf.sh)⟩ j = (F.bit ⟨l, h⟩ j && decide (j < gf.s)) := by
  have := sz
  simp only [F.bit_eq]; split
  · rw [decide_eq_true (by omega), Bool.and_true]
  · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show BitVec.toNat _ = 128 - gf.s by simp; omega]
    exact congrArg _ ((BitVec.getLsbD_allOnes (v := 64)).trans (decide_eq_decide.2 (by omega)))
theorem wf_mx (a) : gf.wf (gf.mx a) := fun j e => by rw [mx, msk, decide_eq_false (by omega), Bool.and_false]
@[simp] theorem i_mx (a) : gf.i (gf.mx a) = gf.x * gf.i a := by
  have z := sz
  have p := rt_pow (s := gf.s) (l := gf.low.toBitVec.getLsbD) (by omega)
  have q : ((63 - gf.sh).toBitVec % 64).toNat = gf.s - 1 - 64 := by simp [UInt64.toNat_sub]; omega
  have : ∀ j < gf.s, (gf.mx a).bit j = ((decide (0 < j) && a.bit (j - 1)) ^^ (gf.low.toBitVec.getLsbD j && a.bit (gf.s - 1))) := fun j e => by
    rw [mx, msk, decide_eq_true e, Bool.and_true]
    simp only [F.bit_eq, UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, if_neg (show ¬ gf.s - 1 < 64 by omega)]
    split
    · rw [if_pos (by omega)]
      refine congrArg₂ _ (by cases j <;> simp [*, -BitVec.getLsbD_eq_getElem]) (congrArg _ ((bneg ..).trans ?_))
      rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, q]; simp [*]
    · rw [BitVec.getLsbD_of_ge gf.low.toBitVec _ (by omega)]
      by_cases y : j = 64
      · simp [y, -BitVec.getLsbD_eq_getElem]
      · simp [show ¬ j - 1 < 64 by omega, show j - 64 < 64 by omega, show 0 < j by omega, show j - 64 ≠ 0 by omega, Nat.sub_right_comm,
          BitVec.getLsbD_of_ge a.lo.toBitVec (63 + (j - 64)) (by omega), -BitVec.getLsbD_eq_getElem]
  exact ev_mx (by omega) p this
theorem go_ok : ∀ n x y u v l h, gf.wf (gf.go n x y u v l h) ∧ gf.i (gf.go n x y u v l h) = gf.i ⟨l, h⟩ + FieldLiftQuotients.ev gf.x n (F.bit ⟨x, y⟩) * gf.i ⟨u, v⟩
  | 0, _, _, _, _, _, _ => ⟨fun j e => by rw [go, msk, decide_eq_false (by omega), Bool.and_false],
      (ev_congr fun j e => by rw [go, msk, decide_eq_true e, Bool.and_true]).trans (by simp [FieldLiftQuotients.ev, i])⟩
  | n + 1, x, y, u, v, l, h => by
    rw [go]
    refine (go_ok n ..).imp id fun e => e.trans ?_
    have z := sz
    rw [show F.mk (l ^^^ _) (h ^^^ _) = ⟨l, h⟩ + ⟨_, _⟩ from rfl, show F.mk (x >>> 1 ||| y <<< 63) (y >>> 1) = F.shr ⟨x, y⟩ 1 from rfl, i_add, i_mx, ev_succ,
      ev_congr fun j _ => (F.bit_shr _ (n := 1) (by omega) j).trans (by rw [Nat.add_comm]), i.eq_1 _ ⟨_ &&& _, _⟩,
      ev_and (γ := F.bit ⟨u, v⟩) (F.bit ⟨x, y⟩ 0) fun j e => ?_]
    · split <;> simp [i] <;> ring
    · simp only [F.bit_eq, UInt64.toBitVec_and, UInt64.toBitVec_sub, BitVec.getLsbD_and]
      split <;> exact congrArg _ ((bneg ..).trans (by rw [decide_eq_true (by omega)]; rfl))
@[simp] theorem i_mac (a b c) : gf.i (gf.mac a b c) = gf.i c + gf.i a * gf.i b := by rw [mac, (go_ok ..).2]; rfl
@[simp] theorem i_mul (a b) : gf.i (gf.mul a b) = gf.i a * gf.i b := by simp [mul]
theorem i_sq (a) : ∀ n, gf.i (Nat.repeat (fun a : F => gf.mul a a) n a) = gf.i a ^ 2 ^ n
  | 0 => by simp [Nat.repeat] | n + 1 => by rw [Nat.repeat, i_mul, i_sq a n]; ring
instance : Fact (Irreducible (pol gf.s gf.low.toBitVec.getLsbD)) := ⟨by
  refine pol_irr (by decide) (by have := congrArg gf.i irr1; rwa [i_sq, i_two] at this) fun d e h => ?_
  have u : IsUnit (gf.x ^ 2 ^ 64 + gf.x) := IsUnit.of_mul_eq_one _ (by simpa [x64, i_sq] using congrArg gf.i irr2)
  have k : ∀ n, gf.x ^ 2 ^ d + gf.x ∣ gf.x ^ 2 ^ (d * n) + gf.x := fun n => by
    induction n with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      have : gf.x ^ 2 ^ (d * (n + 1)) + gf.x = (gf.x ^ 2 ^ d + gf.x) ^ 2 ^ (d * n) + (gf.x ^ 2 ^ (d * n) + gf.x) := by
        rw [add_pow_char_pow, ← pow_mul, ← pow_add, add_assoc, ← add_assoc (gf.x ^ 2 ^ (d * n)), CharTwo.add_self_eq_zero, zero_add, mul_add, mul_one, add_comm d]
      rw [this]; exact dvd_add (dvd_pow_self _ (by positivity)) ih
  obtain ⟨n, hn⟩ : d ∣ 64 := (by decide : ∀ d < 128, d ∣ 128 → d ∣ 64) d e h
  have := k n; rw [← hn] at this; exact isUnit_of_dvd_unit this u⟩
theorem i_inv (a) : gf.i (gf.inv a) = (gf.i a)⁻¹ := by
  refine inv_fin card_KK ((inv_rep i_mul a 1 i_one _).2.trans rfl) fun e => ?_
  rw [GF.inv, show gf.s - 1 = 126 + 1 from rfl, Nat.repeat]
  simp [(inv_rep i_mul a 1 i_one _).1, e]
theorem i_i : Function.Injective gf.i := fun _ _ => i_inj (fun _ => F.bit_ge _) fun _ => F.bit_ge _
theorem i_m (a b : F) : gf.i (a * b) = gf.i a * gf.i b := i_mul a b
instance : Neg F := ⟨id⟩
instance : Field F := Field.ofMinimalAxioms F (fun _ _ _ => i_i (by simp [add_assoc])) (fun _ => i_i (by simp))
  (fun a => i_i (by rw [show -a = a from rfl]; simp [CharTwo.add_self_eq_zero])) (fun _ _ _ => i_i (by simp [i_m, mul_assoc])) (fun _ _ => i_i (by simp [i_m, mul_comm]))
  (fun _ => i_i (by simp [i_m])) (fun a h => i_i (by rw [i_m, show a⁻¹ = gf.inv a from rfl, i_inv, i_one, mul_inv_cancel₀ fun e => h (i_i (e.trans i_zero.symm))]))
  (i_i (by rw [show (0 : F)⁻¹ = gf.inv 0 from rfl, i_inv]; simp)) (fun _ _ _ => i_i (by simp [i_m, mul_add])) ⟨0, 1, by decide⟩
instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two]; rfl)
def eF : F ≃ UInt64 × UInt64 := ⟨fun x => (x.lo, x.hi), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
noncomputable instance : Fintype F := .ofEquiv _ eF.symm
theorem cardF : Fintype.card F = 2 ^ 128 := by rw [Fintype.card_congr eF, Fintype.card_prod, card64]; norm_num
noncomputable instance : Algebra (ZMod 2) F := ZMod.algebra F 2
theorem sum_eq (n) (f : ℕ → F) : sum n f = ∑ i ∈ range n, f i := (fold_sum id f 0 n _ fun _ _ _ => rfl).trans (zero_add _)
theorem prod_eq (n) (f : ℕ → F) : prod n f = ∏ i ∈ range n, f i := (fold_prod id f 1 n _ fun _ _ _ => rfl).trans (one_mul _)
@[simp] theorem tab_get {α} [Inhabited α] {n i} (f : ℕ → α) (h : i < n) : (tab n f)[i]! = f i := by simp [tab, h]
@[simp] theorem tab_size {α} (n) (f : ℕ → α) : (tab n f).size = n := by simp [tab]
theorem fr_eq (n) (a : F) : fr n a = a ^ 2 ^ (n % 128) := by
  rw [fr]; induction n % 128 with
  | zero => simp [Nat.repeat]
  | succ n ih => rw [Nat.repeat, ih]; ring
/-- bits of a on the powers of X -/
theorem bits_eq (a : F) : a = ∑ c ∈ range 128, if a.bit c then .pow2 c else 0 := i_i (by
  refine Eq.symm ((map_sum (⟨⟨gf.i, i_zero⟩, i_add⟩ : F →+ _) _ _).trans ?_)
  exact sum_congr rfl fun c e => by split <;> simp [i_pow2 (mem_range.1 e)])
theorem map_eq (im : A) (a : F) : Map.build im a = ∑ c ∈ range im.size, if a.bit c then im[c]! else 0 := map_ok (ι := id) rfl (fun _ _ => rfl) im a
theorem lin_eq {f : F → F} (h : ∀ a b, f (a + b) = f a + f b) (a) : lin f a = f a := by
  let g : F →+ F := .mk' f h
  rw [lin, map_eq, tab_size]; conv_rhs => rw [bits_eq a]
  refine Eq.symm ((map_sum g _ _).trans (sum_congr rfl fun c e => ?_))
  split; exacts [by rw [tab_get _ (mem_range.1 e)]; rfl, g.map_zero]
theorem ten_ok (u w : ℕ → F) : ∀ n, (ten u w n).size = 2 ^ n ∧ ∀ i < 2 ^ n, (ten u w n)[i]! = ∏ b ∈ range n, if i.testBit b then w b else u b
  | 0 => ⟨rfl, fun i h => by obtain rfl : i = 0 := by omega
                             rfl⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := ten_ok u w n
    refine ⟨by simp [ten, a]; omega, fun i h => ?_⟩
    rw [ten, prod_range_succ, getElem!_pos _ _ (by simp [a]; omega), Array.getElem_append]
    split <;> rename_i c <;> simp only [Array.size_map, a] at c
    · rw [Array.getElem_map, ← getElem!_pos, b i c, Nat.testBit_lt_two_pow c]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have l : j < 2 ^ n := by omega
      simp only [Array.getElem_map, Array.size_map, a, Nat.add_sub_cancel_left]
      rw [← getElem!_pos, b j l, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow l]
      exact congrArg (· * _) (prod_congr rfl fun k e => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 e)])
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.lin_eq
