import Validator.ValidatorProofs.Fld
import Validator.ValidatorParts.AesRounds
/-! The rounds, byte by byte and bit by bit; inv8 is the inverse in F. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace ByteValidator
open Fast
theorem b16_get (f) {i} (h : i < 16) : (b16 f)[i]! = f i := by simp [b16, h]
@[simp] theorem b16_len (f) : (b16 f).length = 16 := by simp [b16]
theorem ast_len (k x r) : (ast k x r).length = 16 := by cases r <;> exact b16_len _
/-- Byte i of round key r. -/
def rkey (k : Str) (r i : ℕ) : Byte := (keys k r).1[i]!
theorem rkey_zero (k : Str) {i} (h : i < 16) : rkey k 0 i = k[i]! := by simp [rkey, keys, List.getElem!_eq_getElem?_getD, List.getElem?_take, h]
theorem rkey_one (k : Str) (i) : rkey k 1 i = k[16 + i]! := by simp [rkey, keys, List.getElem!_eq_getElem?_getD]
theorem rkey_step (k : Str) (r) {i} (h : i < 16) : rkey k (r + 2) i = kcol (keys k r).1 (sbox (rkey k (r + 1) (12 + (i % 4 + 1 - r % 2) % 4)) ^^^
    Fin.ofNat 256 (if i % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)) (i % 4) (i / 4) := by
  have e : ∀ r, (keys k (r + 1)).1 = (keys k r).2 := fun r => by rw [keys]
  rw [rkey, rkey, e, e, keys, b16_get _ h]
theorem ast_zero (k x : Str) {i} (h : i < 16) : (ast k x 0)[i]! = rkey k 0 i ^^^ x[i]! := by rw [rkey_zero k h]; exact b16_get _ h
theorem ast_step (k x : Str) (r) {i} (h : i < 16) : let s := fun i => sbox (ast k x r)[(i + 4 * (i % 4)) % 16]!; let g := fun d => s (i / 4 * 4 + (i + d) % 4)
    (ast k x (r + 1))[i]! = rkey k (r + 1) i ^^^ if r = 13 then s i else xt (g 0 ^^^ g 1) ^^^ (g 1 ^^^ (g 2 ^^^ g 3)) := by
  have e : ∀ d, i / 4 * 4 + (i + d) % 4 < 16 := fun d => by omega
  simp only [ast, b16_get _ h, b16_get _ (e _), rkey]
theorem byte_ext {a b : Byte} (h : ∀ u < 8, tb a u = tb b u) : a = b := Fin.ext (by
  have := fld_ext (s := 0) (t := 0) (n := 8) (y := tb a) (y' := tb b) (by simpa using h)
  rw [fld_tb, fld_tb] at this; omega)
theorem tb_bxor (a b : Byte) {u} (h : u < 8) : tb (a ^^^ b).1 u = tb a u + tb b u :=
  (congrArg b2 ((Nat.testBit_mod_two_pow (a.1 ^^^ b.1) 8 u).trans (by simp [h]))).trans (tb_xor ..)
theorem tb_xt : ∀ a : Byte, ∀ u < 8, tb (xt a) u = (if u = 0 then 0 else tb a (u - 1)) + if Nat.testBit 27 u then tb a 7 else 0 := by
  rw [xt_eq_fast]; decide +kernel
theorem tb_aff : ∀ y : Byte, ∀ u < 8, tb (aff8 y) u = tb y u + (tb y ((u + 4) % 8) + (tb y ((u + 5) % 8) + (tb y ((u + 6) % 8) + (tb y ((u + 7) % 8) + tb 0x63 u)))) := by
  decide +kernel
theorem tb_get : ∀ (s : Str) (i : ℕ) {u}, u < 8 → tb (s[i]! : Byte).1 u = tb (val s) (8 * i + u)
  | [], _, _, _ => by show tb 0 _ = tb 0 _; simp [tb]
  | b :: s, 0, u, h => by rw [val, add_comm b.1, tb, tb, Nat.testBit_two_pow_mul_add _ (i := 8) b.2, if_pos (by omega)]; simp
  | b :: s, i + 1, u, h => by
    rw [val, add_comm b.1, List.getElem!_cons_succ, tb_get s i h, tb, tb, Nat.testBit_two_pow_mul_add _ (i := 8) b.2, if_neg (by omega)]; congr 2; omega
/-- A byte in F. -/
noncomputable def sy8 (y : ℕ → F2) : F := ∑ u ∈ range 8, ze u * algebraMap F2 F (y u)
def s8 (a : ℕ) : F := span ZE 8 a
theorem s8_eq (a) : s8 a = sy8 (tb a) := by rw [s8, span_eq]; exact sum_congr rfl fun u _ => by rw [Algebra.smul_def, mul_comm]; rfl
theorem ze8_li : LinearIndependent F2 fun i : Fin 8 => ZE[i.1]! := ze_li.comp (Fin.castLE (by decide)) (Fin.castLE_injective _)
theorem s8_inj {a b : Byte} (e : s8 a = s8 b) : a = b := Fin.ext (span_inj ze8_li a.2 b.2 e)
def Z8 : List ℕ := (List.range 8).map fun i => ZE[i]!.toNat
theorem s8_nat (a) : (s8 a).toNat = spanN Z8 a := by
  rw [← toNat_span, s8, span_eq, span_eq]
  exact congrArg _ (sum_congr rfl fun u m => by have : u < 8 := mem_range.1 m; simp [Z8, this])
theorem s8_inv (a : Byte) (h : a ≠ 0) : s8 a * s8 (inv8 a) = 1 := F.toNat_inj (by
  rw [F.toNat_mul, s8_nat, s8_nat, inv8_eq_fast]; revert a; decide +kernel)
theorem s8_zero : s8 (0 : Byte) = 0 := by simp [s8_eq, sy8, tb, b2]
theorem inv8_of {a b : Byte} (h : s8 a + s8 a ^ 2 * s8 b = 0) (h' : s8 b + s8 b ^ 2 * s8 a = 0) : b = inv8 a := by
  by_cases z : a = 0
  · subst z; rw [s8_zero, mul_zero, add_zero, ← s8_zero] at h'; exact (s8_inj h').trans (by rw [inv8_eq_fast]; decide)
  have e := s8_inv a z
  refine s8_inj ?_
  have := CharTwo.add_eq_zero.mp h
  generalize s8 a = x, s8 b = y, s8 (inv8 a) = w at *
  linear_combination (-(y * (x * w + 1)) + w) * e - w ^ 2 * this
theorem ze8_mem : ∀ i < 8, ZE[i]! ∈ Sub 8 := mem_chk (by decide +kernel)
theorem sy8_mem (y) : sy8 y ∈ Sub 8 := sum_mem fun u m => mul_mem (ze8_mem u (mem_range.1 m)) (algebraMap_mem _ _)
theorem of_mem8 {x : F} (h : x ∈ Sub 8) : ∃ y, x = sy8 y := by
  have := congrArg (Sub 8).val ((subB (by decide) ZE ze8_mem ze8_li).sum_repr ⟨x, h⟩)
  refine ⟨fun u => if l : u < 8 then (subB (by decide) ZE ze8_mem ze8_li).repr ⟨x, h⟩ ⟨u, l⟩ else 0, this.symm.trans ?_⟩
  rw [map_sum, sy8, sum_range]
  exact sum_congr rfl fun u _ => by rw [map_smul, Algebra.smul_def, mul_comm, dif_pos u.2]; exact congrArg (· * _) (subB_apply u)
theorem sep8 {S : ℕ → F} (m : ∀ j, S j ∈ Sub 8) (h : ∑ j ∈ range 16, ze (8 * j) * S j = 0) {j} (l : j < 16) : S j = 0 := by
  choose y e using fun j => of_mem8 (m j)
  have : B1 (fun b => y (b / 8) (b % 8)) = 0 := by
    have := sum88 (fun j u => ze (8 * j + u) * algebraMap F2 F (y j u)) 16
    simp only [Nat.div_add_mod] at this
    refine this.trans (Eq.trans (sum_congr rfl fun j m => ?_) h)
    rw [e j, sy8, mul_sum]
    exact sum_congr rfl fun u n => by rw [← mul_assoc, show ze (8 * j) * ze u = ze (8 * j + u) from ze_mul8 (mem_range.1 m) (mem_range.1 n)]
  rw [e j]
  refine sum_eq_zero fun u n => ?_
  have := B1_zero this (b := 8 * j + u) (by have := mem_range.1 n; omega)
  have n := mem_range.1 n
  rw [show (8 * j + u) / 8 = j by omega, show (8 * j + u) % 8 = u by omega] at this
  rw [this, map_zero, mul_zero]
theorem ze_sq : ∀ t < 8, ze t ^ 2 = s8 (0x9aab6c1b40100401 >>> (8 * t)) := fun t l => F.toNat_inj (by
  rw [pow_two, F.toNat_mul, s8_nat]; revert t; decide +kernel)
theorem sy8_sq (y : ℕ → F2) : (∑ t ∈ range 64, if Nat.testBit 0x9aab6c1b40100401 t then ze (t % 8) * algebraMap F2 F (y (t / 8)) else 0) = sy8 y ^ 2 := by
  have := sum88 (fun t u => if Nat.testBit 0x9aab6c1b40100401 (8 * t + u) then ze u * algebraMap F2 F (y t) else 0) 8
  simp only [Nat.div_add_mod] at this
  rw [this, sy8, sum_pow_char]
  refine sum_congr rfl fun t m => ?_
  rw [mul_pow, ze_sq t (mem_range.1 m), ← map_pow, ZMod.pow_card, s8_eq, sy8, sum_mul]
  exact sum_congr rfl fun u _ => by rw [tb_shift, ← ite_tb, ite_mul, zero_mul]
end ByteValidator
