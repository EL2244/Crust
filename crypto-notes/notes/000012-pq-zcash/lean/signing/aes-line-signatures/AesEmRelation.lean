import ZeroKnowledge
import Forms.Aes
/-! GF(256) as a concrete field, AES-128 of FIPS 197 and its rounds on that field, N.L = M, the AES-EM relation and its
parameters. -/
open Finset
namespace AesLineSignature
set_option linter.unusedSectionVars false
def xt (a : ℕ) : ℕ := (2 * a) ^^^ (if 128 ≤ a then 0x11b else 0)
def mulN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ mulN n (xt a) (b / 2)
lemma xt_lt : ∀ a < 256, xt a < 256 := by decide +kernel
lemma mulN_lt (n a b) (h : a < 256) : mulN n a b < 256 := by
  induction n generalizing a b with
  | zero => simp [mulN]
  | succ n ih => exact Nat.xor_lt_two_pow (n := 8) (by split_ifs <;> omega) (ih _ _ (xt_lt a h))

section iota
variable {K : Type} [Field K] [CharP K 2] (θ : K)
def io : ℕ → ℕ → K
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + θ * io k (n / 2)
lemma io_zero (k) : io θ k 0 = 0 := by induction k <;> simp [io, *]
lemma io_xor (k a b) : io θ k (a ^^^ b) = io θ k a + io θ k b := by
  induction k generalizing a b with
  | zero => simp [io]
  | succ k ih =>
    simp only [io, Nat.xor_div_two, ih, Nat.xor_mod_two_eq_one]
    by_cases h : a % 2 = 1 <;> by_cases h' : b % 2 = 1 <;> simp only [h, h'] <;> simp <;>
      first | ring1 | linear_combination -CharTwo.add_self_eq_zero (1 : K)
lemma io_succ (k a) (h : a < 2 ^ k) : io θ (k + 1) a = io θ k a := by
  induction k generalizing a with
  | zero => obtain rfl : a = 0 := by omega
            simp [io]
  | succ k ih => rw [io, ih _ (by omega)]; rfl
variable (hθ : θ ^ 8 + θ ^ 4 + θ ^ 3 + θ + 1 = 0)
include hθ
lemma io_xt (a) (h : a < 256) : io θ 8 (xt a) = θ * io θ 8 a := by
  rw [← io_succ θ 8 _ (xt_lt a h), xt, io_xor]
  have : io θ (8 + 1) (if 128 ≤ a then 0x11b else 0) = 0 := by
    split_ifs
    · simp [io]; linear_combination hθ
    · exact io_zero _ _
  rw [this, io]; simp
lemma io_mul (n a b) (h : a < 256) : io θ 8 (mulN n a b) = io θ 8 a * io θ n b := by
  induction n generalizing a b with
  | zero => rw [mulN, io_zero, io, mul_zero]
  | succ n ih =>
    rw [mulN, io_xor, ih _ _ (xt_lt a h), io_xt θ hθ a h, io.eq_2 θ _ n]
    split_ifs <;> (try simp only [io_zero]) <;> ring
end iota

/-- AES bytes -/
def B := Fin 256
instance : DecidableEq B := inferInstanceAs (DecidableEq (Fin 256))
instance : Fintype B := inferInstanceAs (Fintype (Fin 256))
instance (p : B → Prop) [h : DecidablePred p] : Decidable (∀ a, p a) := @Nat.decidableForallFin 256 p h
def β (n : ℕ) : B := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
instance : Add B := ⟨fun a b => ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 8) a.2 b.2⟩⟩
instance : Mul B := ⟨fun a b => ⟨mulN 8 a.1 b.1, mulN_lt _ _ _ a.2⟩⟩
instance : Neg B := ⟨id⟩
instance : Zero B := ⟨β 0⟩
instance : One B := ⟨β 1⟩
def p7 : ℕ → B → B
  | 0, _ => 1
  | n + 1, a => (a * a) * p7 n (a * a)
instance : Inv B := ⟨p7 7⟩
lemma inv_ok : ∀ a : B, a ≠ 0 → a * a⁻¹ = 1 := by decide +kernel

lemma model : ∃ (K : Type) (_ : Field K) (f : B → K), Function.Injective f ∧
    (∀ a b, f (a + b) = f a + f b) ∧ ∀ a b, f (a * b) = f a * f b := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_root (k := AlgebraicClosure (ZMod 2))
    (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1) (by
      have : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
        Polynomial (AlgebraicClosure (ZMod 2))).degree = 8 := by compute_degree!
      rw [this]; decide)
  have hθ : θ ^ 8 + θ ^ 4 + θ ^ 3 + θ + 1 = 0 := by simpa using h
  have m : ∀ a b : B, io θ 8 (a * b).1 = io θ 8 a.1 * io θ 8 b.1 := fun a b => io_mul θ hθ 8 _ _ a.2
  have ad : ∀ a b : B, io θ 8 (a + b).1 = io θ 8 a.1 + io θ 8 b.1 := fun a b => io_xor θ 8 _ _
  refine ⟨_, inferInstance, fun a => io θ 8 a.1, fun a b e => ?_, ad, m⟩
  by_contra c
  have := m (a + b) (a + b)⁻¹
  rw [inv_ok _ fun q => c (Fin.ext (Nat.xor_eq_zero_iff.1 (congrArg Fin.val q))), ad,
    show io θ 8 a.1 = io θ 8 b.1 from e, CharTwo.add_self_eq_zero, zero_mul] at this
  simp [show (1 : B).1 = 1 from rfl, io] at this

instance : CommRing B := CommRing.ofMinimalAxioms
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [a]; ring))
  (by decide +kernel) (by decide +kernel)
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [m]; ring))
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ => i (by simp only [m]; ring))
  (by decide +kernel)
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [a, m]; ring))
instance : Field B where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := inv_ok
  inv_zero := by decide +kernel
  nnqsmul := _
  qsmul := _
instance : CharP B 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by
  rw [← one_add_one_eq_two]; decide +kernel)

def rotl (a : B) (i : ℕ) : B := β ((a.1 <<< i) ||| (a.1 >>> (8 - i)))
/-- linear part of the S-box, FIPS 197 bit form -/
def Lb (a : B) : B := a + rotl a 1 + rotl a 2 + rotl a 3 + rotl a 4
def sb (a : B) : B := Lb a⁻¹ + β 0x63
def Nc : Fin 5 → B := ![β 0x35, β 0x8e, β 0x0e, β 0x01, β 0x01]
def Mc : Fin 5 → B := ![β 0xcd, β 0x70, β 0x4b, β 0x0a, β 0xcc]
def lin (c : Fin 5 → B) (a : B) : B := ∑ i, c i * a ^ 2 ^ i.1
theorem NL_eq_M : ∀ a, lin Nc (Lb a) = lin Mc a := by decide +kernel
lemma lin_add (c a b) : lin c (a + b) = lin c a + lin c b := by
  simp [lin, add_pow_char_pow, mul_add, sum_add_distrib]
theorem N_bij : Function.Bijective (lin Nc) := Finite.injective_iff_bijective.1 fun a b e =>
  CharTwo.add_eq_zero.1 ((by decide +kernel : ∀ a, lin Nc a = 0 → a = 0) _
    (by rw [lin_add, e, CharTwo.add_self_eq_zero]))

abbrev St := Fin 16 → B
def SR (p : Fin 16) : Fin 16 := 5 * p
def rot (p : Fin 16) (d : Fin 4) : Fin 16 := ⟨p.1 / 4 * 4 + (p.1 + d.1) % 4, by omega⟩
def MC : Fin 4 → B := ![β 2, β 3, β 1, β 1]
def IM : Fin 4 → B := ![β 14, β 11, β 13, β 9]
def mix (c : Fin 4 → B) (s : St) : St := fun p => ∑ d, c d * s (rot p d)
lemma mix_mix (c c' : Fin 4 → B) (h : ∀ e, ∑ d, c d * c' (e - d) = if e = 0 then 1 else 0) (s) :
    mix c (mix c' s) = s := by
  funext p
  have r : ∀ p d e, rot (rot p d) (e - d) = rot p e := by decide
  have r0 : ∀ p, rot p 0 = p := by decide
  have : ∀ d, mix c' s (rot p d) = ∑ e, c' (e - d) * s (rot p e) := fun d => by
    rw [mix, ← Equiv.sum_comp (Equiv.subRight d)]; simp [r]
  rw [mix]
  simp only [this, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h]; simp [r0]
lemma mix_add (c s t) : mix c (s + t) = mix c s + mix c t := by
  funext p; simp [mix, mul_add, sum_add_distrib]
lemma mix_iff (s t) : mix IM s = t ↔ s = mix MC t :=
  ⟨fun e => by rw [← e, mix_mix _ _ (by decide +kernel)], fun e => by rw [e, mix_mix _ _ (by decide +kernel)]⟩
def sub (s : St) : St := fun p => sb (s (SR p))
/-- S-box inputs of round r, for any round keys -/
def sin (rk : ℕ → St) (x : St) : ℕ → St
  | 0 => x + rk 0
  | r + 1 => mix MC (sub (sin rk x r)) + rk (r + 1)

namespace Fast
def aes (rk : ℕ → St) (x : St) : St := sub (sin rk x 9) + rk 10
def roundKey (k : St) : ℕ → St
  | 0 => k
  | r + 1 => fun p => sb (roundKey k r (rot 13 ⟨p.1 % 4, by omega⟩)) + (if p.1 % 4 = 0 then β 2 ^ r else 0) +
      ∑ j : Fin 4, if j.1 ≤ p.1 / 4 then roundKey k r ⟨4 * j.1 + p.1 % 4, by omega⟩ else 0
def ks (k : St) (r : ℕ) : St := if r ≤ 10 then roundKey k r else 0
end Fast

section standard
open Standards Standards.Fips197 Agree
/-- A byte of the field as a byte of FIPS 197, and back. -/
def toByte (b : B) : Byte := .ofFin b
def ofByte (b : Byte) : B := b.toFin
lemma toByte_add (a b : B) : toByte (a + b) = toByte a ^^^ toByte b := rfl
lemma toByte_sb : ∀ a : B, toByte (sb a) = SBOX (toByte a) := by simp only [SBOX_eq]; decide +kernel
lemma toByte_two : ∀ a : B, toByte (β 2 * a) = 0x02 • toByte a := by simp only [mul_eq_multiple]; decide +kernel
lemma toByte_three : ∀ a : B, toByte (β 3 * a) = 0x03 • toByte a := by simp only [mul_eq_multiple]; decide +kernel
lemma toByte_pow (n : ℕ) : toByte (β 2 ^ n) = pow 0x02 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', toByte_two, ih, pow, Fips197.mul_comm]

/-- The cipher of ten rounds under the round keys `rk 0` to `rk 10`. -/
def aes (rk : ℕ → St) (x : St) : St := fun p =>
  ofByte (CIPHER (.ofFn fun i => toByte (x i)) 10 (.ofFn fun j => .ofFn fun r =>
    toByte (rk (j / 4) ⟨4 * (j % 4) + r, by omega⟩)))[p]
/-- Round key `r` of the AES-128 key `k`, and zero after the last. -/
def ks (k : St) (r : ℕ) : St := fun p =>
  if h : r ≤ 10 then ofByte (KEYEXPANSION 4 (.ofFn fun i => toByte (k i)))[4 * r + p.1 / 4][p.1 % 4] else 0

/-- A state with its bytes numbered by natural numbers. -/
def nth (s : St) (i : ℕ) : Byte := toByte (s (Fin.ofNat 16 i))
lemma nth_val (s : St) (p : Fin 16) : nth s p = toByte (s p) := by rw [nth, Fin.ofNat_val_eq_self]
lemma nth_sub (s : St) (p : Fin 16) : toByte (sub s p) = Aes.subShift (nth s) p := by
  have : ∀ p : Fin 16, SR p = Fin.ofNat 16 ((p + 4 * (p % 4)) % 16) := by decide
  rw [sub, toByte_sb, this]; rfl
lemma nth_next (rk : ℕ → St) (x : St) (r : ℕ) (p : Fin 16) : nth (sin rk x (r + 1)) p =
    Aes.mix (Aes.subShift (nth (sin rk x r))) p ^^^ nth (rk (r + 1)) p := by
  have one (a : B) : β 1 * a = a := one_mul a
  simp only [nth_val, sin, Pi.add_apply, toByte_add, AesLineSignature.mix, Fin.sum_univ_four, MC, Matrix.cons_val, one,
    toByte_two, toByte_three, nth_sub]
  rfl

@[csimp] theorem aes_eq_fast : @aes = @Fast.aes := by
  funext rk x p
  have e (r i) (h : i < 16) : (16 * r + i) / 16 = r ∧ (16 * r + i) % 16 = i := by omega
  refine congrArg ofByte (?_ : _ = toByte (Fast.aes rk x p))
  rw [Fin.getElem_fin, Aes.getElem_CIPHER _ (W := fun n => nth (rk (n / 16)) (n % 16)) (fun j hj r hr => ?_)
    (fun r => nth (sin rk x r)) (fun i h => ?_) (fun r _ i h => ?_) p p.isLt]
  · simp only [e _ _ p.isLt, nth_val, Fast.aes, Pi.add_apply, toByte_add, nth_sub]
  · simp only [Vector.getElem_ofFn, ← nth_val]; congr 2 <;> omega
  · simp only [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Vector.getElem_ofFn, nth_val _ ⟨i, h⟩]; rfl
  · simp only [e _ _ h]; exact nth_next rk x r ⟨i, h⟩

lemma nth_roundKey (k : St) (r i : ℕ) (hi : i < 16) : nth (Fast.roundKey k (r + 1)) i = nth (Fast.roundKey k r) i ^^^
    if i < 4 then SBOX (nth (Fast.roundKey k r) (12 + (i + 1) % 4)) ^^^ (if i = 0 then pow 0x02 r else 0)
    else nth (Fast.roundKey k (r + 1)) (i - 4) := by
  have z : toByte 0 = 0 := rfl
  simp only [nth, ← toByte_sb, ← toByte_pow, ← z, ← apply_ite toByte, ← toByte_add]
  refine congrArg toByte ?_
  simp only [Fast.roundKey, Fin.sum_univ_four]
  generalize Fast.roundKey k r = K, β 2 ^ r = c
  interval_cases i <;> simp [Fin.ofNat, rot] <;> ring

@[csimp] theorem ks_eq_fast : @ks = @Fast.ks := by
  funext k r p
  by_cases hr : r ≤ 10
  swap; · rw [ks, dif_neg hr, Fast.ks, if_neg hr]; rfl
  rw [ks, dif_pos hr, Fast.ks, if_pos hr]
  have e (r i) (h : i < 16) : (16 * r + i) / 16 = r ∧ (16 * r + i) % 16 = i := by omega
  refine congrArg ofByte (?_ : _ = toByte (Fast.roundKey k r p))
  rw [← Aes.numbers_KEYEXPANSION (Nk := 4) (Nr := 10) _ (fun n => nth (Fast.roundKey k (n / 16)) (n % 16))
    (fun i h => by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, nth_val _ ⟨i, h⟩]; simp [Fast.roundKey])
    fun j h1 h2 t ht => ?_, ← nth_val]
  · simp only [show (4 * (4 * r + p.1 / 4) + p.1 % 4) / 16 = r by omega, show (4 * (4 * r + p.1 / 4) + p.1 % 4) % 16 = p.1 by omega]
  · obtain ⟨r, c, hc, rfl⟩ : ∃ r c, c < 4 ∧ j = 4 * (r + 1) + c := ⟨j / 4 - 1, j % 4, by omega⟩
    rw [show 4 * (4 * (r + 1) + c) + t = 16 * (r + 1) + (4 * c + t) by omega,
      show 4 * (4 * (r + 1) + c - 4) + t = 16 * r + (4 * c + t) by omega]
    simp only [e _ _ (show 4 * c + t < 16 by omega), nth_roundKey k r _ (show 4 * c + t < 16 by omega), Aes.added]
    refine congrArg _ ?_
    by_cases h : c = 0
    · subst h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, ht, if_true, show 4 * (r + 1) % 4 = 0 by omega,
        show 4 * (r + 1) / 4 - 1 = r by omega, show (4 * (4 * (r + 1) - 1) + (t + 1) % 4) / 16 = r by omega,
        show (4 * (4 * (r + 1) - 1) + (t + 1) % 4) % 16 = 12 + (t + 1) % 4 by omega]
    · rw [if_neg (show ¬ 4 * c + t < 4 by omega), if_neg (show ¬ (4 * (r + 1) + c) % 4 = 0 by omega),
        if_neg (show ¬ (4 > 6 ∧ _) by omega)]
      congr 1 <;> [congr 1; skip] <;> omega

/-- With its key schedule the cipher is AES-128. -/
theorem aes_ks (k x : St) (p : Fin 16) :
    aes (ks k) x p = ofByte (AES_128 (.ofFn fun i => toByte (x i)) (.ofFn fun i => toByte (k i)))[p] := by
  refine congrArg (fun w : Schedule 10 => ofByte (CIPHER (.ofFn fun i => toByte (x i)) 10 w)[p])
    (Vector.ext fun j hj => Vector.ext fun r hr => ?_)
  have e (b : Byte) : toByte (ofByte b) = b := rfl
  simp only [Vector.getElem_ofFn, ks, dif_pos (show j / 4 ≤ 10 by omega), e,
    show 4 * (j / 4) + (4 * (j % 4) + r) / 4 = j by omega, show (4 * (j % 4) + r) % 4 = r by omega]
end standard

/-- rows: (false,r,p) = s^r_p, (true,r,p) = t^r_p -/
abbrev I := Bool × Fin 10 × Fin 16
def aB (W : I → B) (r : Fin 10) : St :=
  if r = 9 then fun p => W (false, 0, p) else mix IM fun p => W (false, r + 1, p)
def kOf (rk : ℕ → St) (y : St) (r : Fin 10) : St :=
  (if r = 9 then rk 0 + rk 10 + y else mix IM (rk (r + 1))) + fun _ => β 0x63
def ByteOK (k : Fin 10 → St) (W : I → B) : Prop := ∀ r p, W (false, r, p) * W (true, r, p) = 1 ∧
  lin Nc (aB W r p) + lin Mc (W (true, r, SR p)) = lin Nc (k r p)

lemma st_add_iff (a b c : St) : a + b = c ↔ a = c + b := by
  rw [← sub_eq_iff_eq_add, sub_eq_add_neg, show -b = b from rfl]
/-- **valid witness ⇔ zero-free AES-EM preimage trace** -/
theorem byteOK_iff (rk y W) : ByteOK (kOf rk y) W ↔ ∃ x, aes rk x + x = y ∧ ∀ (r : Fin 10) p,
    W (false, r, p) = sin rk x r p ∧ W (false, r, p) ≠ 0 ∧ W (true, r, p) = (W (false, r, p))⁻¹ := by
  set s : Fin 10 → St := fun r p => W (false, r, p) with hs
  have row : (∀ r p, W (true, r, p) = (W (false, r, p))⁻¹) → ∀ r,
      (∀ p, lin Nc (aB W r p) + lin Mc (W (true, r, SR p)) = lin Nc (kOf rk y r p)) ↔
      if r = 9 then sub (s 9) + rk 10 + (s 0 + rk 0) = y else s (r + 1) = mix MC (sub (s r)) + rk (r + 1) := by
    intro h r
    simp only [← NL_eq_M, ← lin_add, N_bij.1.eq_iff, h, aB, kOf]
    have two : ∀ a : B, a + a = 0 := CharTwo.add_self_eq_zero
    split_ifs with q
    · subst q
      simp only [funext_iff, Pi.add_apply, sub, sb, hs]
      exact forall_congr' fun p => ⟨fun e => by
        linear_combination e + two (rk 0 p) + two (rk 10 p) + two (β 99),
        fun e => by linear_combination e - two (rk 0 p) - two (rk 10 p) - two (β 99)⟩
    · rw [← st_add_iff, ← mix_iff, mix_add]
      simp only [funext_iff, Pi.add_apply, sub, sb, hs]
      exact forall_congr' fun p => ⟨fun e => by
        linear_combination e + two (mix IM (rk (r + 1)) p) - two (Lb (W (false, r, SR p))⁻¹),
        fun e => by linear_combination e - two (mix IM (rk (r + 1)) p) + two (Lb (W (false, r, SR p))⁻¹)⟩
  have e0 : ∀ x : St, x + rk 0 + rk 0 = x := fun x => (st_add_iff _ _ _).2 rfl
  constructor
  · intro h
    have hi := fun r p => (eq_inv_of_mul_eq_one_right (h r p).1)
    have hr := fun r => (row hi r).1 fun p => (h r p).2
    have tr : ∀ n (hn : n < 10), s ⟨n, hn⟩ = sin rk (s 0 + rk 0) n := fun n => by
      induction n with
      | zero => exact fun _ => (e0 _).symm
      | succ n ih =>
        intro hn
        have := hr ⟨n, by omega⟩
        rw [if_neg (fun q => by have := congrArg Fin.val q; simp at this; omega), ih] at this
        rw [sin, ← this]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hn).symm
    refine ⟨s 0 + rk 0, ?_, fun r p => ⟨congrFun (tr r r.2) p, left_ne_zero_of_mul_eq_one (h r p).1, hi r p⟩⟩
    rw [aes_eq_fast, Fast.aes, ← tr 9 (by decide)]; exact (if_pos rfl).mp (hr 9)
  · rintro ⟨x, h1, h2⟩ r p
    have tr : ∀ r, s r = sin rk x r := fun r => funext fun p => (h2 r p).1
    refine ⟨by rw [(h2 r p).2.2, mul_inv_cancel₀ (h2 r p).2.1], (row (fun r p => (h2 r p).2.2) r).2 ?_ p⟩
    simp only [tr]
    split_ifs with q
    · rw [← h1, aes_eq_fast]; congr 1; exact e0 x
    · rw [show (r + 1).1 = r.1 + 1 from by omega, sin]

/-! The AES-128 example of FIPS 197. -/
def st (n : ℕ) : St := fun p => β (n >>> (8 * (15 - p.1)))
abbrev key0 := ks (st 0x000102030405060708090a0b0c0d0e0f)
def tab (l : List ℕ) (i : ℕ) : St := st (l.getD i 0)
lemma key0_eq : ∀ r ≤ 10, key0 r = tab [0x000102030405060708090a0b0c0d0e0f,0xd6aa74fdd2af72fadaa678f1d6ab76fe,0xb692cf0b643dbdf1be9bc5006830b3fe,0xb6ff744ed2c2c9bf6c590cbf0469bf41,0x47f7f7bc95353e03f96c32bcfd058dfd,0x3caaa3e8a99f9deb50f3af57adf622aa,0x5e390f7df7a69296a7553dc10aa31f6b,0x14f9701ae35fe28c440adf4d4ea9c026,0x47438735a41c65b9e016baf4aebf7ad2,0x549932d1f08557681093ed9cbe2c974e,0x13111d7fe3944a17f307a78b4d2b30c5] r := fun r h => by
  rw [key0, ks_eq_fast, Fast.ks, if_pos h]
  induction r with
  | zero => rfl
  | succ r ih => rw [Fast.roundKey, ih (by omega)]; clear ih; revert r; show ∀ r < 10, _; decide +kernel
theorem fips : aes key0 (st 0x00112233445566778899aabbccddeeff) = st 0x69c4e0d86a7b0430d8cdb78070b4c55a := by
  have s : ∀ r ≤ 9, sin key0 (st 0x00112233445566778899aabbccddeeff) r = tab [0x00102030405060708090a0b0c0d0e0f0,0x89d810e8855ace682d1843d8cb128fe4,0x4915598f55e5d7a0daca94fa1f0a63f7,0xfa636a2825b339c940668a3157244d17,0x247240236966b3fa6ed2753288425b6c,0xc81677bc9b7ac93b25027992b0261996,0xc62fe109f75eedc3cc79395d84f9cf5d,0xd1876c0f79c4300ab45594add66ff41f,0xfde3bad205e5d0d73547964ef1fe37f1,0xbd6e7c3df2b5779e0b61216e8b10b689] r := fun r => by
    induction r with
    | zero => intro _; rw [sin, key0_eq 0 (by omega)]; decide +kernel
    | succ r ih =>
      intro h; rw [sin, ih (by omega), key0_eq _ (by omega)]; clear ih; revert r; show ∀ r < 9, _; decide +kernel
  rw [aes_eq_fast, Fast.aes, s 9 le_rfl, key0_eq 10 le_rfl]; decide +kernel
abbrev plain0 := st 0x0112233445566778899aabbccddeef00
/-- a zero-free pair -/
theorem zero_free : ∀ (r : Fin 10) p, sin key0 plain0 r p ≠ 0 := by
  have s : ∀ r ≤ 9, sin key0 (st 0x0112233445566778899aabbccddeef00) r = tab [0x011321374153617f8193a1b7c1d3e10f,0x46371b4ad206736f47a89ec1e7aa56ad,0x2d9e48b02f09d2f10d3a6fb3197930bc,0xd3a3495e802766d1ebae31607202a642,0x2f6cbc455f1fb73fac1898ac80d4cabf,0x03e6e241dae3a5a4a1282338e4ea5e26,0x4afd2b32def2df1e8088781a50c0fd56,0x2e488437f90ef67d93d2c7ae28491d46,0x5f3464bf7799af37aea2f90a960daf4d,0x82c204313e87723f789ded10b360444a] r := fun r => by
    induction r with
    | zero => intro _; rw [sin, key0_eq 0 (by omega)]; decide +kernel
    | succ r ih =>
      intro h; rw [sin, ih (by omega), key0_eq _ (by omega)]; clear ih; revert r; show ∀ r < 9, _; decide +kernel
  intro r; rw [s r (by omega)]; revert r; decide +kernel
#print axioms zero_free
#print axioms fips
#print axioms NL_eq_M
#print axioms N_bij
#print axioms byteOK_iff
end AesLineSignature
