import Proof.Program.WordsShared
/-! # P-521: the operations of field.h on words -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word NistP.Shell C521
open Sp800186 (P521.p)
namespace W521
open NistP.Shell.P521 (Cls Below bound)

set_option exponentiation.threshold 600

variable {F : Calls} {Q : Pairs P521.p}

/-- A build with the format of P-521. -/
abbrev as521 (B : Build) : Build := { B with L := 66, n := 9, radix := 58, mag := Cls, loose := Cls 8, plain := fun _ => True }

macro "limbs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Cls, Below, bound, val, seg, Nat.reduceAdd,
  Nat.reduceMul, Nat.reducePow, Nat.mul_zero, Nat.add_zero, and_true] $[$loc]?)

theorem fits (B : Build) : Fits (as521 B) P521.p :=
  ⟨Cls.mono, id, fun _ => trivial, by simp [Cls, Below, bound, List.replicate], Nat.succ_pos _,
    (by decide +kernel : P521.p ≤ 256 ^ 66)⟩

theorem tight {a : List W} (h : (a.zip (bound (2 ^ 58) (2 ^ 57))).all (fun a => a.1.toNat ≤ a.2)) : Cls 1 a := by
  have below : ∀ (b : List ℕ) (a : List W), (a.zip b).all (fun a => a.1.toNat ≤ a.2) → Below b a := fun b => by
    induction b <;> rintro (_ | _) <;> simp_all [Below]
  exact (below _ _ h).mono (by decide) (by decide)

theorem carry_words (x) (h : Cls 63 (sub x 0 9)) : Cls 1 (sub (code.p521_fe_carry.eval F x) 0 9) ∧
    (P521.p : ℤ) ∣ (val 58 (sub (code.p521_fe_carry.eval F x) 0 9) : ℕ) - (val 58 (sub x 0 9) : ℕ) := by
  revert h
  fn_intro
  intro h
  limbs at h
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  fn_nat
  exact ⟨by limbs; omega, by fn_mod⟩

theorem mul_small_words (x) (h : Cls 8 (sub x 0 9)) (k : (word x 9).toNat ≤ 4096) :
    Cls 1 (sub (code.p521_fe_mul_small.eval F x) 0 9) ∧ (P521.p : ℤ) ∣
      (val 58 (sub (code.p521_fe_mul_small.eval F x) 0 9) : ℕ) - ((word x 9).toNat * val 58 (sub x 0 9) : ℕ) := by
  revert h k
  fn_intro
  intro h k
  limbs at h
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  fn_nat
  exact ⟨by limbs; omega, by fn_mod⟩

theorem shrd (a b : W) : (a >>> 9 ||| b <<< 55).toNat = a.toNat / 2 ^ 9 + 2 ^ 55 * (b.toNat % 2 ^ 9) := by
  have := a.isLt
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show b.toNat * 2 ^ 55 % 2 ^ 64 = 2 ^ 55 * (b.toNat % 2 ^ 9) by omega, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]

/-- The shift by 265 bits in fe_from_wide. -/
def high (w : List W) : List W := [word w 4 >>> 9 ||| word w 5 <<< 55, word w 5 >>> 9 ||| word w 6 <<< 55,
  word w 6 >>> 9 ||| word w 7 <<< 55, word w 7 >>> 9 ||| word w 8 <<< 55, word w 8 >>> 9, 0, 0, 0, 0]

theorem val_high (w : List W) : val 64 (sub (high w) 0 9) = val 64 (sub w 0 9) / 2 ^ 265 := by
  rw [sub_self (a := high w) (k := 9) rfl]
  have h := fun i => (w.getD i 0#64).isLt
  have := h 0; have := h 1; have := h 2; have := h 3
  simp only [high, val, shrd, sub, seg, word, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reduceAdd,
    BitVec.toNat_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  omega

/-- The high and the low part of a wide input add up to it modulo p. -/
theorem wide_parts (x : List W) :
    (P521.p : ℤ) ∣ (number x 32 66 % 2 ^ 521 + number x 0 66 / 2 ^ 265 % 2 ^ 521 : ℕ) - (number x 0 98 : ℕ) := by
  have a := number_lt x 0 32; have b := number_lt x 32 34; have c := number_lt x 66 32
  rw [number_add x 0 32 66, number_add x 0 32 34, number_add x 32 34 32]
  refine ⟨-((number x 0 32 * 256 ^ 34 + number x 32 34) / 2 ^ 265 : ℕ), ?_⟩
  simp only [P521.p, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] at *
  omega

/-- The operations whose text is that of P-521. -/
structure Text521 (B : Build) (F : Calls) (op : Key → List W → List W) : Prop extends Text B F op 9 (canon B F) where
  carry : ∀ x, op .fe_carry x = code.p521_fe_carry.eval F x
  mul_small : ∀ x, op .fe_mul_small x = code.p521_fe_mul_small.eval F x
  from_bytes : ∀ x, op .fe_from_bytes x =
    sub (B.lib F "fe_from_words" (sub (B.lib F "words_from_bytes" (sub x 0 66)) 0 9)) 0 9
  from_wide : ∀ x, op .fe_from_wide x = sub (op .fe_carry (sub (op .fe_add (sub (op .fe_from_bytes (sub x 32 66)) 0 9 ++
    sub (B.lib F "fe_from_words" (high (B.lib F "words_from_bytes" (sub x 0 66)))) 0 9)) 0 9)) 0 9

variable {B : Build} {op : Key → List W → List W} (T : Text521 (as521 B) F op) (Lb : Library (as521 B) F P521.p)

local notation "Does" k => Meets (Build.L (as521 B)) (fmt (as521 B) 98 (Fits.mono (fits B)) Q) (op k) k

include T

theorem carry_is (x) (h : Cls 63 (sub x 0 9)) :
    (as521 B).Is 1 (sub (op .fe_carry x) 0 9) ((as521 B).fe P521.p (sub x 0 9)) :=
  T.carry x ▸ (carry_words x h).imp_right ofNat_eq

theorem carry : Does .fe_carry := by
  open_op id
  exact carry_is T x (hx.mono hm)

theorem mul_small : Does .fe_mul_small := by
  open_op T.mul_small
  exact (mul_small_words x (hx.1.mono hm.1) (hx.2.2.trans hm.2)).imp_right fun h => (ofNat_eq h).trans (ofNat_mul ..)

include Lb

theorem from_bytes_is (x) (h : IsBytes (sub x 0 66)) :
    (as521 B).Is 1 (sub (op .fe_from_bytes x) 0 9) (half (p := P521.p) (octets (sub x 0 66))) := by
  call c := Lb.from_words (sub ((as521 B).lib F "words_from_bytes" (sub x 0 66)) 0 (as521 B).n)
  rw [read_bytes Lb h] at c
  rw [T.from_bytes, sub_again]
  exact c trivial

theorem from_wide : Does .fe_from_wide := by
  open_op T.from_wide
  call lo := from_bytes_is T Lb (sub x 32 66)
  call e := read_bytes Lb (isBytes_sub hx 0 66 (by decide))
  call hi := Lb.from_words (high ((as521 B).lib F "words_from_bytes" (sub x 0 66))) trivial
  rw [val_high, e] at hi
  rw [T.add]
  parts
  generalize op .fe_from_bytes _ = a at *
  generalize (as521 B).lib F "fe_from_words" _ = b at *
  have lo := lo (isBytes_sub hx 32 66 (by decide))
  call sum := Lb.add (sub a 0 9 ++ sub b 0 9) 1 1
  have sum := sum lo.1 hi.1 (by decide)
  call r := carry_is T (sub ((as521 B).lib F "fe_add" (sub a 0 9 ++ sub b 0 9)) 0 9)
  have r := r (sum.1.mono (by decide))
  rw [sum.2, lo.2, hi.2, half, ← ofNat_add, show Sec1.clog2 P521.p = 521 by decide +kernel, ofNat_eq (wide_parts x)] at r
  exact r

theorem all_meet (S : Symbols (as521 B) F P521.p) (R : Runs (as521 B) F Q) : ∀ e ∈ sigs, Does e.1 :=
  Program.all_meet (fits B) T.toText Lb S R (carry T) (mul_small T)
    (by open_op id; exact from_bytes_is T Lb x hx) (from_wide T Lb)

end W521

theorem text521 {F : Calls} (I : Implements F B521.code) : W521.Text521 B521 F fun k => F.fn (idOf shapes521 k) := by
  repeat' constructor
  all_goals read I

theorem text521Lanes {F : Calls} (I : Implements F B521Lanes.code) :
    W521.Text521 B521Lanes F fun k => F.fn (idOf shapes521Lanes k) := by
  repeat' constructor
  all_goals read I

theorem words521 {F : Calls} {Q : Pairs P521.p} (I : Implements F B521.code) (Lb : Library B521 F P521.p)
    (S : Symbols B521 F P521.p) (R : Runs B521 F Q) :
    (∀ e ∈ prims shapes521, Bounds (fmt521 Q) (F.fn e.1) e.2.2) ∧ Prims 66 (seen (fmt521 Q) F info521) :=
  words_of_meets nodup521 (by decide +kernel) (W521.all_meet (B := B521) (text521 I) Lb S R)

theorem words521Lanes {F : Calls} {Q : Pairs P521.p} (I : Implements F B521Lanes.code) (Lb : Library B521Lanes F P521.p)
    (S : Symbols B521Lanes F P521.p) (R : Runs B521Lanes F Q) :
    (∀ e ∈ prims shapes521Lanes, Bounds (fmt521Lanes Q) (F.fn e.1) e.2.2) ∧
      Prims 66 (seen (fmt521Lanes Q) F info521Lanes) :=
  words_of_meets nodup521Lanes (by decide +kernel) (W521.all_meet (B := B521Lanes) (text521Lanes I) Lb S R)

theorem constsOk521 (Q : Pairs P521.p) : ConstsOk (fmt521 Q) κ521 consts521 := by
  have : ∀ e ∈ consts521, (e.2.zip (P521.bound (2 ^ 58) (2 ^ 57))).all (fun a => a.1.toNat ≤ a.2) ∧ κ521 e.1 = B521.fe _ e.2 := by
    decide +kernel
  exact fun e he => ⟨W521.tight (this e he).1, (this e he).2⟩

theorem constsOk521Lanes (Q : Pairs P521.p) : ConstsOk (fmt521Lanes Q) κ521 consts521 := constsOk521 Q

end HashToGroup.Program
