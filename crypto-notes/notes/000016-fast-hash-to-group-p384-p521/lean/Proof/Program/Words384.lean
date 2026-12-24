import Proof.Program.WordsShared
/-! # P-384: the operations of field.h on words -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word NistP.Shell C384
open Sp800186 (P384.p)
namespace W384

set_option exponentiation.threshold 600

variable {F : Calls} {Q : Pairs P384.p}

/-- A build with the format of P-384. -/
abbrev as384 (B : Build) : Build :=
  { B with L := 48, n := 6, radix := 64, mag := fun _ a => val 64 a < P384.p, loose := fun _ => True,
           plain := fun a => val 64 a < P384.p }

theorem fits (B : Build) : Fits (as384 B) P384.p :=
  ⟨fun h _ => h, fun _ => trivial, id, (by decide +kernel : val 64 (.replicate 6 0) < P384.p), Nat.succ_pos _,
    (by decide +kernel : P384.p ≤ 256 ^ 48)⟩

/-- fe_mul_small before its two calls: the six low words of the product, and what the seventh folds to. -/
def front : Fn :=
  match code.p384_fe_mul_small.body.reverse with
  | .app _ b _ :: .app _ a _ :: r => ⟨7, r.reverse, a ++ b.drop 6⟩
  | _ => default

theorem front_words (x) (k : (word x 6).toNat ≤ 4096) : val 64 (sub (front.eval F x) 6 6) < P384.p ∧ (P384.p : ℤ) ∣
    (val 64 (sub (front.eval F x) 0 6) + val 64 (sub (front.eval F x) 6 6) : ℕ) - ((word x 6).toNat * val 64 (sub x 0 6) : ℕ) := by
  suffices h : (word (front.eval F x) 8).toNat ≤ 4096 ∧
      val 64 (sub (front.eval F x) 6 6) = (2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) * (word (front.eval F x) 8).toNat ∧
      val 64 (sub (front.eval F x) 0 6) + 2 ^ 384 * (word (front.eval F x) 8).toNat = (word x 6).toNat * val 64 (sub x 0 6) by
    delta P384.p
    exact ⟨by omega, -(word (front.eval F x) 8).toNat, by omega⟩
  revert k
  fn_intro
  intro k
  fn_nat
  exact ⟨by assumption, by simp only [val, BitVec.toNat_ofNat]; omega, Field.Lin.eq_of_dvd_zero (by fn_mod)⟩

def two384 : List W := [0xffffffff00000001, 0xffffffff, 1, 0, 0, 0]

/-- The high and the low part of a wide input add up to it modulo p. -/
theorem wide_parts (x : List W) : (P384.p : ℤ) ∣
    (number x 24 48 % 2 ^ 384 + number x 0 48 / 2 ^ 192 * val 64 two384 : ℕ) - (number x 0 72 : ℕ) := by
  have a := number_lt x 0 24; have b := number_lt x 24 24; have c := number_lt x 48 24
  rw [show val 64 two384 = 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1 by decide +kernel, number_add x 0 24 48, number_add x 0 24 24, number_add x 24 24 24]
  refine ⟨-(number x 0 24 : ℕ), ?_⟩
  delta P384.p
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] at *
  omega

theorem val_high (w : List W) : val 64 (sub w 3 3 ++ [0, 0, 0]) = val 64 (sub w 0 6) / 2 ^ 192 := by
  have h := fun i => (w.getD i 0#64).isLt
  have := h 0; have := h 1; have := h 2
  simp only [val, sub, seg, List.cons_append, List.nil_append, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  omega

/-- The operations whose text is that of P-384. -/
structure Text384 (B : Build) (F : Calls) (op : Key → List W → List W) : Prop extends Text B F op 6 (canon B F) where
  carry : ∀ x, op .fe_carry x = sub x 0 6
  mul_small : ∀ x, op .fe_mul_small x =
    sub (B.lib F "fe_add" (canon B F (sub (front.eval F x) 0 6) ++ sub (front.eval F x) 6 6)) 0 6
  from_bytes : ∀ x, op .fe_from_bytes x = canon B F (sub (B.lib F "words_from_bytes" (sub x 0 48)) 0 6)
  from_wide : ∀ x, op .fe_from_wide x = sub (op .fe_carry (sub (op .fe_add (sub (op .fe_from_bytes (sub x 24 48)) 0 6 ++
    sub (op .fe_mul (sub (B.lib F "words_from_bytes" (sub x 0 48)) 3 3 ++ [0, 0, 0] ++ two384)) 0 6)) 0 6)) 0 6

variable {B : Build} {op : Key → List W → List W} (T : Text384 (as384 B) F op) (Lb : Library (as384 B) F P384.p)

local notation "Does" k => Meets (Build.L (as384 B)) (fmt (as384 B) 72 (Fits.mono (fits B)) Q) (op k) k

include T in
theorem carry : Does .fe_carry := by
  open_op T.carry
  exact hx

include Lb

theorem tighten (y) : (as384 B).Is 1 (canon (as384 B) F (sub y 0 6)) (.ofNat P384.p (val 64 (sub y 0 6))) := by
  have c : IsNum (canon (as384 B) F (sub y 0 6)) _ := Lb.to_words (sub y 0 6) trivial
  parts at c
  exact ⟨c.lt, c.num⟩

include T

theorem mul_small : Does .fe_mul_small := by
  open_op T.mul_small
  have f := front_words (F := F) x (hx.2.2.trans hm.2)
  generalize front.eval F x = y at *
  have t := tighten Lb y
  call c := Lb.add (canon (as384 B) F (sub y 0 6) ++ sub y 6 6) 1 1
  have c := c t.1 f.1 (by decide)
  rw [t.2, Build.fe, ← ofNat_add, ofNat_eq f.2, ofNat_mul] at c
  exact c

theorem from_bytes_is (x) (h : IsBytes (sub x 0 48)) :
    (as384 B).Is 1 (sub (op .fe_from_bytes x) 0 6) (half (p := P384.p) (octets (sub x 0 48))) := by
  have t := tighten Lb ((as384 B).lib F "words_from_bytes" (sub x 0 48))
  call e := read_bytes Lb h
  rw [T.from_bytes, half, Nat.mod_eq_of_lt ((number_lt x 0 48).trans_le (by decide +kernel)), ← e]
  exact (sub_canon (as384 B) F _).symm ▸ t

theorem from_wide : Does .fe_from_wide := by
  open_op T.from_wide
  call lo := from_bytes_is T Lb (sub x 24 48)
  call e := read_bytes Lb (isBytes_sub hx 0 48 (by decide))
  have w := val_high ((as384 B).lib F "words_from_bytes" (sub x 0 48))
  have l : (sub ((as384 B).lib F "words_from_bytes" (sub x 0 48)) 3 3 ++ [0, 0, 0]).length = 6 := by simp
  rw [e] at w
  generalize sub _ 3 3 ++ _ = t at *
  call hi := Lb.mul (t ++ two384) trivial trivial
  rw [T.carry, T.add, T.mul]
  parts
  rw [sub_left l, sub_right l] at hi ⊢
  rw [sub_self (a := two384) (k := 6) rfl] at hi ⊢
  generalize op .fe_from_bytes _ = a at *
  generalize (as384 B).lib F "fe_mul" _ = b at *
  have lo := lo (isBytes_sub hx 24 48 (by decide))
  call r := Lb.add (sub a 0 6 ++ sub b 0 6) 1 1
  have r := r lo.1 hi.1 (by decide)
  rw [lo.2, hi.2, half, Build.fe, Build.fe, ← ofNat_mul, ← ofNat_add, w, show Sec1.clog2 P384.p = 384 by decide +kernel,
    ofNat_eq (wide_parts x)] at r
  exact r

theorem all_meet (S : Symbols (as384 B) F P384.p) (R : Runs (as384 B) F Q) : ∀ e ∈ sigs, Does e.1 :=
  Program.all_meet (fits B) T.toText Lb S R (carry T) (mul_small T Lb)
    (by open_op id; exact from_bytes_is T Lb x hx) (from_wide T Lb)

end W384

theorem text384 {F : Calls} (I : Implements F B384.code) : W384.Text384 B384 F fun k => F.fn (idOf shapes384 k) := by
  repeat' constructor
  all_goals read I

theorem text384Lanes {F : Calls} (I : Implements F B384Lanes.code) :
    W384.Text384 B384Lanes F fun k => F.fn (idOf shapes384Lanes k) := by
  repeat' constructor
  all_goals read I

theorem words384 {F : Calls} {Q : Pairs P384.p} (I : Implements F B384.code) (Lb : Library B384 F P384.p)
    (S : Symbols B384 F P384.p) (R : Runs B384 F Q) :
    (∀ e ∈ prims shapes384, Bounds (fmt384 Q) (F.fn e.1) e.2.2) ∧ Prims 48 (seen (fmt384 Q) F info384) :=
  words_of_meets nodup384 (by decide +kernel) (W384.all_meet (B := B384) (text384 I) Lb S R)

theorem words384Lanes {F : Calls} {Q : Pairs P384.p} (I : Implements F B384Lanes.code) (Lb : Library B384Lanes F P384.p)
    (S : Symbols B384Lanes F P384.p) (R : Runs B384Lanes F Q) :
    (∀ e ∈ prims shapes384Lanes, Bounds (fmt384Lanes Q) (F.fn e.1) e.2.2) ∧
      Prims 48 (seen (fmt384Lanes Q) F info384Lanes) :=
  words_of_meets nodup384Lanes (by decide +kernel) (W384.all_meet (B := B384Lanes) (text384Lanes I) Lb S R)

theorem constsOk384 (Q : Pairs P384.p) : ConstsOk (fmt384 Q) κ384 consts384 :=
  show ∀ e ∈ consts384, val 64 e.2 < P384.p ∧ κ384 e.1 = B384.fe _ e.2 by decide +kernel

theorem constsOk384Lanes (Q : Pairs P384.p) : ConstsOk (fmt384Lanes Q) κ384 consts384 := constsOk384 Q

end HashToGroup.Program
