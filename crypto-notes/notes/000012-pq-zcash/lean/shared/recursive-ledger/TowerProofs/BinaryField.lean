/-! GF(2^128) = GF(2)[X]/(X^128 + X^7 + X^2 + X + 1) on 128-bit words, computable. -/
namespace TowerProofs
def Q := BitVec 128
namespace Q
def xt (a : BitVec 128) : BitVec 128 := (a <<< 1) ^^^ (if a.getLsbD 127 then 0x87#128 else 0#128)
def go (b : BitVec 128) : Nat → BitVec 128 → Nat → BitVec 128
  | 0, _, _ => 0#128
  | n+1, a, i => (if b.getLsbD i then a else 0#128) ^^^ go b n (xt a) (i+1)
@[irreducible] def kmul (a b : BitVec 128) : BitVec 128 := go b 128 a 0
def jn (h l : UInt64) : BitVec 128 := h.toBitVec ++ l.toBitVec
@[specialize] def goU (b : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → BitVec 128) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BitVec 128
  | 0, _, h, l, s, r => k h l s r
  | n+1, i, h, l, s, r => let m : UInt64 := if (b >>> i) &&& 1 == 1 then 0xffffffffffffffff else 0
      goU b k n (i + 1) (h <<< 1 ||| l >>> 63) (l <<< 1 ^^^ (if h >>> 63 == 1 then 0x87 else 0)) (s ^^^ (h &&& m)) (r ^^^ (l &&& m))
def hi (a : BitVec 128) : UInt64 := ⟨a.extractLsb' 64 64⟩
def lo (a : BitVec 128) : UInt64 := ⟨a.extractLsb' 0 64⟩
def hiF (a : BitVec 128) : UInt64 := (a.toNat >>> 64).toUInt64
def loF (a : BitVec 128) : UInt64 := a.toNat.toUInt64
@[csimp] theorem hi_fast : @hi = @hiF := rfl
@[csimp] theorem lo_fast : @lo = @loF := rfl
def fast (a b : BitVec 128) : BitVec 128 := if a = 1#128 then b else goU (lo a) (goU (hi a) (fun _ _ s r => jn s r) 64 0) 64 0 (hi b) (lo b) 0 0
def ksq : Nat → BitVec 128 → BitVec 128
  | 0, a => a
  | n+1, a => ksq n (kmul a a)
instance : DecidableEq Q := inferInstanceAs (DecidableEq (BitVec 128))
instance : Zero Q := ⟨0#128⟩
instance : One Q := ⟨1#128⟩
instance : Inhabited Q := ⟨0#128⟩
instance : Add Q := ⟨fun a b : BitVec 128 => a ^^^ b⟩
instance : Neg Q := ⟨id⟩
instance : Mul Q := ⟨fast⟩
def invGo : Nat → Q → Q → Q
  | 0, _, r => r
  | n+1, s, r => let s := s * s; invGo n s (r * s)
instance : Inv Q := ⟨fun a => invGo 127 a 1⟩
def bit (a : Q) (i : Nat) : Bool := BitVec.getLsbD a i
def of (n : Nat) : Q := BitVec.ofNat 128 n
/-- the F2-linear map that sends bit i to m i -/
def apl (m : Nat → Q) (x : Q) : Nat → Q
  | 0 => 0
  | n+1 => if x.bit n then apl m x n + m n else apl m x n
end Q
end TowerProofs
