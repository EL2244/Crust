import LedgerSpec.KeysNotes
import ExecutableRuns.Blake3
/-! Instances for runs. toyH: a fast mixer built on the SplitMix64 finalizer (TOY). b3H: one whole BLAKE3 call on (tag as 32 bytes) ‖ words. toyVf: TOY signature = hash of key and message. -/
namespace RunHarness
open PrimeDesign
def limbsOf (w : W) : List UInt64 := let n := w.toNat; [.ofNat n, .ofNat (n >>> 64), .ofNat (n >>> 128), .ofNat (n >>> 192)]
def ofLimbs (a b c d : UInt64) : W := .ofNat 256 (a.toNat + (b.toNat <<< 64) + (c.toNat <<< 128) + (d.toNat <<< 192))
@[inline] def sm (x : UInt64) : UInt64 := let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9; let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb; x ^^^ (x >>> 31)
def rnd (s : UInt64 × UInt64 × UInt64 × UInt64) (x : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d) := s; let a := sm (a + x + 0x9e3779b97f4a7c15); let b := sm (b ^^^ a) + x; let c := sm (c + b) ^^^ a; let d := sm (d ^^^ c) + b; (b, c, d, a + d)
def toyH (salt : UInt64) (c : Call) : W :=
  let s := (c.2.flatMap limbsOf ++ [UInt64.ofNat c.2.length, 1, 2, 3, 4]).foldl rnd (salt, .ofNat c.1.ctorIdx, 7, 11); ofLimbs s.1 s.2.1 s.2.2.1 s.2.2.2
def pushW (b : ByteArray) (w : W) : ByteArray := (limbsOf w).foldl (fun b v => (List.range 8).foldl (fun b i => b.push (v >>> .ofNat (8 * i)).toUInt8) b) b
def b3H (c : Call) : W := let y := Blake3.long (c.2.foldl pushW (pushW .empty (num c.1.ctorIdx))) 20 0 8; ofLimbs y.a y.b y.c y.d
def bytesOf (w : W) : Str := (pushW .empty w).toList
def mix (t : String) (l : List W) : W :=
  let s := (l.flatMap limbsOf ++ [UInt64.ofNat l.length, 1, 2, 3, 4]).foldl rnd (0, .ofNat (val t.toUTF8.toList), 7, 11); ofLimbs s.1 s.2.1 s.2.2.1 s.2.2.2
def toySign (a : Nat) (key : Str) (m : W) : Str := (bytesOf (mix "sig" (num a :: m :: pack key))).reverse
def toyVf (a : Nat) (key : Str) (m : W) (g : Str) : Bool := g == toySign a key m
def envToy (s : UInt64 := 0) : Env := ⟨toyH s, toyVf⟩
def envB3 : Env := ⟨b3H, toyVf⟩
def hex (w : W) : String := (String.ofList (Nat.toDigits 16 (w.toNat % 2 ^ 32)))
end RunHarness
