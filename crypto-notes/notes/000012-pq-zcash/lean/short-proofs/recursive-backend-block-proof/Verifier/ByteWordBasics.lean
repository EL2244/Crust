/-! Words, bytes and bit strings (little endian throughout). -/
namespace TerminalVerifier
/-- 128 bits -/
structure F where (lo hi : UInt64) deriving DecidableEq, Inhabited, Hashable
instance : OfNat F 0 := ⟨⟨0, 0⟩⟩
instance : OfNat F 1 := ⟨⟨1, 0⟩⟩
instance : XorOp F := ⟨fun a b => ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩⟩
def hex (n : Nat) (w : Nat) : String := let s := String.ofList (Nat.toDigits 16 n); "".pushn '0' (w - s.length) ++ s
instance : ToString F := ⟨fun a => hex a.hi.toNat 16 ++ hex a.lo.toNat 16⟩
/-- byte i, 0 past the end -/
@[inline] def by8 (b : ByteArray) (i : Nat) : UInt64 := if h : i < b.size then b[i].toUInt64 else 0
def u32 (b : ByteArray) (i : Nat) : UInt64 := by8 b i + 256 * by8 b (i + 1) + 65536 * by8 b (i + 2) + 16777216 * by8 b (i + 3)
def u64 (b : ByteArray) (i : Nat) : UInt64 := u32 b i + 4294967296 * u32 b (i + 4)
def u128 (b : ByteArray) (i : Nat) : F := ⟨u64 b i, u64 b (i + 8)⟩
def p32 (b : ByteArray) (x : UInt64) : ByteArray := (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8
def p64 (b : ByteArray) (x : UInt64) : ByteArray := p32 (p32 b x) (x >>> 32)
def p128 (b : ByteArray) (x : F) : ByteArray := p64 (p64 b x.lo) x.hi
def zeros (n : Nat) : ByteArray := ⟨.replicate n 0⟩
def isZ (b : ByteArray) : Bool := b.data.all (· == 0)
def hexB (b : ByteArray) : String := b.foldl (fun s x => s ++ hex x.toNat 2) ""
@[inline] def low (k : Nat) (x : UInt64) : UInt64 := if k < 64 then x &&& ((1 : UInt64) <<< k.toUInt64 - 1) else x
/-- k ≤ 64 bits from bit p -/
def bits (b : ByteArray) (p k : Nat) : UInt64 := let s := (p % 8).toUInt64
  low k (u64 b (p / 8) >>> s ||| if s = 0 then 0 else by8 b (p / 8 + 8) <<< (64 - s))
/-- k ≤ 128 bits from bit p -/
def bitsF (b : ByteArray) (p k : Nat) : F := ⟨bits b p (min k 64), bits b (p + 64) (k - 64)⟩
def bit (b : ByteArray) (i : Nat) : Bool := (by8 b (i / 8)).toNat.testBit (i % 8)
def ob (f : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0 | n + 1 => ob f i n + 2 ^ n * (f (i + n)).toNat
/-- n bits from bit p as bytes, zero filled -/
def slice (b : ByteArray) (p n : Nat) : ByteArray := ⟨.ofFn (n := (n + 7) / 8) fun i => .ofNat (ob (fun j => j < n && bit b (p + j)) (8 * i) 8)⟩
/-- bit writer: full bytes, then n < 8 bits in acc -/
structure BW where (b : ByteArray := .empty) (acc : UInt64 := 0) (n : Nat := 0)
def BW.put32 (w : BW) (x : UInt64) (k : Nat) : BW := let a := w.acc ||| low k x <<< w.n.toUInt64; let m := (w.n + k) / 8
  ⟨m.fold (fun i _ o => o.push (a >>> (8 * i).toUInt64).toUInt8) w.b, a >>> (8 * m).toUInt64, (w.n + k) % 8⟩
/-- k ≤ 64 -/
def BW.put (w : BW) (x : UInt64) (k : Nat) : BW := if k ≤ 32 then w.put32 x k else (w.put32 x 32).put32 (x >>> 32) (k - 32)
def BW.putF (w : BW) (x : F) (k : Nat) : BW := (w.put x.lo (min k 64)).put x.hi (k - 64)
def BW.bytes (w : BW) : ByteArray := if w.n = 0 then w.b else w.b.push w.acc.toUInt8
/-- symbols of L bits, packed -/
def pack (a : Array UInt64) (L : Nat) : ByteArray := (a.foldl (·.put · L) ({} : BW)).bytes
/-- f 0, .., f (n-1) in parallel, in pieces of c -/
def parMap {α} (n c : Nat) (f : Nat → α) : Array α :=
  ((Array.range ((n + c - 1) / c)).map fun j => Task.spawn fun _ => (Array.range (min c (n - j * c))).map fun i => f (j * c + i)).flatMap (·.get)
end TerminalVerifier
