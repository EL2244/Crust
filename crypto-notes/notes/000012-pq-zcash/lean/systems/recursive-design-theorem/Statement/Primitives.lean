import Words.Machine
/-! Words, BLAKE3's compression over any cipher, tagged hashing, Keccak, the constants. -/
namespace ReadStatement
abbrev U := UInt64
abbrev Str := List UInt8
/-- 32 bytes: four little-endian limbs. -/
structure W where (a b c d : U) deriving DecidableEq, Inhabited
def W.l (x : W) : List U := [x.a, x.b, x.c, x.d]
def w4 (l : List U) (o : Nat) : W := ⟨l.getD o 0, l.getD (o + 1) 0, l.getD (o + 2) 0, l.getD (o + 3) 0⟩
def W.xor (x y : W) : W := w4 (.zipWith (· ^^^ ·) x.l y.l) 0
def num (a : Nat) (b c d := 0) : W := ⟨.ofNat a, .ofNat b, .ofNat c, .ofNat d⟩
instance : OfNat W 0 := ⟨num 0⟩
def val (s : Str) : Nat := s.foldr (fun b n => b.toNat + 256 * n) 0
def limbs (s : Str) : List U := (List.range ((s.length + 7) / 8)).map fun i => .ofNat (val ((s.drop (8 * i)).take 8))
def W.bytes (x : W) : Str := x.l.flatMap fun v => (List.range 8).map fun i => (v >>> .ofNat (8 * i)).toUInt8
abbrev Blk := W × W
/-- Counter, length + 2^32 flags, chaining value, block. A cipher: by block, a map of states. -/
structure Call where (t lf : U) (k p q : W) deriving DecidableEq
abbrev Cf := Call → Blk
def IV : W := ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩
def Call.st (u : Call) : Blk := (u.k, ⟨IV.a, IV.b, u.t, u.lf⟩)
def cmp (E : Blk → Blk → Blk) : Cf := fun u => let y := E (u.p, u.q) u.st; (y.1.xor y.2, y.2.xor u.k)
def un (x : Blk) : Array UInt32 := ((x.1.l ++ x.2.l).flatMap fun v : U => [v.toUInt32, (v >>> (32 : U)).toUInt32]).toArray
def mix (v : Array UInt32) (a b c d : Nat) (x r s : UInt32) : Array UInt32 := let ro := fun (x k : UInt32) => x >>> k ||| x <<< (32 - k)
  let A := v[a]! + v[b]! + x; let D := ro (v[d]! ^^^ A) r; let C := v[c]! + D
  (((v.set! a A).set! b (ro (v[b]! ^^^ C) s)).set! c C).set! d D
/-- The seven rounds. -/
def rounds (m s : Blk) : Blk := let v := (7).repeat (fun (v, m) => ((List.range 8).foldl (fun v i => let r := i % 4; let q := i / 4
      let g := fun v => mix v r (4 + (r + q) % 4) (8 + (r + 2 * q) % 4) (12 + (r + 3 * q) % 4)
      g (g v m[2 * i]! 16 12) m[2 * i + 1]! 8 7) v, #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map (m[·]!))) (un s, un m)
  let l := (List.range 8).map fun i => v.1[2 * i]!.toUInt64 ||| v.1[2 * i + 1]!.toUInt64 <<< (32 : U); (w4 l 0, w4 l 4)
def real : Cf := cmp rounds
/-- The calls of chunk t of n bytes from state k: flags f on the first block, g on all, e on the last; the last call's low half. -/
def chunk (c : Cf) (g : Nat) (e := 10) (t : U := 0) : Nat → Nat → Nat → W → List U → List Call × W
  | 0, n, f, k, l => let u : Call := ⟨t, .ofNat (n + 2 ^ 32 * (f + g + e)), k, w4 l 0, w4 l 4⟩; ([u], (c u).1)
  | j + 1, n, f, k, l => let u : Call := ⟨t, .ofNat (64 + 2 ^ 32 * (f + g)), k, w4 l 0, w4 l 4⟩
    let y := chunk c g e t j (n - 64) 0 (c u).1 (l.drop 8); (u :: y.1, y.2)
def b3 (g : Nat) (k : W) (s : Str) (e := 10) (t := 0) : W := (chunk real g e (.ofNat t) ((s.length - 1) / 64) s.length 1 k (limbs s)).2
/-- BLAKE3 of b: the node over chunks t .. t + 2^h - 1; r = 8 at the root. -/
def long (b : ByteArray) : Nat → Nat → Nat → W
  | 0, t, r => b3 0 IV (b.extract (1024 * t) (1024 * t + 1024)).toList (2 + r) t
  | h + 1, t, r => if b.size ≤ 1024 * (t + 2 ^ h) then long b h t r else
    (real ⟨0, .ofNat (64 + 2 ^ 32 * (4 + r)), IV, long b h t 0, long b h (t + 2 ^ h) 0⟩).1
/-- The key of files: BLAKE2b-256 of RFC 7693 with the personal string "pqreg", of their digests; files up to 64 bytes stand in clear. -/
def keyOf (fl : List ByteArray) : W :=
  w4 (Words.blake2bU 32 0x6765727170 0 (fl.flatMap fun b => if b.size ≤ 64 then b.toList else (long b 54 0 8).bytes)) 0
def dk (s : String) (m : Str := []) : W := b3 64 (b3 32 IV s.toUTF8.toList) m
/-- The verifiers' constants: context of the proof keys, two pad keys, 1,024 class words. -/
def lits : ByteArray := let s := "pq shielded test"; ⟨((b3 32 IV (s ++ " proof keys").toUTF8.toList :: dk (s ++ "fp") :: dk (s ++ "fc") ::
  (List.range 1024).map fun i => dk (s ++ " proof class") ((num i).bytes.take 8)).flatMap W.bytes).toArray⟩
/-- KECCAK-p[1600, n] of FIPS 202 on the lanes l: n = 24 for SHAKE, 12 for TurboSHAKE. -/
def kec (n : Nat) (l : List U) : List U := Words.keccakU n l
end ReadStatement
