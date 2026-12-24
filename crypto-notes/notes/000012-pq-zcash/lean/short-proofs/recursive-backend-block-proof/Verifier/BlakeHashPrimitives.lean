import Verifier.ByteWordBasics
import Words.Blake2b
/-! G = BLAKE2b-512 on one block of 128 bytes, with a fixed personal string; its trees; the BLAKE3 compression. -/
namespace TerminalVerifier
structure W64 where (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : UInt64) deriving Inhabited
structure W32 where (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : UInt32)
def W64.all (s : W64) : Vector (BitVec 64) 16 := #v[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10, s.a11, s.a12, s.a13, s.a14, s.a15].map (·.toBitVec)
/-- the 8 output words are a0..a7 -/
def g2 (m : W64) : W64 := let p := "pq/terminal/G".toUTF8; let y := Words.blake2bBlock (u64 p 0).toBitVec (u64 p 8).toBitVec m.all
  ⟨⟨y[0]⟩, ⟨y[1]⟩, ⟨y[2]⟩, ⟨y[3]⟩, ⟨y[4]⟩, ⟨y[5]⟩, ⟨y[6]⟩, ⟨y[7]⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-! The same function on machine words, for compiled code. -/
namespace Fast
@[inline] def r64 (x r : UInt64) : UInt64 := x >>> r ||| x <<< (64 - r)
@[inline] def q64 {β} (a b c d x y : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → β) : β :=
  let a := a + b + x; let d := r64 (d ^^^ a) 32; let c := c + d; let b := r64 (b ^^^ c) 24
  let a := a + b + y; let d := r64 (d ^^^ a) 16; let c := c + d; k a (r64 (b ^^^ c) 63) c d
def rd64 (v : W64) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt64) : W64 :=
  q64 v.a0 v.a4 v.a8 v.a12 m0 m1 fun a0 a4 a8 a12 =>
  q64 v.a1 v.a5 v.a9 v.a13 m2 m3 fun a1 a5 a9 a13 =>
  q64 v.a2 v.a6 v.a10 v.a14 m4 m5 fun a2 a6 a10 a14 =>
  q64 v.a3 v.a7 v.a11 v.a15 m6 m7 fun a3 a7 a11 a15 =>
  q64 a0 a5 a10 a15 m8 m9 fun a0 a5 a10 a15 =>
  q64 a1 a6 a11 a12 m10 m11 fun a1 a6 a11 a12 =>
  q64 a2 a7 a8 a13 m12 m13 fun a2 a7 a8 a13 =>
  q64 a3 a4 a9 a14 m14 m15 fun a3 a4 a9 a14 =>
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
def iv2 : W64 := let p := "pq/terminal/G".toUTF8
  ⟨0x6a09e667f3bcc908 ^^^ 0x01010040, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
   0x1f83d9abfb41bd6b ^^^ u64 p 0, 0x5be0cd19137e2179 ^^^ u64 p 8, 0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1 ^^^ 128, 0x9b05688c2b3e6c1f, ~~~ 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩
def g2 (m : @& W64) : W64 := let v := iv2
  let v := rd64 v m.a0 m.a1 m.a2 m.a3 m.a4 m.a5 m.a6 m.a7 m.a8 m.a9 m.a10 m.a11 m.a12 m.a13 m.a14 m.a15
  let v := rd64 v m.a14 m.a10 m.a4 m.a8 m.a9 m.a15 m.a13 m.a6 m.a1 m.a12 m.a0 m.a2 m.a11 m.a7 m.a5 m.a3
  let v := rd64 v m.a11 m.a8 m.a12 m.a0 m.a5 m.a2 m.a15 m.a13 m.a10 m.a14 m.a3 m.a6 m.a7 m.a1 m.a9 m.a4
  let v := rd64 v m.a7 m.a9 m.a3 m.a1 m.a13 m.a12 m.a11 m.a14 m.a2 m.a6 m.a5 m.a10 m.a4 m.a0 m.a15 m.a8
  let v := rd64 v m.a9 m.a0 m.a5 m.a7 m.a2 m.a4 m.a10 m.a15 m.a14 m.a1 m.a11 m.a12 m.a6 m.a8 m.a3 m.a13
  let v := rd64 v m.a2 m.a12 m.a6 m.a10 m.a0 m.a11 m.a8 m.a3 m.a4 m.a13 m.a7 m.a5 m.a15 m.a14 m.a1 m.a9
  let v := rd64 v m.a12 m.a5 m.a1 m.a15 m.a14 m.a13 m.a4 m.a10 m.a0 m.a7 m.a6 m.a3 m.a9 m.a2 m.a8 m.a11
  let v := rd64 v m.a13 m.a11 m.a7 m.a14 m.a12 m.a1 m.a3 m.a9 m.a5 m.a0 m.a15 m.a4 m.a8 m.a6 m.a2 m.a10
  let v := rd64 v m.a6 m.a15 m.a14 m.a9 m.a11 m.a3 m.a0 m.a8 m.a12 m.a2 m.a13 m.a7 m.a1 m.a4 m.a10 m.a5
  let v := rd64 v m.a10 m.a2 m.a8 m.a4 m.a7 m.a6 m.a1 m.a5 m.a15 m.a11 m.a9 m.a14 m.a3 m.a12 m.a13 m.a0
  let v := rd64 v m.a0 m.a1 m.a2 m.a3 m.a4 m.a5 m.a6 m.a7 m.a8 m.a9 m.a10 m.a11 m.a12 m.a13 m.a14 m.a15
  let v := rd64 v m.a14 m.a10 m.a4 m.a8 m.a9 m.a15 m.a13 m.a6 m.a1 m.a12 m.a0 m.a2 m.a11 m.a7 m.a5 m.a3
  ⟨v.a0 ^^^ v.a8 ^^^ iv2.a0, v.a1 ^^^ v.a9 ^^^ iv2.a1, v.a2 ^^^ v.a10 ^^^ iv2.a2, v.a3 ^^^ v.a11 ^^^ iv2.a3, v.a4 ^^^ v.a12 ^^^ iv2.a4, v.a5 ^^^ v.a13 ^^^ iv2.a5, v.a6 ^^^ v.a14 ^^^ iv2.a6, v.a7 ^^^ v.a15 ^^^ iv2.a7, 0, 0, 0, 0, 0, 0, 0, 0⟩
section
open Standards Standards.Rfc7693 Agree.Blake2b
attribute [local instance] BLAKE2b
section
variable (rd : W64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
  UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → W64)
/-- The text of `g2` over any round function and initial state, so that no kernel unfolds the rounds. -/
def shape (iv2 m : W64) : W64 := let v := iv2
  let v := rd v m.a0 m.a1 m.a2 m.a3 m.a4 m.a5 m.a6 m.a7 m.a8 m.a9 m.a10 m.a11 m.a12 m.a13 m.a14 m.a15
  let v := rd v m.a14 m.a10 m.a4 m.a8 m.a9 m.a15 m.a13 m.a6 m.a1 m.a12 m.a0 m.a2 m.a11 m.a7 m.a5 m.a3
  let v := rd v m.a11 m.a8 m.a12 m.a0 m.a5 m.a2 m.a15 m.a13 m.a10 m.a14 m.a3 m.a6 m.a7 m.a1 m.a9 m.a4
  let v := rd v m.a7 m.a9 m.a3 m.a1 m.a13 m.a12 m.a11 m.a14 m.a2 m.a6 m.a5 m.a10 m.a4 m.a0 m.a15 m.a8
  let v := rd v m.a9 m.a0 m.a5 m.a7 m.a2 m.a4 m.a10 m.a15 m.a14 m.a1 m.a11 m.a12 m.a6 m.a8 m.a3 m.a13
  let v := rd v m.a2 m.a12 m.a6 m.a10 m.a0 m.a11 m.a8 m.a3 m.a4 m.a13 m.a7 m.a5 m.a15 m.a14 m.a1 m.a9
  let v := rd v m.a12 m.a5 m.a1 m.a15 m.a14 m.a13 m.a4 m.a10 m.a0 m.a7 m.a6 m.a3 m.a9 m.a2 m.a8 m.a11
  let v := rd v m.a13 m.a11 m.a7 m.a14 m.a12 m.a1 m.a3 m.a9 m.a5 m.a0 m.a15 m.a4 m.a8 m.a6 m.a2 m.a10
  let v := rd v m.a6 m.a15 m.a14 m.a9 m.a11 m.a3 m.a0 m.a8 m.a12 m.a2 m.a13 m.a7 m.a1 m.a4 m.a10 m.a5
  let v := rd v m.a10 m.a2 m.a8 m.a4 m.a7 m.a6 m.a1 m.a5 m.a15 m.a11 m.a9 m.a14 m.a3 m.a12 m.a13 m.a0
  let v := rd v m.a0 m.a1 m.a2 m.a3 m.a4 m.a5 m.a6 m.a7 m.a8 m.a9 m.a10 m.a11 m.a12 m.a13 m.a14 m.a15
  let v := rd v m.a14 m.a10 m.a4 m.a8 m.a9 m.a15 m.a13 m.a6 m.a1 m.a12 m.a0 m.a2 m.a11 m.a7 m.a5 m.a3
  ⟨v.a0 ^^^ v.a8 ^^^ iv2.a0, v.a1 ^^^ v.a9 ^^^ iv2.a1, v.a2 ^^^ v.a10 ^^^ iv2.a2, v.a3 ^^^ v.a11 ^^^ iv2.a3, v.a4 ^^^ v.a12 ^^^ iv2.a4, v.a5 ^^^ v.a13 ^^^ iv2.a5, v.a6 ^^^ v.a14 ^^^ iv2.a6, v.a7 ^^^ v.a15 ^^^ iv2.a7, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem shape_eq (h : ∀ v x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15,
      W64.all (rd v x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) = mixing (W64.all v)
        (#v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15].map (·.toBitVec)))
    (iv m : W64) {p} (s : start p 128 true = W64.all iv ∧ p = first 8 (W64.all iv)) :
    first 8 (W64.all (shape rd iv m)) = Rfc7693.F p (W64.all m) 128 true := by
  rw [F_rounds, s.1, W64.all.eq_1 m, twelve W64.all rd h, s.2, shape]
  dsimp only
  generalize rd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = v
  ext1 i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [W64.all]; ac_rfl
  | i + 8 => omega
end
theorem g2_eq (m : W64) : first 8 (W64.all (g2 m)) = Rfc7693.F (personal 64 (u64 "pq/terminal/G".toUTF8 0).toBitVec
    (u64 "pq/terminal/G".toUTF8 8).toBitVec) (W64.all m) 128 true := by
  have q {β : Type} (a b c d x y) (k : UInt64 → UInt64 → UInt64 → UInt64 → β) : q64 a b c d x y k =
    k (mixU a b c d x y).1 (mixU a b c d x y).2.1 (mixU a b c d x y).2.2.1 (mixU a b c d x y).2.2.2 := rfl
  rw [show g2 = shape rd64 iv2 from rfl]
  exact shape_eq rd64 (fun v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    simp only [W64.all, rd64, q, mixU_eq, Vector.map_mk, List.map_toArray, List.map, mixing_eq]) iv2 m (by decide +kernel)
end
end Fast
@[csimp] theorem g2_eq_fast : @g2 = @Fast.g2 := funext fun m => by
  rw [g2, Words.blake2bBlock, Words.blake2bInit_eq]
  erw [← Fast.g2_eq m]
  simp only [W64.all, Standards.getElem_first, Vector.map_mk, List.map_toArray, List.map]
  rfl
structure D4 where (a b c d : UInt64 := 0) deriving DecidableEq, Inhabited
def D4.rd (p : ByteArray) (j : Nat) : D4 := ⟨u64 p j, u64 p (j + 8), u64 p (j + 16), u64 p (j + 24)⟩
def D4.bytes (o : D4) : ByteArray := p64 (p64 (p64 (p64 .empty o.a) o.b) o.c) o.d
/-- 88 bytes -/
structure Dat where (l r : D4 := {}) (x y z : UInt64 := 0) deriving DecidableEq
def Dat.rd (p : ByteArray) (j : Nat) : Dat := ⟨.rd p j, .rd p (j + 32), u64 p (j + 64), u64 p (j + 72), u64 p (j + 80)⟩
/-- a point: tag 8 | cv 32 | data 88 -/
structure In where (tag : UInt64) (cv : D4) (dat : Dat) deriving DecidableEq
/-- kind | tree << 4, height, output number, ground bits, part y, index -/
def tgNode (y k h j g i : Nat) : UInt64 := (k % 256 + 256 * (h % 256 + 256 * (j % 256 + 256 * (g % 64 + 64 * (y % 4 + 4 * (i % 4294967296)))))).toUInt64
/-- coins of a point: bytes 48-63 of output 0, then eight outputs at a time, word-major -/
structure Co where (pad : UInt64) (one : Vector UInt8 16) (more : Fin 131070 → Vector UInt8 512)
/-- all outputs of a point -/
structure Cell where (d : D4) (test : UInt64) (co : Co)
def In.out (z : In) (j : Nat) : W64 := g2 ⟨z.tag ||| ((j % 256) <<< 16 + (j / 256 % 256) <<< 8 + (j / 65536) <<< 4).toUInt64, z.cv.a, z.cv.b, z.cv.c, z.cv.d,
  z.dat.l.a, z.dat.l.b, z.dat.l.c, z.dat.l.d, z.dat.r.a, z.dat.r.b, z.dat.r.c, z.dat.r.d, z.dat.x, z.dat.y, z.dat.z⟩
/-- G.  `more` is read for kinds 2 (outputs 1..) and 11 (outputs 0.., nothing else) only -/
def real (z : In) : Cell := let o := z.out 0; let b := p64 (p64 .empty o.a6) o.a7
  ⟨⟨o.a0, o.a1, o.a2, o.a3⟩, o.a4, o.a5, .ofFn (b[·.1]!), fun h => let o := (Array.range 8).map fun i => z.out (8 * h + i + if z.tag % 256 = 11 then 0 else 1)
    let b := [W64.a0, W64.a1, W64.a2, W64.a3, W64.a4, W64.a5, W64.a6, W64.a7].foldl (fun b g => o.foldl (fun b x => p64 b (g x)) b) .empty; .ofFn (b[·.1]!)⟩
@[inline] def r32 (x r : UInt32) : UInt32 := x >>> r ||| x <<< (32 - r)
@[inline] def q32 {β} (a b c d x y : UInt32) (k : UInt32 → UInt32 → UInt32 → UInt32 → β) : β :=
  let a := a + b + x; let d := r32 (d ^^^ a) 16; let c := c + d; let b := r32 (b ^^^ c) 12
  let a := a + b + y; let d := r32 (d ^^^ a) 8; let c := c + d; k a (r32 (b ^^^ c) 7) c d
def rd32 (v : W32) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32) : W32 :=
  q32 v.a0 v.a4 v.a8 v.a12 m0 m1 fun a0 a4 a8 a12 =>
  q32 v.a1 v.a5 v.a9 v.a13 m2 m3 fun a1 a5 a9 a13 =>
  q32 v.a2 v.a6 v.a10 v.a14 m4 m5 fun a2 a6 a10 a14 =>
  q32 v.a3 v.a7 v.a11 v.a15 m6 m7 fun a3 a7 a11 a15 =>
  q32 a0 a5 a10 a15 m8 m9 fun a0 a5 a10 a15 =>
  q32 a1 a6 a11 a12 m10 m11 fun a1 a6 a11 a12 =>
  q32 a2 a7 a8 a13 m12 m13 fun a2 a7 a8 a13 =>
  q32 a3 a4 a9 a14 m14 m15 fun a3 a4 a9 a14 =>
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
def iv3 : ByteArray := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19].foldl p32 .empty
/-- BLAKE3 compression: cv 32 bytes, block 64 (zero filled); 64 output bytes -/
def b3c (cv p : ByteArray) (t : UInt64) (len fl : UInt32) : ByteArray := let c := fun i => (u32 cv (4 * i)).toUInt32; let e := fun i => (u32 p (4 * i)).toUInt32
  let m : W32 := ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15⟩
  let v : W32 := ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, t.toUInt32, (t >>> 32).toUInt32, len, fl⟩
  let v := rd32 v m.a0 m.a1 m.a2 m.a3 m.a4 m.a5 m.a6 m.a7 m.a8 m.a9 m.a10 m.a11 m.a12 m.a13 m.a14 m.a15
  let v := rd32 v m.a2 m.a6 m.a3 m.a10 m.a7 m.a0 m.a4 m.a13 m.a1 m.a11 m.a12 m.a5 m.a9 m.a14 m.a15 m.a8
  let v := rd32 v m.a3 m.a4 m.a10 m.a12 m.a13 m.a2 m.a7 m.a14 m.a6 m.a5 m.a9 m.a0 m.a11 m.a15 m.a8 m.a1
  let v := rd32 v m.a10 m.a7 m.a12 m.a9 m.a14 m.a3 m.a13 m.a15 m.a4 m.a0 m.a11 m.a2 m.a5 m.a8 m.a1 m.a6
  let v := rd32 v m.a12 m.a13 m.a9 m.a11 m.a15 m.a10 m.a14 m.a8 m.a7 m.a2 m.a5 m.a3 m.a0 m.a1 m.a6 m.a4
  let v := rd32 v m.a9 m.a14 m.a11 m.a5 m.a8 m.a12 m.a15 m.a1 m.a13 m.a3 m.a0 m.a10 m.a2 m.a6 m.a4 m.a7
  let v := rd32 v m.a11 m.a15 m.a5 m.a0 m.a1 m.a9 m.a8 m.a6 m.a14 m.a10 m.a2 m.a12 m.a3 m.a4 m.a7 m.a13
  [v.a0 ^^^ v.a8, v.a1 ^^^ v.a9, v.a2 ^^^ v.a10, v.a3 ^^^ v.a11, v.a4 ^^^ v.a12, v.a5 ^^^ v.a13, v.a6 ^^^ v.a14, v.a7 ^^^ v.a15,
   v.a8 ^^^ c 0, v.a9 ^^^ c 1, v.a10 ^^^ c 2, v.a11 ^^^ c 3, v.a12 ^^^ c 4, v.a13 ^^^ c 5, v.a14 ^^^ c 6, v.a15 ^^^ c 7].foldl (fun b x => p32 b x.toUInt64) .empty
end TerminalVerifier
