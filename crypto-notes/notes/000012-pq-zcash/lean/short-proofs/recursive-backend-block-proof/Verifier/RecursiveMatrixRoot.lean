import Verifier.ImageParser
import Verifier.BinaryFieldArithmetic
/-! For the cycle's program (kind 4 in the loader): the verifier's evaluation of the registered circuits' matrices, and the root of the statement. E3 = k[y]/(y³ + y + 1), k = GF(2^64). -/
namespace TerminalVerifier
structure E3 where (a b c : UInt64 := 0) deriving Inhabited, DecidableEq
@[inline] def k64 (x y : UInt64) : UInt64 := cl64 x y fun l h => let t := h ^^^ h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63; l ^^^ t ^^^ t <<< 1 ^^^ t <<< 3 ^^^ t <<< 4
instance : Add E3 := ⟨fun x y => ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c⟩⟩
def E3.mul (x y : E3) : E3 := let a := k64 x.a y.a; let b := k64 x.b y.b; let c := k64 x.c y.c; let p := k64 (x.b ^^^ x.c) (y.b ^^^ y.c) ^^^ b ^^^ c
  ⟨a ^^^ p, k64 (x.a ^^^ x.b) (y.a ^^^ y.b) ^^^ a ^^^ b ^^^ p ^^^ c, k64 (x.a ^^^ x.c) (y.a ^^^ y.c) ^^^ a ^^^ b⟩
instance : Mul E3 := ⟨E3.mul⟩
def E3.my (x : E3) : E3 := ⟨x.c, x.a ^^^ x.c, x.b⟩
@[inline] def sum3 (n : Nat) (f : Nat → E3) : E3 := n.fold (fun i _ s => s + f i) {}
def eq3 (x : Array E3) (o n : Nat) : Array E3 := n.fold (fun b _ t => let u := t.map (· * x[o + b]!); t.zipWith (· + ·) u ++ u) #[⟨1, 0, 0⟩]
/-- literals and copies -/
def unpack : R ByteArray := do
  let n ← .vi; R.bad (n ≥ 2 ^ 26) "packed length"; let mut o := ByteArray.emptyWithCapacity n
  for _ in [0:n + 1] do
    let l ← .vi; R.bad (o.size + l > n) "literal"; o := o ++ (← .raw l)
    if o.size = n ∧ (← .done) then return o
    let l ← .vi; let d ← .vi; R.bad (l = 0 ∨ o.size + l > n ∨ d = 0 ∨ d > o.size) "copy"
    o := l.fold (fun _ _ o => o.push o[o.size - d]!) o
  throw "program: packing"
/-- fo: forms over a tile of 4 blocks, with lg copies; gr: (slot, ids, tiles (number, pieces (row, form))); ib = 0: the one-value form, um = coordinates, 1, .., groups, id bits, block bits, root rule -/
structure Cy where
  (G ib : Nat) (um : Array Nat) (gs : List Nat) (xe : Array F) (cf : Array E3) (fo : Array (Array Nat × Nat)) (gr : Array (Nat × Nat × Array (Nat × Array (Nat × Nat)))) (tag : ByteArray)
namespace Cy
variable (c : Cy)
def slots : List Nat := (List.range 1024).filter fun i => c.um[i / 32]!.testBit (i % 32)
def nt : Nat := if c.ib = 0 then 1 else c.slots.length
def na : Nat := if c.ib = 0 then c.um[0]! + 1 else 40 + c.ib
/-- bit lengths of the exports -/
def sg : List Nat := if c.G = 0 then (List.range ((3 * c.na + 1) / 2)).map fun g => if 2 * g + 1 < 3 * c.na then 128 else 64 else c.gs.map (132 + · - c.G)
def load (tag net : ByteArray) : R Cy := do
  let G ← .vi; let ib ← .vi; let u ← .raw 128; let um := (Array.range 32).map fun i => (u32 u (4 * i)).toNat; let n := ib = 0; let IB := um[15]!; let NB := um[16]!
  let gs := if n then ((u.extract 40 60).toList.takeWhile (· ≠ 0)).map (·.toNat - 48) else [5, 5, 4, 5, 5, 5, 5]; let W := if n then 46 else 42
  R.bad (G ≠ 0 ∧ G ≠ 18 ∨ u64 tag 24 ≠ u64 net 0 ∨ (um.extract (if n then 18 else 2 ^ ib)).any (· ≠ 0) ∨ if n then um[0]! > 75 ∨ um[1]! ≠ 1 ∨ um[17]! ∉ [0, 1] ∨ gs.sum ≠ um[0]! ∨
    gs.any (fun k => k < 3 ∨ 6 < k) ∨ IB < 3 ∨ IB > 6 ∨ NB < 12 ∨ NB > 17 ∨ 2 * NB + 15 + IB > um[0]! else ib < 3 ∨ ib > 5 ∨ um[0]! ≠ 63) "matrix head"
  let xe := (GF.init 128).pows (← .at 16 u128) 65; R.bad (xe[64]! ≠ xe[4]! ^^^ xe[3]! ^^^ xe[1]! ^^^ xe[0]!) "root of k"
  let go : R Cy := do
    let cf := #[⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 0⟩] ++ (← .rep (← .vi) (.at 24 fun b p => (⟨u64 b p, u64 b (p + 8), u64 b (p + 16)⟩ : E3)))
    let fo ← .rep (← .vi) do
      let f ← R.rep (← .vi) do let x ← .vi; R.bad (x / (4 * W) ≥ cf.size ∨ x / (4 * W) = 3 ∧ x % W > W - 3) "form"; pure x
      if n then pure (f, (← .vi) % 8) else pure (f, 0)
    let gr ← .rep (← .vi) do
      let q ← .vi; let m ← .vi; let m ← if n then do pure (m ||| (← .vi) <<< 32) else pure m
      let k := q / 32 % 8; let l := q / 256 % 2 * k
      R.bad (m % 2 = 1 ∨ if n then m ≥ 2 ^ 2 ^ IB ∨ q / 512 ≥ 2 ^ (NB - 12 - k) else q > 31 ∨ (List.range 32).any fun i => m.testBit i && !um[i]!.testBit q) "group"
      let mut y : Int := 0; let mut t := 0; let mut o := #[]; let tm := 2 ^ (if n then NB - 2 - l else 10); let ym := if n then min 16384 (2 ^ (NB + 2 - k)) else 16384
      for _ in [0:← .vi] do
        t := t + (← .vi); R.bad (t ≥ tm) "tile"; let mut s := #[]
        for _ in [0:← .vi] do
          y := y + zz (← .vi); let f ← .vi; R.bad (y < 0 ∨ y.toNat ≥ ym ∨ f ≥ fo.size ∨ fo[f]!.2 ≠ l) "piece"; s := s.push (y.toNat, f)
        o := o.push (t, s)
      pure (q, m, o)
    R.bad (!(← .done) ∨ n ∧ gr.all (·.1 / 32 % 8 ≠ 0)) "tail"; return ⟨G, ib, um, gs, xe, cf, fo, gr, tag⟩
  if n then ofExcept (go.on (← unpack)) else go
end Cy
def SCH : Array (Array Nat) := (6).fold (fun _ _ a => a.push (#[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map (a.back![·]!))) #[.range 16]
def GI : Array (Array Nat) := #[#[0,4,8,12], #[1,5,9,13], #[2,6,10,14], #[3,7,11,15], #[0,5,10,15], #[1,6,11,12], #[2,7,8,13], #[3,4,9,14]]
/-- the six matrices of the two block circuits: Σ e(row) col(entry); N = weight of bit i of word j at 256 i + j -/
def blocks (e N : Array E3) : Array E3 := Id.run do
  let cl := fun j i => if j < 200 then N[256 * i + j]! else {}; let w := fun q (n : Nat) => (Array.range n).map fun i => cl (q / 2) (q % 2 * 32 + i)
  let xr := fun a b : Array E3 => a.zipWith (· + ·) b; let ror := fun (a : Array E3) n => a.extract n ++ a.extract 0 n; let z : Array E3 := .replicate 64 {}
  let ini := (Array.range 16).map fun i => (w (if i < 8 then 352 + i else 320 + i) 32).mapIdx fun b x =>
    if i / 4 = 2 then (if (u32 iv3 (4 * (i - 8))).toNat.testBit b then cl 167 56 else {}) else if i > 13 ∧ b > 7 then {} else x
  let put := fun (t : Array E3) q (a b c : Array E3) => [a, b, c].zipIdx.foldl (fun t (a, k) =>
    t.modify k (· + sum3 (min a.size (min b.size c.size)) fun i => e[256 * (q % 2 * 32 + i) + q / 2]! * a[i]!)) t
  let ad := fun t q s y o => let c := xr (xr s y) o; put t q ((xr o y).set! 31 {}) ((xr o s).set! 31 {}) ((xr c (ror c 1)).set! 31 c[0]!)
  let zq := fun q => if q < 312 then q else q - (q - 312) / 6
  let mut t : Array E3 := .replicate 6 {}; let mut v := ini
  for u in [0:112] do
    let q := 3 * u; let g := q / 6 % 8; let h := u % 2; let I := GI[g]!; let a := v[I[0]!]!; let b := v[I[1]!]!
    let m := w (336 + SCH[q / 48]![2 * g + h]!) 32; let j := w (zq q) 32; let o := w (zq (q + 1)) 32
    t := ad (put t q (xr a m) (xr b m) (xr j m)) (q + 1) (xr (xr a b) m) ((ror j 31).set! 0 {}) o
    let d := ror (xr v[I[3]!]! o) (16 - 8 * h); let p := if q > 311 ∧ h = 1 then xr (w (360 + I[2]!) 32) (w (zq (268 + 6 * I[2]!)) 32) else w (zq (q + 2)) 32
    t := ad t (q + 2) v[I[2]!]! d p; v := (((v.set! I[0]! o).set! I[1]! (ror (xr b p) (12 - 5 * h))).set! I[2]! p).set! I[3]! d
  for j in [0:12] do t := put t (336 + 2 * j) (.replicate 64 (cl 167 (57 + j / 2))) (xr (w (360 + j % 4 * 2) 64) (w (if j < 4 then 352 + 2 * j else 328 + 2 * j) 64)) z
  for i in [0:8] do t := put (put t (360 + i) z z (xr (w (368 + i) 32) (xr v[i]! v[i + 8]!))) (374 + i) (.replicate 32 (cl 167 63)) (xr (xr (w (360 + i) 32) (w (352 + i) 32)) v[8 + i]!) z
  let x := w 376 64; let y := w 378 64; let c := w 380 64; let o := w 382 64
  t := put (put (put t 368 (xr x c) (xr y c) (xr c ((c.extract 1).push o[0]!))) 370 z z ((o.set! 0 {}).modify 1 (· + c[0]!))) 372 x y (w 384 64)
  v := ini; let sm := fun (t : Array E3) k i (a : Array E3) => t.modify k (· + sum3 a.size fun b => e[(i + b) % 64 * 256 + (i + b) / 64]! * a[b]!)
  for h in [0:14] do for c in [0:4] do for j in [0:6] do
    let g := GI[h % 2 * 4 + c]!; let (t0, t1, r) := #[(0, 1, 0), (0, 4, 16), (2, 3, 12), (0, 1, 0), (0, 5, 8), (2, 3, 7)][j]!
    let y := if t1 < 4 then v[g[t1]!]! else w (336 + SCH[h / 2]![h % 2 * 8 + 2 * c + t1 - 4]!) 32
    let o := w (4 * (if 6 * h + j = 83 then 94 else 6 * h + j) + c) 32; let s := (ror o 31).set! 0 {}; let i := 1024 * h + 128 * j + 32 * c
    let a := xr v[g[t0]!]! s; t := sm (sm (sm t 4 i (xr y s)) 5 i (xr o s)) 3 i a; v := v.set! g[t0]! (xr a y)
    if r ≠ 0 then v := v.set! g[3 - t0]! (ror (xr v[g[3 - t0]!]! (xr a y)) r)
  for u in [0:12] do
    t := sm (sm t 3 (14336 + 64 * u) (.replicate 64 (cl 167 (57 + u / 2)))) 4 (14336 + 64 * u) (xr (w (360 + u % 4 * 2) 64) (w ((if u < 4 then 352 else 328) + 2 * u) 64))
  for u in [0:8] do t := sm (sm t 5 (15360 + 32 * u) (xr (w (368 + u) 32) (xr v[u]! v[u + 8]!))) 5 (15616 + 32 * u) (xr (w (380 + u) 32) (xr (w (352 + u) 32) v[u + 8]!))
  return t
namespace Cy
variable (c : Cy)
/-- values of the forms; u k = weights of 8 word, 2 block coordinates above k -/
def forms (W : Nat) (u : Nat → Array E3) : Array E3 := let d := (Array.range 8).map fun k => let u := u k; (Array.range (4 * W + 2)).map fun i => u.getD (i / W * 256 + i % W + 166) {}
  c.fo.map fun f => let d := d[f.2]!; f.1.foldl (fun s z => let i := z % (4 * W)
    s + if z / (4 * W) = 3 then d[i]! + (d[i + 1]! + d[i + 2]!.my).my else if z < 4 * W then d[i]! else d[i]! * c.cf[z / (4 * W)]!) {}
def grp (g : Nat) (e D B : Array E3) : E3 := c.gr[g]!.2.2.foldl (fun s r => s + B[r.1]! * r.2.foldl (fun s p => s + e[p.1]! * D[p.2]!) {}) {}
/-- the one value at r = row | block | word | slot | id; rows with 2^k copies are stored once -/
def nat (r : Array E3) : E3 := let NB := c.um[16]!; let NR := NB + 2; let b := r.extract NR; let x := b.extract NB (NB + 8); let es := eq3 b (NB + 8) (5 + c.um[15]!)
  let i : E3 := ⟨1, 0, 0⟩; let t := blocks (eq3 r 0 14) (eq3 (x ++ b) 0 14); let D := c.forms 46 fun k => eq3 (x ++ b.extract k) 0 10
  let a := parMap 8 1 fun k => let n := min 14 (NR - k); (eq3 r k n, eq3 r (k + n) (NR - k - n), eq3 b (k + 2) (NB - k - 2), k.fold (fun j _ u => u * (r[j]! + b[j]! + i)) i)
  (parMap c.gr.size 1 fun g => let q := c.gr[g]!.1; let k := q / 32 % 8; let l := q / 256 % 2 * k
    c.grp g a[k]!.1 D a[l]!.2.2.1 * (sum3 64 fun j => if c.gr[g]!.2.1.testBit j then es[32 * j + q % 32]! else {}) * a[k]!.2.1[q / 512]! * a[l]!.2.2.2).foldl (· + ·)
    ((b.extract 6 NB).foldl (fun z y => z * (y + i)) ((sum3 6 fun q => t[q]! * es[q]!) * a[0]!.2.1[0]!))
/-- T[id][slot] at x = 14 row, 8 word, 12 block coordinates -/
def vals (x : Array E3) : List E3 := if c.ib = 0 then [c.nat x] else
  let e := eq3 x 0 14; let t := (blocks e (eq3 x 14 14)).map (· * (eq3 x 28 6)[0]!); let B := eq3 x 24 10; let u := eq3 x 14 10; let D := c.forms 42 fun _ => u
  let o := parMap c.gr.size 1 fun g => c.grp g e D B
  c.slots.map fun i => if i < 32 then t[i]! else sum3 o.size fun g => if c.gr[g]!.1 = i % 32 ∧ c.gr[g]!.2.1.testBit (i / 32) then o[g]! else {}
def decides (s : Array F) : Bool := let h := fun i => if i % 2 = 0 then s[i / 2]!.lo else s[i / 2]!.hi
  let a := (Array.range c.na).map fun i => let i := if c.ib = 0 ∨ i < 14 ∨ 34 ≤ i then i else if i < 22 then i + 12 else i - 8; E3.mk (h (3 * i)) (h (3 * i + 1)) (h (3 * i + 2))
  a.back! = if c.ib = 0 then c.nat a else let e := eq3 a 34 (5 + c.ib); ((c.vals a).zip c.slots).foldl (fun s t => s + t.1 * e[t.2]!) {}
def H (t : UInt64) : ByteArray → ByteArray := let k := b3c iv3 (p64 (c.tag.extract 0 16) t ++ c.tag.extract 24 64) 0 64 1; fun m => (b3c k m 0 64 10).extract 0 32
def pair (h : ByteArray → ByteArray) : List ByteArray → List ByteArray
  | a :: b :: l => h (a ++ b) :: pair h l
  | l => l
def dup (a : Array ByteArray) : Bool := let a := (a.map hexB).qsort (· < ·); (a.zip (a.extract 1)).any fun e => e.1 = e.2
/-- words in the bundles from q, which end at y -/
def cells (s : ByteArray) (y : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, q => if y < q + 4 then (if q = y then some 0 else none) else let k := (u32 s q).toNat
    if k = 0 ∨ y < q + 4 + 32 * k then none else (cells s y f (q + 4 + 32 * k)).map (· + k)
def len (s : ByteArray) : Bool := (cells s s.size 4097 32).isSome
/-- anchor | bundles (u32 k, k words).  Under root rule 1 (ib = 0): four words D, f, g, cc a cell -/
def root (s : ByteArray) : Except String ByteArray := do
  let B := c.ib = 0 ∧ c.um[17]! = 1; let mut q := 32; let mut n := 0; let mut t := zeros 32; let mut v := t; let mut a := #[]; let mut w := #[t]
  let h1 := c.H 1031; let h2 := c.H 1034; let h3 := c.H 1050; let h4 := c.H 1051
  if !len s then throw "list"
  for _ in [0:4096] do
    if q = s.size then break
    let k := (u32 s q).toNat; if k % (if B then 4 else 2) ≠ 0 then throw "list"
    let x := fun i => s.extract (q + 4 + 32 * i) (q + 36 + 32 * i); let I := (Array.range (if B then k / 4 else 0)).map (4 * ·)
    let l := if B then I.flatMap fun i => #[x i, h3 (x (i + 2) ++ x (i + 3))] else (Array.range k).map x; let r := I.map fun i => h4 (x (i + 1) ++ x (i + 3))
    a := a ++ I.flatMap fun i => #[x i, x (i + 1)]; w := w ++ l ++ r; v := ((27).repeat (pair h1) l.toList).head!
    t := r.foldl (fun t p => h2 (t ++ p)) (h2 (t ++ v)); q := q + 4 + 32 * k; n := n + 1
  if n = 0 ∨ n > 4095 ∨ a.size > 8190 ∨ dup a ∨ dup w ∨ isZ (s.extract 0 32) then throw "list"
  return c.H 27 ((if n > 1 ∨ B then t else v) ++ s.extract 0 32)
/-- 1 | root | exports | e(T) -/
def pubs (l : ByteArray) (s : Array F) : Except String (Array F) := do
  let r ← c.root l; let o := #[1, u128 r 0, u128 r 16] ++ s
  if c.G = 0 then if c.decides s then return o else throw "decide"
  let x := (s.toList.zip c.sg).flatMap fun (p, n) => (List.range (n + c.G - 132)).map fun j => j.repeat (fun a => a * a) (E3.mk p.lo p.hi 0)
  return o ++ ((c.vals x.toArray).flatMap fun t => [t.a, t.b, t.c]).map fun a => (64).fold (fun i _ s => if a.toNat.testBit i then s ^^^ c.xe[i]! else s) 0
end Cy
end TerminalVerifier
