import Verifier.RecursiveMatrixRoot
/-! Programs of kinds 3 (k batches) and 4 (the recursive step), two of the six kinds of the terminal: loader with its tests, public words.
The function body also reads kind 1 (one batch), for the test program of Tests/ToyProgramRun.lean; image refuses that kind. -/
namespace TerminalVerifier
/-- form f = entries eo[f] .. eo[f+1] of (word ew, view ev, coefficient ec); product u = (A, B) of row pg; row g has the linear form rc;
pos w = 256 block + place (words from npub on); ct = 4 words a call; view = 128 images a view; kind 3 has npub = 1 and nl parity words 1..nl -/
structure Prog where
  (kind nb hw npub nl npad padTable kc la : Nat) (coef view : Array F) (eo ew ev ec A B pg rc pos : Array Nat) (ct : Array (Array UInt64)) (cy : Option Cy)
def Prog.nw (q : Prog) : Nat := 62 + q.hw
def Prog.ntv (q : Prog) : Nat := if q.la = 0 then 0 else 2 ^ (q.la - 6) + 4 * q.nl
@[irreducible] def free : Nat := 4294967296
set_option maxHeartbeats 900000 in
def body (f : Fm) (need : List F) (net : ByteArray) : R Prog := do
  let H := f.h; let cy := f.kind = 4; let kc := f.par.g.i "kc" 1; let nv := H 8; let nb := H 3
  let npad := f.par.ly[0]!.i "zk" * (61 + 3 * kc + ((f.par.g.v "ai" ++ f.par.g.v "ab").map (3 * · - 3)).sum)
  R.bad ((List.range 11).any (fun i => H (i + 1) ≥ 2 ^ 23) ∨ H 0 % 2 ^ 24 ≠ 0x42504b ∨ kc = 0 ∨ nb = 0 ∨ nv = 0 ∨ nv > 4095 ∨ H 9 = 0 ∨ H 4 = 0 ∨ H 2 > H 1 ∨ H 2 < 2 ∨ H 12 > 14 ∨
    if f.kind ≠ 3 then H 14 ≠ 0 ∨ kc ≠ 1 ∨ H 15 ≠ 1 else kc > min 16 (H 15) ∨ H 15 > 64 ∨ H 14 < 8 ∨ H 14 > 14 ∨ H 12 < 7 ∨ H 2 > 129 ∨ nv ≤ 2 ^ (H 14 - 6) + 4 * (H 2 - 1)) "head"
  let c4 ← .rep (H 10) (.rep 4 (.at 4 u32))
  R.bad (!c4.all fun c => c[0]! >>> 16 = (if cy then 40 else 1) ∧ c[0]! % 256 - 1 ≤ (if cy then 4 else 5) ∧ c.extract 1 = #[0x7170, 64, 27] ∨
    if cy then c[0]! ≤ 63 ∧ c[1]! = 0 ∧ c[2]! ≤ 64 ∧ c[3]! / 16 = 1 ∨ c = #[0, 0, 40, 75] else c = #[0, 0, 64, 10]) "counters"
  let coef ← .rep (H 9) (.at 16 u128)
  let view := (← .rep nv do let m ← R.at 16 u128; (Array.range 128).mapM fun i => if m.bit i then R.at 16 u128 else pure 0).flatten
  R.bad (view.extract 0 128 ≠ (Array.range 128).map F.pow2 ∨ coef[0]! ≠ 1 ∨ !need.all coef.contains) "constants"
  let st := fun (x : Nat) (p : Int) => if cy then p + zz x else if x % 2 = 1 then p + (x / 2 : Nat) else p - (x / 2 : Nat)
  let ix := fun (x : Nat) (p : Int) (n : Nat) => if !cy ∧ x = 0 then pure 0 else do R.bad (p < 0 ∨ p ≥ n) "index"; pure p.toNat
  let mut eo := #[0, 0]; let mut ew := #[]; let mut ev := #[]; let mut ec := #[]; let mut w := 0
  for _ in [1:H 4] do
    let mut q := w
    for j in [0:← .vi] do
      let x ← .vi; let v ← if x / 2 % 2 = 1 then .vi else pure 0
      let c ← if x % 2 = 1 then .vi else pure 0
      q := st (x / 4) q; let y ← ix (x / 4) q (H 1); R.bad (v ≥ nv ∨ c ≥ H 9 ∨ v ≠ 0 ∧ y < H 2) "entry"
      ew := ew.push y; ev := ev.push v; ec := ec.push c
      if j = 0 then w := q
    eo := eo.push ew.size
  let mut A := #[]; let mut B := #[]; let mut pg := #[]; let mut rc := #[]; let mut a := 0; let mut b := 0; let mut c := 0
  for g in [0:H 6] do
    let n ← .vi; let x ← .vi; c := st x c; rc := rc.push (← ix x c (H 4))
    for _ in [0:n] do
      let x ← .vi; let y ← .vi; a := st x a; b := st y b; A := A.push (← ix x a (H 4)); B := B.push (← ix y b (H 4)); pg := pg.push g
  R.bad (A.size ≠ H 7 ∨ ew.size ≠ H 5) "counts"
  if npad ≠ 0 then ew := ew.push (H 1); ev := ev.push 0; ec := ec.push 0; eo := eo.push ew.size; A := A.push (H 4); B := B.push 0; pg := pg.push 0
  let npub := if f.kind = 3 then 1 else H 2; let nw := H 1 + npad; let mut pos := Array.replicate nw (free); let mut ct := #[]; let mut s := 0
  for n in [0:nb] do
    let t ← .vi; R.bad (t ≥ H 10) "tag"; s := s + zz (← .vi); ct := ct.push c4[t]!
    for g in [0:10] do
      let y := s + (← if g < 6 then zz <$> .vi else pure (g - 6 : Nat))
      R.bad (y < npub ∨ y ≥ H 1 ∨ pos[y.toNat]! ≠ free) "call word"; pos := pos.set! y.toNat (256 * n + g)
  let y ← if cy then some <$> Cy.load (f.p.extract 96 160) net else do R.bad (!(← .done)) "tail"; pure none
  R.bad (y.any fun y => npub ≠ 3 + y.sg.length + 3 * y.nt * min y.G 1) "public words"
  let lv : Array Nat := (ew.zip ev).foldl (fun l e => if e.2 = 0 then l else l.modify e.1 (min e.2)) (.replicate nw nv)
  let u := (((Array.range nw).filter fun w => npub ≤ w ∧ pos[w]! = free).map fun w => lv[w]! <<< 24 + w).qsort (· < ·)
  pos := u.size.fold (fun n _ p => p.set! (u[n]! % 16777216) (256 * (n % nb) + 10 + n / nb)) pos
  R.bad (u.size > 200 * nb) "hints"
  return ⟨f.kind, nb, (u.size + nb - 1) / nb, npub, H 2 - 1, npad, H 1, kc, H 14, coef, view, eo, ew, ev, ec, A, B, pg, rc, pos, ct, y⟩
/-- net = words 1, 2 of the image; kind 3 opens the child's FD -/
def load (f : Fm) (net : ByteArray) : Except String Prog := do
  let k := [u128 f.p 64, u128 f.p 80]
  if f.kind = 4 then return ← (do let _ ← R.raw 160; body f k net).on f.p
  let fh := (8).fold (fun i _ h => b3c h (f.p.extract (96 + 64 * i) (min 592 (160 + 64 * i))) 0 (if i < 7 then 64 else 48) (if i = 0 then 1 else if i < 7 then 0 else 10)) iv3
  bad ([u128 fh 0, u128 fh 16] ≠ k ∨ u128 f.p 128 ≠ u128 net 0 ∨ f.h 117 + 3 ≠ f.h 12) "child"
  let t := b3c iv3 (f.p.extract 592 656) 0 64 1
  (body f (k ++ [u128 t 0, u128 t 16]) net).on (← (do let _ ← R.raw 656; unpack).on f.p)
/-- public words, and the program with list and table as its views 1..ntv; s = exports -/
def pubs (q : Prog) (l t : ByteArray) (s : Array F) : Except String (Prog × Array F) := do
  if let some c := q.cy then if t.size ≠ 0 then throw "table" else return (q, ← c.pubs l s)
  let n := l.size / 64; let z := fun b : ByteArray => (List.range (b.size / 32)).any fun i => isZ (b.extract (32 * i) (32 * i + 32)); let a := 2 ^ (q.la - 6)
  if n = 0 ∨ l.size % 64 ≠ 0 ∨ z l ∨ t.size = 0 ∨ t.size > 32 * 2 ^ q.la ∨ z t then throw "list or table"
  let v := q.view.mapIdx fun j x => let k := j / 128 - 1; let i := k / 2 * 128 + j % 128
    if j < 128 ∨ k ≥ q.ntv then x else if k < a then u128 t (32 * (if 32 * i < t.size then i else 0) + k % 2 * 16)
    else u128 l (64 * ((k - a) / 4 * 128 + j % 128) + (k - a) % 4 * 16)
  return ({ q with view := v }, #[1] ++ (Array.range q.nl).map fun j => F.ofNat (2 ^ min 128 (n - 128 * j) - 1))
end TerminalVerifier
