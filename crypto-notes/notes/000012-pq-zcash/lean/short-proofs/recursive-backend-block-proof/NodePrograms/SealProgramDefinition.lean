import TowerProofs.BinaryField
import LeafSpec.Blake3LeafSpec
import LayoutCheckers.GateBitRowChecker
/-! A program of the program layer (kind 4), what it says, and its checker, which implies the seal circuit. -/
namespace NodeLayerPrograms
open TowerField RowChecker CompiledCircuits Leaf LayoutChecks TowerProofs TowerProofs.Q
structure Pg where
  (np G ib : Nat)
  pre : Array Nat
  ct : Array (Array Nat)
  co : Array Q
  vw : Array (Array Q)
  fo : Array (List (Nat × Nat × Nat))
  ro : Array (List (Nat × Nat) × Nat)
  ca : Array (Array Nat)
  um : Array Nat
  xe : Q
section
variable (b : ByteArray)
def raw (n : Nat) : StateM Nat Nat := modifyGet fun p => (CompiledCircuits.le b p n, p + n)
def vi : StateM Nat Nat := do
  let mut x := 0
  for s in [0:6] do
    let y ← raw b 1
    x := x + (y % 128) <<< (7 * s)
    if y < 128 then break
  return x
def step (p x : Nat) : Nat := if x % 2 = 0 then p + x / 2 else if x / 2 < p then p - (x / 2 + 1) else 2 ^ 40
def rep {α} (n : Nat) (f : StateM Nat α) : StateM Nat (Array α) := (Array.range (min n 8388608)).mapM fun _ => f
/-- kind 4 (cy), or kind 3 after unpack: 0 names word or form 0, else a step -/
def body (cy : Bool) (H pre : Array Nat) : StateM Nat Pg := do
  let st := fun p x => if cy then step p x else if x = 0 then p else step p (x - 1); let ix := fun x p => if !cy && x = 0 then 0 else p
  let ct ← rep H[10]! (rep 4 (raw b 4)); let co ← rep H[9]! (of <$> raw b 16)
  let vw ← rep H[8]! do let m ← raw b 16; (Array.range 128).mapM fun i => if m.testBit i then of <$> raw b 16 else pure 0
  let mut fo := #[[]]; let mut w := 0
  for _ in [1:min H[4]! b.size] do
    let mut q := w; let mut l := #[]
    for j in [0:min (← vi b) b.size] do
      let x ← vi b; let v ← if x / 2 % 2 = 1 then vi b else pure 0
      let c ← if x % 2 = 1 then vi b else pure 0
      q := st q (x / 4); l := l.push (ix (x / 4) q, v, c)
      if j = 0 then w := q
    fo := fo.push l.toList
  let mut ro := #[]; let mut x := 0; let mut y := 0; let mut c := 0
  for _ in [0:min H[6]! b.size] do
    let n ← vi b; let z ← vi b; c := st c z; let mut l := #[]
    for _ in [0:min n b.size] do let s ← vi b; let t ← vi b; x := st x s; y := st y t; l := l.push (ix s x, ix t y)
    ro := ro.push (l.toList, ix z c)
  let mut ca := #[]; let mut s := 0
  for _ in [0:min H[3]! b.size] do
    let t ← vi b; s := step s (← vi b); ca := ca.push ((← rep 6 (step s <$> vi b)) ++ #[s, s + 1, s + 2, s + 3, t])
  let G ← vi b; let ib ← vi b; let um ← rep 32 (raw b 4)
  return ⟨if cy then H[2]! else 1, G, ib, pre, ct, co, vw, fo, ro, ca, um, of (← raw b 16)⟩
def parse : Pg := Id.run <| StateT.run' (s := 0) do body b true (← rep 16 (raw b 4)) (← rep 12 (raw b 8))
def unpack : StateM Nat ByteArray := do
  let n ← vi b; let mut o := ByteArray.empty
  for _ in [0:b.size] do
    let l ← vi b; let p ← modifyGet fun p => (p, p + l); o := o ++ b.extract p (p + l)
    if n ≤ o.size then break
    let l ← vi b; let d ← vi b; o := (min l n).fold (fun _ _ o => o.push o[o.size - d]!) o
  return o ++ ⟨.replicate 160 0⟩
def parseProgram : Pg := Id.run <| StateT.run' (s := 0) (body (Id.run <| (unpack b).run' 656) false (Id.run <| (rep 16 (raw b 4)).run' 0) #[])
end
variable (P : Pg) (W : Nat → Q)
def view (v : Nat) (x : Q) : Q := apl (fun i => P.vw[v]![i]!) x 128
def fv (f : Nat) : Q := (P.fo[f]!.map fun e => P.co[e.2.2]! * view P e.2.1 (W e.1)).sum
def hf (j : Nat) (x : Q) : K := BitVec.extractLsb' (64 * j) 64 x
def dg (a b : Q) : Dg := ⟨hf 0 a, hf 1 a, hf 0 b, hf 1 b⟩
def ctr (x : Array Nat) : K × K := let t := P.ct[x[10]!]!; (n64 (t[0]! + 2 ^ 32 * t[1]!), n64 (t[2]! + 2 ^ 32 * t[3]!))
/-- rows, and calls in Lg: words 0-1 cv, 2-5 block, 6-9 final state -/
structure Sat (Lg : K → K → Dg → Dg → Dg → Dg → Dg → Prop) : Prop where
  one : W 0 = 1
  rows : ∀ r ∈ P.ro, (r.1.map fun p => fv P W p.1 * fv P W p.2).sum + fv P W r.2 = 0
  calls : ∀ x ∈ P.ca, Lg (ctr P x).1 (ctr P x).2 (dg (W x[0]!) (W x[1]!)) (dg (W x[2]!) (W x[3]!)) (dg (W x[4]!) (W x[5]!))
    (dg (W x[6]! + W x[8]!) (W x[7]! + W x[9]!)) (dg (W x[8]! + W x[0]!) (W x[9]! + W x[1]!))

/-! Variables 256 w + a: bit a < 128 of word w, halves 128, 129, parts 130, 131 under e; variable 0 is 1.  inv is a hint. -/
variable (inv : Array Q)
def sp (x : Q) : T := ⟨hf 0 x, hf 1 x, 0⟩
def un (E : Bool) (x : Q) : T := sp (if E then apl (inv[·]!) x 128 else x)
def atom (x : Q) (a : Nat) : K := if a < 128 then bitK (x.bit a) else if a < 130 then hf (a - 128) x else co (a - 130) (un inv true x)
def val (i : Nat) : K := atom inv (W (i / 256)) (i % 256)
def isb (i : Nat) : Bool := i % 256 < 128
def emb (a : K) : Q := (List.range 64).foldr (fun i s => s * P.xe + if a.getLsbD i then 1 else 0) 0
def jn2 (a b : K) : Q := (b ++ a : BitVec 128)
def io (E : Bool) (t : T) : Q := if E then emb P t.c0 + of 2 * emb P t.c1 else jn2 t.c0 t.c1
def same (f g : Q → Q) : Bool := (List.range 128).all fun i => f (of (2 ^ i)) = g (of (2 ^ i))
/-- templates (mode, view, coefficient number, form in the atoms of one word) -/
abbrev Tp := List ((Bool × Nat × Nat) × Lc)
variable (tp : Tp)
def okT : Bool := (let x2 := P.xe * P.xe; (6).repeat (fun a => a * a) P.xe = x2 * x2 + x2 * P.xe + P.xe + 1) && P.co[0]! = 1 && same (view P 0) id &&
  same (fun x => io P true (un inv true x)) id && same (fun x => apl (inv[·]!) (io P true (sp x)) 128) id &&
  tp.all fun t => t.2.all (·.1 < 256) && same (fun x => P.co[t.1.2.2]! * view P t.1.2.1 x) fun x => io P t.1.1 (lcv (atom inv x) t.2)
def bits (E : Bool) (e : Nat × Nat × Nat) : Lc :=
  ((List.range 128).filter fun i => P.vw[e.2.1]![i]! ≠ 0).map fun i => (256 * e.1 + i, un inv E (P.co[e.2.2]! * P.vw[e.2.1]![i]!))
def ent (E : Bool) (e : Nat × Nat × Nat) : Lc := if e.1 = 0 then [(0, un inv E (P.co[e.2.2]! * view P e.2.1 1))] else
  match tp.lookup (E, e.2) with
  | some l => l.map fun x => (256 * e.1 + x.1, x.2)
  | none => match tp.lookup (true, e.2.1, 0) with
    | some l => if E then l.map fun x => (256 * e.1 + x.1, un inv true (P.co[e.2.2]! * io P true x.2)) else bits P inv E e
    | none => bits P inv E e
variable (z : Nat → Bool)
/-- z = variables known to vanish -/
def form (u : Nat) (E : Bool) (f : Nat) : Lc := (P.fo[f]!.flatMap fun e => ent P inv (if e.1 + 3 = u then [] else tp) E e).filter (!z ·.1)
/-- bit j of a form in bits and halves -/
def pl (ib : Nat → Bool) (j : Nat) (l : Lc) : Lc := l.filterMap fun e =>
  if ib e.1 then (if e.2.c0.getLsbD j then some (e.1, one) else none) else some (e.1 / 256 * 256 + (64 * (e.1 % 256 - 128) + j), one)
def okb (l : Lc) : Bool := l.all fun e => isb e.1 || e.1 % 256 < 130 && e.2.c0 = 1#64
def lok (E : Bool) (l : Lc) : Bool := l.all fun e => if E then e.2 = kT e.2.c0 else isb e.1 && e.2 = one
/-- polynomials that vanish: row r.1 read in mode r.2 (0 under e, 1 raw, 2 raw in bits, cut into planes; w + 3 under e, word w in bits) -/
def polys (r : Nat × Nat) : List RowChecker.Row := match P.ro[r.1]? with
  | none => []
  | some x => let E := r.2 == 0 || 2 < r.2; let t := if r.2 = 2 then [] else tp
    let R : RowChecker.Row := ⟨x.1.map fun p => (RowChecker.norm (form P inv tp z r.2 true p.1), form P inv t z r.2 E p.2), form P inv t z r.2 E x.2⟩
    if small 2147483648 R && R.ps.all (lok E ·.1) then
      let p := pol 0 isb R; let q := [CompiledCircuits.cp T.c0 p, CompiledCircuits.cp T.c1 p]
      if r.2 = 2 ∧ p.all (fun e => isb (e.1 / 2147483648) && isb (e.1 % 2147483648)) then
        q.flatMap fun p => (List.range 64).map fun j => canon (pl (fun _ => true) j p) else q.map canon
    else []
variable (D : Nat → List (Nat × K)) (ad : Nat → Bool)
def fr (x : Nat) : Bool := x % 256 = 192 || !ad (x / 256) && decide (190 ≤ x % 256 ∧ x % 256 < 192)
def nf (l : Lc) : Bool := l.all fun e => !fr ad e.1
def hv (x : Array Nat) (i : Nat) : Lc := var (256 * x[i / 2]! + (128 + i % 2))
def cst (a : K) : Lc := [(0, kT a)]
variable (has : RowChecker.Row → Bool) (c0 : Nat)
def blkOk (b : Nat) : Bool := let z := fun j => kl (D (256 * b + j)); let eq := fun a b => has ⟨[], a ++ b⟩; let bt := fun j i => pl isb i (z j)
  (!ad b || (List.range' 188 4).all (fun j => okb (z j)) && eq (bt 190 0) (bt 191 1) && (List.range 64).all fun i => (i < 2 || eq (bt 191 i) []) &&
    has ⟨[(bt 188 i ++ bt 190 i, bt 189 i ++ bt 190 i)], bt 190 i ++ if i < 63 then bt 190 (i + 1) else bt 191 0⟩) &&
  if 1 ≤ b ∧ b ≤ c0 then let x := P.ca[b - 1]!; let t := ctr P x
    eq (z 166) (cst t.1) && okb (z 167) &&
    (List.range 64).all (fun i => if (0xff000000ff : K).getLsbD i then eq (bt 167 i) (cst (bitK (t.2.getLsbD i))) else !t.2.getLsbD i) &&
    (List.range 12).all (fun u => eq (z (inW u)) (hv x u) && has ⟨[(bt 167 (57 + u / 2), z (180 + u % 4) ++ z (inW u))], []⟩) &&
    (List.range 4).all fun u => eq (z (184 + u)) (hv x (12 + u) ++ hv x (16 + u)) && has ⟨[(bt 167 63, z (180 + u) ++ (hv x (16 + u) ++ hv x u))], []⟩
  else eq (z 167) []
/-- column of header word i; the header is hashed by blocks h0.. -/
def mc (h0 i : Nat) : Nat := 256 * (h0 + i / 8) + (168 + i % 8)
def hdrOk (ka : Dg) (n id rk : Nat) : Bool := let nh := (n + 7) / 8; let h0 := c0 - nh; let z := fun j => kl (D j); let eq := fun a b => has ⟨[], a ++ b⟩
  let key := fun b => (List.range 4).all fun j => eq (z (256 * b + (176 + j))) (cst ka.l[j]!)
  let cp := fun a b => (List.range 4).all fun j => eq (z (a + j)) (z (256 * b + (184 + j)))
  decide (16 < nh ∧ nh < c0) && (List.range nh).all (fun i => ctr P P.ca[h0 + i - 1]! =
      (n64 (i / 16), n64 (8 * min 8 (n - 8 * i) + 2 ^ 32 * (16 + (i % 16 == 0).toNat + 2 * (i == 15 || i == nh - 1).toNat))) &&
    if i = 0 ∨ i = 16 then key (h0 + i) else cp (256 * (h0 + i) + 176) (h0 + i - 1)) &&
  (List.range' n (8 * nh - n)).all (fun i => eq (z (mc h0 i)) []) &&
  ctr P P.ca[c0 - 1]! = (n64 0, n64 (64 + 2 ^ 32 * 28)) && key c0 && cp (256 * c0 + 168) (h0 + 15) && cp (256 * c0 + 172) (c0 - 1) && cp 169 c0 &&
  eq (z (mc h0 0)) (cst (n64 id)) && eq (z (mc h0 1)) (cst (n64 rk)) && (List.range 4).all (fun j => eq (z (mc h0 (2 + j))) (cst (n64 P.pre[j]!))) &&
  (List.range (if P.G = 0 then n - 6 else 4)).all fun j => eq (z (mc h0 (6 + j))) (var (256 * (1 + j / 2) + (128 + j % 2)))
/-- words of acc; ib = 0 is the one-value form -/
def na : Nat := if P.ib = 0 then 3 * (P.um[0]! + P.um[1]!) else 120 + 3 * P.ib
def table (md : List (Nat × Nat)) : Array RowChecker.Row := (⟨[], []⟩ :: md.flatMap (polys P inv tp z)).toArray
/-- the check behind seal_circuit_import for this program and circuit c; inv, tp, md, D, ad, c0 are untrusted -/
def implies (md : List (Nat × Nat)) (c : ByteArray) (ka : Dg) (id rk : Nat) : Bool :=
  let R := table P inv tp (fun _ => false) md; let has := hasB 0 isb (inK R (index R)); let eq := fun j a => has ⟨[], kl (D j) ++ cst a⟩
  okT P inv tp && c0 ≤ P.ca.size && c0 < wd c 7 && eq 168 1 && eq 173 (n64 id) && eq 174 (n64 rk) && eq 175 0 &&
    (rowsG (glueC c)).all (fun r => r.ps.all (fun p => nf ad p.1 && nf ad p.2) && nf ad r.c && has (subR D r)) &&
    (List.range (wd c 7)).all (blkOk P D ad has c0) && hdrOk P D has c0 ka (10 + na P) id rk
/-! Forms S, N: the suffix.  Group g < ng has kk variables from oo and is round g; round r has mw message words (pf before t) in calls bg.. -/
def dig (g : Nat) : Nat := P.um[10 + g / 4]! / 256 ^ (g % 4) % 256
def ng : Nat := if P.ib = 0 then ((List.range 20).takeWhile (dig P · ≠ 0)).length else 7
def kk (g : Nat) : Nat := if P.ib = 0 then dig P g - 48 else if g = 2 then 4 else 5
def oo (g : Nat) : Nat := ((List.range g).map (kk P)).sum
def pf (g : Nat) : Nat := if g = 0 then 3 + (na P + 1) / 2 else 0
def mw (r : Nat) : Nat := pf P r + (3 * 2 ^ (kk P r - 1) - 1)
def p0 (r : Nat) : Nat := 2 * mw P r - 1
def bg : Nat → Nat
  | 0 => c0
  | g + 1 => bg g + mw P g / 4 + 1
/-- word t of call b; message word i of group g -/
def cw (b t : Nat) : Nat := P.ca[b]![t]!
def yw (g i : Nat) : Nat := cw P (bg P c0 g + i / 4) (2 + i % 4)
def hw (w : Nat → Nat) (i : Nat) : Lc := var (256 * w (i / 2) + (128 + i % 2))
def rot (i : Nat) : Nat := if P.ib = 0 ∨ i < 14 ∨ 34 ≤ i then i else if i < 22 then i + 12 else i - 8
def tri (f : Nat → Lc) (i : Nat) : Lc := f i ++ (scale yT (f (i + 1)) ++ scale y2T (f (i + 2)))
def tix (s : Nat) : Nat := ((List.range s).filter fun s => P.um[s / 32]!.testBit (s % 32)).length
def tens (q : Bool) (H : Nat → Nat → Lc) : Nat → Nat → Lc
  | 0, _ => cst 1
  | i + 1, j => if j < 2 ^ i then tens q H i j ++ if q then H i j else [] else H i (j - 2 ^ i)
def tensOk (q : Bool) (H : Nat → Nat → Lc) (x : Nat → Lc) (n : Nat) : Bool :=
  (List.range n).all fun i => (List.range (2 ^ i)).all fun j => has ⟨[(tens q H i j, x i)], H i j⟩
def evmOk (H : Nat → Nat → Nat → Lc) (t x : Nat → Lc) (n : Nat) : Bool := tensOk has false (H 0) x 3 && tensOk has false (H 1) (fun i => x (3 + i)) n &&
  (List.range (2 ^ n)).all (fun h => has ⟨(List.range 8).map fun j => (t (8 * h + j), tens false (H 0) 3 j), H 2 0 h⟩) &&
  has ⟨(List.range (2 ^ n)).map fun h => (H 2 0 h, tens false (H 1) n h), H 3 0 0⟩
def frb (w s j : Nat) : Lc := (List.range (min s 128)).map fun b => (256 * w + b, j.repeat (fun a => fmul a a) (sp (of (2 ^ b))))
variable (m : Nat → Lc) (H : Nat → Nat → Nat → Lc) (zw : Nat → Nat)
def aL (i : Nat) : Lc := tri m (10 + 3 * rot P i)
def tL (g : Nat) (t0 : Lc) (i : Nat) : Lc := if i = 0 then t0 else tri (hw (yw P c0 g)) (2 * pf P g + 3 * (i - 1))
def vL (g : Nat) : Lc := if g = 0 then aL P m (na P / 3 - 1) else H (8 * g - 1) 0 0
def algOk : Bool := (List.range (ng P)).all (fun g => let s := 132 + kk P g - P.G
    evmOk has (fun e => H (8 * g + e)) (tL P c0 g []) (fun i => aL P m (oo P g + i)) (kk P g - 3) &&
    evmOk has (fun e => H (8 * g + 4 + e)) (tL P c0 g (H (8 * g + 3) 0 0 ++ vL P m H g)) (frb (zw g) s) (kk P g - 3) &&
    has ⟨[], frb (zw g) s 0 ++ (hw (fun _ => 3 + g) 0 ++ scale yT (hw (fun _ => 3 + g) 1))⟩) &&
  if P.ib = 0 then has ⟨[], vL P m H (ng P) ++ tri (fun w => var (256 * (3 + ng P + w) + 130)) 0⟩ else
  tensOk has true (H 56) (fun i => aL P m (34 + i)) 5 && tensOk has true (H 57) (fun i => aL P m (39 + i)) P.ib &&
  (List.range (2 ^ P.ib)).all (fun i => has ⟨((List.range 32).filter P.um[i]!.testBit).map fun j =>
    (tens true (H 56) 5 j, tri (fun w => var (256 * (3 + ng P + w) + 130)) (3 * tix P (32 * i + j))), H 58 0 i⟩) &&
  has ⟨(List.range (2 ^ P.ib)).map fun i => (tens true (H 57) P.ib i, H 58 0 i), vL P m H (ng P)⟩
def tagW (g : Nat) : Nat := g * 2 ^ 32 + P.G * 2 ^ 64
/-- nb: calls are numbered; else only the first is marked -/
def ctrOk (nb : Bool) : Bool := bg P c0 (ng P) = P.ca.size && P.np = 3 + ng P + 3 * (if P.ib = 0 then 1 else tix P (32 * 2 ^ P.ib)) &&
  (List.range (ng P)).all (3 ≤ kk P ·) && (P.ib ≠ 0 || P.um[1]! = 1 && oo P (ng P) = P.um[0]!) && (List.range (ng P)).all fun g => (List.range (mw P g / 4 + 1)).all fun i =>
  ctr P P.ca[bg P c0 g + i]! = (n64 (40 * 2 ^ 16 + 256 * (if nb then bg P c0 g + i - c0 else if g + i = 0 then 1 else 0) + (if i < mw P g / 4 then 1 else 2) + 2 ^ 32 * 0x7170), n64 (64 + 2 ^ 32 * 27))
def chnOk : Bool := let eq := fun a b => has ⟨[], a ++ b⟩; let bt := fun w i => var (256 * w + i)
  (List.range (P.ca.size - c0)).all (fun b => (List.range 4).all fun j => eq (hw (cw P (c0 + b)) j)
    (if b = 0 then cst (n64 P.pre[j]!) else hw (cw P (c0 + b - 1)) (12 + j) ++ hw (cw P (c0 + b - 1)) (16 + j))) &&
  eq (hw (yw P c0 0) 0) (cst (n64 (0x6c637963 + P.G * 2 ^ 32))) && eq (hw (yw P c0 0) 1) [] &&
  (List.range (2 * pf P 0 - 6)).all (fun i => eq (hw (yw P c0 0) (6 + i)) (m (10 + i))) &&
  (List.range (ng P)).all fun g => let x := cw P (bg P c0 g + mw P g / 4)
    (List.range (mw P g / 4 * 8 + 6 - p0 P g)).all (fun i => eq (hw (yw P c0 g) (p0 P g + i)) []) &&
    (List.range 128).all fun i => (i < 24 || eq (bt (x 5) i) (cst (bitK ((tagW P g).testBit i)))) && (P.G ≤ i || eq (bt (x 9) i) (bt (x 1) i)) &&
      (eq (bt (zw g) i) (bt (x 8) i ++ bt (x 0) i) && eq (bt (3 + g) i) (if i < 132 + kk P g - P.G then bt (zw g) i else []))
/-- zr w = 1 + the row that puts word w into e(k) -/
def zv (zr : Nat → Nat) (i : Nat) : Bool := i % 256 = 131 && (decide (3 + ng P ≤ i / 256 ∧ i / 256 < P.np) || decide (i / 256 < 1048576) && zr (i / 256) ≠ 0)
def suffix (md : List (Nat × Nat)) (zr : Nat → Nat) (nb : Bool) : Bool :=
  let R := table P inv tp (zv P zr) md; let has := hasB 0 isb (inK R (index R)); let m := fun i => kl (D (mc (c0 - (17 + na P) / 8) i))
  okT P inv tp && (List.range 1048576).all (fun w => zr w = 0 ||
    (polys P inv tp (fun i => zv P zr i && i / 256 < w) (zr w - 1, 0)).contains ⟨[], var (256 * w + 131)⟩) &&
  ctrOk P c0 nb && chnOk P has c0 m zw && algOk P has c0 m H zw
end NodeLayerPrograms
