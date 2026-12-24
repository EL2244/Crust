import Validator.ValidatorParts.Proto
import Validator.ValidatorParts.Kec
import Validator.ValidatorParts.Ents
import Validator.ValidatorParts.Sig
/-! The later steps of the seal. -/
namespace ByteValidator.SealLevels
open XP
@[inline] def sel (i : Nat) (a b c d e : Unit → F) : F := if i = 0 then a () else if i = 1 then b () else if i = 2 then c () else if i = 3 then d () else e ()
/-- What the rounds of a stage leave: point, value, the weights e of slots, ea and et of bits, q of linear terms. -/
structure Sg where
  r : V
  v : F
  (e ea et : V)
  q : F
def stage (l : Nat) (r : V) (v : F) : XP Sg :=
  (rounds (fun i => eqr iota r[i]!) l 0 v).bind fun o => (rounds (fun _ => sumr iota) 9 0 o.2).bind fun s =>
  send 4 0 fun b0 => round 5 4 0 0 fun a0 =>
  let b := b0.map iota; let al := a0.map iota; let x := s.1.toArray
  let e := eqt (x[·]!) 1 5; let eu := eqt (fun i => x[5 + i]!) 1 4
  let ea := tab 64 fun z => eu[z % 16]! * al[z / 16]!; let et := tab 64 fun z => eu[z % 16]! * b[z / 16]!
  .pure ⟨o.1.toArray, s.2 + dot al b 4 + ea[0]! * e[30]!, e, ea, et, et[0]! * e[30]!⟩
/-- f i u E ea et on entry (i, row, z): u the five weights of the row, E its three slots from o on. -/
@[inline] def Sg.on (s : Sg) (U : V) (o : Nat) (f : Nat → Nat → (Nat → F) → (Nat → F) → F → F → F) : V := tab 1600 fun n =>
  f n (n / 64 % 5) (fun k => U[n / 320 * 320 + 64 * k + n % 64]!) (fun j => s.e[o + 3 * (n / 320) + j]!) s.ea[n % 64]! s.et[n % 64]!
def Sg.na (s : Sg) (U : V) : V := s.on U 0 fun _ i u E a t => sel i (fun _ => s.q * (u 0 + u 3) + E 0 * a)
  (fun _ => s.q * (u 1 + u 4) + t * (E 1 * u 0 + E 0 * u 4)) (fun _ => s.q * (u 2 + u 0) + E 1 * a)
  (fun _ => s.q * (u 3 + u 1) + t * (E 1 * u 1 + E 2 * u 2)) fun _ => s.q * (u 4 + u 2) + E 2 * a + t * (E 0 * u 3)
def Sg.ny (s : Sg) (T : V) : V := s.on T 15 fun _ i u E a _ => sel i (fun _ => E 0 * a) (fun _ => s.q * u 1) (fun _ => s.q * u 0 + E 1 * a)
  (fun _ => s.q * u 3) fun _ => s.q * u 4 + E 2 * a
def Sg.nn (s : Sg) (T : V) : V := s.on T 15 fun _ i u E _ t => sel i (fun _ => s.q * (u 0 + u 3) + t * (E 2 * u 3))
  (fun _ => s.q * u 4 + t * (E 0 * u 4)) (fun _ => s.q * (u 0 + u 2)) (fun _ => s.q * u 1 + t * (E 1 * u 1))
  fun _ => s.q * u 2 + t * (E 0 * u 2 + E 2 * u 0)
def Sg.nb (s : Sg) (M Y : V) : V := s.on M 15 fun n i u E a t => s.q * Y[n]! + sel i (fun _ => s.q * (u 0 + u 3) + t * (E 2 * u 3))
  (fun _ => s.q * (u 1 + u 4) + E 0 * a + t * (E 1 * u 4)) (fun _ => s.q * (u 2 + u 0) + t * (E 0 * u 0 + E 1 * u 1))
  (fun _ => s.q * (u 3 + u 1) + E 1 * a) fun _ => s.q * u 2 + E 2 * a + t * (E 1 * u 2)
/-- Double stages d - 1, .., 0. -/
def tower (l : Nat) : Nat → Front → XP Front
  | 0, a => .pure a
  | d + 1, a => (stage l a.r (a.v + (urc a.UF (3 + 2 * d + 2) + if d < 3 then urc a.UB (3 - 1 - d) else 0))).bind fun s =>
    let T := LiTV a.UB; let U := LTV (s.na a.UF)
    (stage l s.r (s.v + urc U (3 + 2 * d + 1))).bind fun s' => tower l d ⟨s'.v, s'.r, s'.nb (s.nn T) (s.ny T), LTV (s'.na U)⟩
/-- The switch over GF(2^e), m rounds: the weights of the 2^m conjugate claims, the value. -/
def switch : Nat → Nat → F → XP (V × F)
  | 0, _, v => .pure (#[1], v)
  | m + 1, e, v => send 1 0 fun a => round 5 1 0 0 fun x => (switch m (e * 2) (v + a[0]!.frob e + x[0]! * a[0]!)).bind fun r =>
    .pure (tab (2 * 2 ^ m) fun i => if i % 2 = 0 then r.1[i / 2]! else r.1[i / 2]! * x[0]!.frob (e * (2 ^ (m + 1) - 2 * (i / 2))), r.2)
/-- A claim on the words of a level: the value, and the form on the table eY(row) eq(y, I mod 2^lm) h(I div 2^lm). -/
structure Claim where
  v : F
  ev : V → V → V → F
def sq (a : V) : V := a.map fun x => x * x
def conj1 (f : V → V → V → F) (sg : V) : Nat → V → V → V → F → F
  | 0, _, _, _, t => t
  | n + 1, U, eu, E, t => let U := sq U; let eu := sq eu; let E := sq E; conj1 f sg n U eu E (t + sg[n]! * f U eu E)
/-- Level 1's test. -/
def ev1 (J P g lm H : Nat) (r U sg eY y h : V) : F :=
  let q := 2 ^ (lm - g); let hp := q * H; let G := 2 ^ g
  let e0 := eqt (y[·]!) 1 g; let e1 := eqt (fun b => y[g + b]!) 1 (lm - g)
  let Z := tab hp fun x => e1[x % q]! * h[x / q]!
  let Ap := tab (200 * P) fun i => eY[i / G]! * e0[i % G]!
  conj1 (fun U eu E =>
    let kp := tab 8 fun b => sum 16 fun u => eu[u]! * DB[8 * u + b]!
    let am := tab 200 fun i => dotAt kp 0 U (8 * i) 8
    sum P fun p => dotAt am 0 Ap (200 * p) 200 * dotAt Z 0 E (hp * p) hp) sg 128 U (eqt (r[·]!) 1 4)
    (let E := eqt (fun b => r[4 + b]!) 1 (lg J - 4); tab (hp * P) fun x => if x < J / 16 then E[x]! else 0) 0
/-- c eq(yp, i mod 2^f) X_(i div 2^f)(x) weighs cell i. -/
structure Eqn where
  c : F
  x : F
  f : Nat
def Eqn.p (E : Eqn) (yp : V) (b : Nat) : F := if b < E.f then 1 + yp[b]! else 1
def Eqn.q (E : Eqn) (yp : V) (b : Nat) : F := if b < E.f then yp[b]! else sb E.x (b - E.f)
/-- The test of a level above: nw words of four cells. -/
def evUp (nw lm H : Nat) (yp : V) (Q : List Eqn) (sg eY y h : V) : F :=
  let mu := 2 ^ lm; let nf := nw / mu; let tb := lg (nf + 1)
  let D := tab (nf + 1) fun n => if n / H < eY.size then eY[n / H]! * h[n % H]! else 0
  Q.foldl (fun s E => s + sum 4 fun i =>
    let e := 32 * ((4 - i) % 4)
    let p := tab (2 + lm + tb) fun b => if b < E.f then (E.p yp b).frob e else 1; let q := tab (2 + lm + tb) fun b => (E.q yp b).frob e
    let lo := tens (p[·]!) (q[·]!) 1 2
    let mid := tens (fun b => p[2 + b]! * (1 + y[b]!)) (fun b => q[2 + b]! * y[b]!) 1 lm
    let hi := tens (fun b => p[2 + lm + b]!) (fun b => q[2 + lm + b]!) 1 tb
    sg[i]! * E.c.frob e * dot THS lo 4 * (dot hi D nf * sum mu (mid[·]!) + hi[nf]! * D[nf]! * sum (nw % mu) (mid[·]!))) 0
/-- Word r of a column of w words (as Tree.word in the statement). -/
def word (w : Nat) (u : Str) (r : Nat) : F := let j := r % 16; let e := min 16 (w - (r - j)) / 2 * 2
  tf (.ofNat (val ((List.range 16).map fun t =>
    u.getD (16 * (r - j) + t / 4 + if j < e then 4 * e * (t % 4) + 4 * j else 16 * e + 4 * (t % 4)) 0)))
def pts (a : V) (o t N : Nat) : List Nat := (List.range t).map fun i => (if i % 2 = 0 then a[o + i / 2]!.lo else a[o + i / 2]!.hi).toNat % N
def cut (a : V) (o n : Nat) : V := tab n fun i => a[o + i]!
def vadd (a b : V) (n : Nat) : V := tab n fun i => a[i]! + b[i]!
/-- The product of two polynomials of degree below 2^n, on the basis X_j. -/
def mulN : Nat → V → V → V
  | 0, a, b => #[a[0]! * b[0]!, 0]
  | n + 1, a, b => let h := 2 ^ n; let a1 := cut a h h; let b1 := cut b h h
    let A := mulN n a b; let C := mulN n a1 b1; let M := vadd (mulN n (vadd a a1 h) (vadd b b1 h)) A (2 * h)
    tab h (A[·]!) ++ (tab h fun i => A[h + i]! + M[i]! + M[h + i]!) ++ ((tab h fun i => M[h + i]! + C[i]!) ++ cut C h h)
def horner (x : F) (U : V) : Nat → F → F
  | 0, s => s
  | n + 1, s => horner x U n (s * x + U[n]!)
/-- The last test at place q on the column u; a = xi, al, values, ga (np each), ga' (mu), remainder (mu), eY (w), zeta, g (k - 1). -/
def passA (w lm H : Nat) (a : V) (q : Nat) (u : Str) : Bool := a.size != 0 &&
  let mu := 2 ^ lm; let k := mu * H; let np := (a.size - (2 * mu + w + k)) / 4; let o := 4 * np + 2 * mu
  let x := om q; let U := tab w (word w u); let xt := Xt x 1 (lg k)
  let d := binv (tab (np + 1) fun p => if p < np then x + a[p]! else sb x lm + a[o + w]!)
  trB (sum np (fun p => a[3 * np + p]! * ((horner a[np + p]! U w 0 + a[2 * np + p]!) * d[p]!)) +
    (dotAt a (4 * np) xt 0 mu * dotAt a o U 0 w + dotAt a (4 * np + mu) xt 0 mu) * d[np]!) == dotAt a (o + w + 1) xt 0 (k - 1)
end ByteValidator.SealLevels
namespace ByteValidator.XL
open XP SealLevels
variable (L : XL)
def N : Nat := L.nco * 2 ^ L.lk
def k : Nat := 2 ^ L.lm * L.H
def sums (n : Nat) (v : F) : XP (V × F) := (rounds (fun _ => sumr id) n 0 v).bind fun o => .pure (o.1.toArray, o.2)
/-- The last level, tree number j; its output is what pass reads. -/
def last (j : Nat) (cl : XP Claim) : XP V := let mu := 2 ^ L.lm
  root (j + 1) (lg L.N) fun _ => round L.gf (2 * L.np) 0 L.np fun co => send L.np 0 fun vl => cl.bind fun c =>
  (sums (lg L.w) c.v).bind fun o => (sums L.lm o.2).bind fun y => send L.H 0 fun h =>
  let eY := eqt (o.1[·]!) 1 (lg L.w)
  test (c.ev eY y.1 h == y.2) fun _ => round L.gz 1 0 1 fun z => send mu 0 fun vp =>
  test (dot (eqt (y.1[·]!) 1 L.lm) vp mu == dot h (Xt z[0]! 1 (lg L.H)) L.H) fun _ =>
  round L.gg (L.np + mu) 0 0 fun ga => send (L.k / 4) 4 fun gw => round L.gq ((L.t + 1) / 2) 0 0 fun qw =>
  let qs := pts qw 0 L.t L.N
  XP.cols j (j + 1) (16 * L.w) L.N qs fun cs =>
  let pr := mulN L.lm (cut ga L.np mu) vp
  let a := co ++ vl ++ ga ++ (tab mu fun i => pr[i]! + z[0]! * pr[mu + i]!) ++ tab L.w (eY[·]!) ++ z ++
    tab (L.k - 1) fun i => span TF 32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))
  test ((qs.zip cs).all fun u => passA L.w L.lm L.H a u.1 u.2) fun _ => .pure a
def sc : Nat := 4 + (L.lm + lg L.H)
def move (co : V) (i : Nat) (x : F) (vl sl : V) : V := tab 7 fun p => vl[p]! + (x + co[p * L.sc + i]!) * sl[p]!
/-- Folds i, .., i + h after the words m: the coins, the last round's coins, the values, the value. -/
def folds (co : V) : Nat → Nat → V → V → V → F → XP (List F × V × V × F)
  | 0, i, m, vl, sl, v => round L.gf (1 + L.t3) 1 (1 + L.t3) fun x =>
    .pure ([x[0]!], x, L.move co i x[0]! vl sl, m[0]! + (v + m[1]!) * x[0]! + m[1]! * (x[0]! * x[0]!))
  | h + 1, i, m, vl, sl, v => round L.gf 1 0 0 fun x => send 2 0 fun m' => send 7 0 fun sl' =>
    (folds co h (i + 1) m' (L.move co i x[0]! vl sl) sl' (m[0]! + (v + m[1]!) * x[0]! + m[1]! * (x[0]! * x[0]!))).bind fun r =>
    .pure (x[0]! :: r.1, r.2)
def lam (zz : V) (x : F) : F := let z := zz[0]!; let z1 := z.frob 32; let z2 := z.frob 64; let z3 := z.frob 96; let s := sb x L.lm
  (s + z1) * (s + z2) * (s + z3) * (((z + z1) * (z + z2) * (z + z3))⁻¹ + (s + z) * dotAt zz 1 (Xt x 1 4) 0 9)
/-- The claim on the level M above: points, columns of tree j, the switch. -/
def hand (M : XL) (j : Nat) (eY y h chi fc zz : V) : XP Claim := let nw := (L.t + 1) / 2
  round L.gq (L.t + nw + L.t3) 0 0 fun q => let qs := pts q L.t L.t L.N
  XP.cols j (j + 1) (16 * L.w) L.N qs fun cs =>
  (switch 2 32 (dot h (Xt zz[0]! 1 (lg L.H)) L.H + (sum L.t3 (fun s => q[L.t + nw + s]! * sum 4 fun i =>
      (L.lam zz (chi[1 + s]!.frob (32 * i)) * fc[4 * s + i]!).frob (32 * (4 - i))) +
    sum L.t fun i => q[i]! * trB (L.lam zz (om qs[i]!) * sum L.w fun r => eY[r]! * word L.w cs[i]! r)))).bind fun s =>
  .pure ⟨s.2, evUp ((L.k + 4 * 2 ^ L.lm + 8) / 4) M.lm M.H y (⟨1, zz[0]!, L.lm⟩ :: ((List.range L.t3).map (fun s => ⟨q[L.t + nw + s]!, chi[1 + s]!, 0⟩) ++
    (List.range L.t).map fun i => ⟨q[i]!, om qs[i]!, 0⟩)) s.1⟩
/-- After the folds: the point y, h, the words fc, the coins zz. -/
def tail (co eY vl : V) (v : F) (ev : V → V → V → F) : XP (V × V × V × V) :=
  send (4 * L.t3) 0 fun fc => round 5 7 0 0 fun wt => (sums L.lm (v + dot wt vl 7)).bind fun y => send L.H 0 fun h =>
  test (ev eY y.1 h + sum 7 (fun p => wt[p]! * (prod L.lm (fun b => 1 + co[p * L.sc + 4 + b]! + y.1[b]!) *
    dot (eqt (fun b => co[p * L.sc + 4 + (L.lm + b)]!) 1 (lg L.H)) h L.H)) == y.2) fun _ =>
  round L.gz 10 0 1 fun zz => .pure (y.1, h, fc, zz)
def tree (b : F) (a : V) : Tree := ⟨L.N, L.w, L.lm, L.H, b :: a.toList⟩
/-- An inner level, tree number j, below M. -/
def inner (M : XL) (j : Nat) (cl : XP Claim) (up : XP Claim → XP (List Tree)) : XP (List Tree) :=
  root (j + 1) (lg L.N) fun _ => round L.gf (7 * L.sc) 0 0 fun co => send 7 0 fun vl => send 7 0 fun sl => cl.bind fun c =>
  send 2 0 fun m => (L.folds co 3 0 m vl sl c.v).bind fun f => let Y := f.1.toArray; let eY := eqt (Y[·]!) 1 4
  (L.tail co eY f.2.2.1 f.2.2.2 c.ev).bind fun t => (up (L.hand M j eY t.1 t.2.1 f.2.1 t.2.2.1 t.2.2.2)).bind fun l =>
  .pure (L.tree 1 (tab 10 (t.2.2.2[·]!) ++ eY) :: l)
def levels (top : XL) : List XL → Nat → XP Claim → XP (List Tree)
  | [], j, cl => (top.last j cl).bind fun a => .pure [top.tree 0 a]
  | L :: ls, j, cl => L.inner (ls.headD top) j cl (levels top ls (j + 1))
end ByteValidator.XL
namespace ByteValidator.SealLevels
/-- The test of a column: below another tree, y = Tr(Lam W) on ctx = 1, zz (10), eY (the equation that hand merges); else passA. -/
def pass (z : Tree) (y : F) (q : Nat) (u : Str) : Bool := let a := z.ctx.tail.toArray
  if z.ctx.head? = some 1 then y == trB (XL.lam ⟨0, 0, 0, 0, 0, 0, 0, 0, z.lm, 0, 0, 0⟩ a (om q) * sum z.w fun r => a[10 + r]! * word z.w u r)
  else passA z.w z.lm z.H a q u
/-- The double stages, the switch, the claim on the first table. -/
def first (E : XE) (a : Front) : XP Claim := let L := E.ins.headD E.top
  (tower (lg E.J) 4 a).bind fun a => (switch 7 1 (a.v + urc a.UF 3)).bind fun s =>
  .pure ⟨s.2, ev1 E.J E.P E.g L.lm L.H a.r (vadd a.UF a.UB 1600) s.1⟩
/-- The number of the first entry that holds the sites. -/
def entry (sites : Nat) : Nat := xents.findIdx (sites ≤ ·.J)
/-- The verifier of a list on that many sites; front l is the front of the seal on 2^l sites. -/
def back (sites : Nat) (front : Nat → XP Front) : XP Seal := match xents.find? (sites ≤ ·.J) with
  | none => .fail
  | some E => (XL.levels E.top E.ins 0 ((front (lg E.J)).bind (first E))).bind fun l => .pure ⟨l, [], E.g⟩
end ByteValidator.SealLevels
