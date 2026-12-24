import Validator.ValidatorParts.Row
import Validator.ValidatorParts.Proto
/-! The front steps of the seal. Weights sit on wires 0..n-1, the wire 1 at n, the fx rows, the products. -/
namespace ByteValidator.SealFront
open XP
/-- A cover wire with its products (number, factors swapped). -/
structure Ent where
  c : Nat
  ts : List (Nat × Bool)
/-- By depth: the sums, last first; the entries by place. -/
structure Mode where
  sums : Array (List Nat)
  ents : Array (List Ent)
  fold : Bool
/-- pr lists the products, those of wire w from p0[w] on. -/
structure Prog where
  P : PFile
  fw : Nat
  pr : Array (Nat × Nat)
  p0 : Array Nat
  (thin bat : Mode)
@[inline] def acc (o : V) (i : Nat) (c : F) : V := o.modify i (· + c)
abbrev Al := Array (Nat × F)
@[inline] def Al.at (a : Al) (u : Nat) : Nat × F := a.getD u (u, 1)
@[inline] def word (a : Array V) (k : Nat) : F := a[k % 4]![k / 4]!
def pass {α : Type} (W : Array Wire) (f : Array α → Wire → α) : Array α := W.foldl (fun a q => a.push (f a q)) #[]
namespace Prog
variable (G : Prog)
def n : Nat := G.P.W.size
def b : Nat := G.n + 1 + G.P.fx.size
def size : Nat := G.b + G.pr.size
/-- The map and the lanes of a view. -/
def vw (w : Nat) : Option (Nat × List Nat × List Nat) :=
  if w < G.n then let q := G.P.W[w]!; if q.t = 0 then some (q.map, q.ln.take 2, q.ln.drop 2) else none
  else if G.n < w ∧ w < G.b then let l := fun i => G.P.fx[w - (G.n + 1)]!.1.getD i NOL; some (0, [l 0, l 1, l 4], [l 2, l 3, l 5]) else none
/-- Wires that read no word of kind 5. -/
def free : Array Bool := pass G.P.W fun a q => q.t != 5 && q.xs.all (a[·]!) && q.ls.all (a[·.1]!) && q.ps.all fun u => a[u.1]! && a[u.2]!
def wf : Bool := let fr := G.free
  (List.range G.n).all (fun i => let q := G.P.W[i]!; q.xs.all (· < i) && q.ls.all (·.1 < i) &&
    (q.ps.zipIdx G.p0[i]!).all fun z => z.1.1 < i && z.1.2 < i && G.pr[z.2]? == some z.1) &&
  G.pr.all (fun u => u.1 < G.n && u.2 < G.n) &&
  (List.range G.b).all (fun w => (G.vw w).all fun z => (z.2.1 ++ z.2.2).all fun l => l == NOL || l / 50 < G.P.ncall) &&
  (List.range G.P.az.size).all fun j => let w := G.P.az[j]!; w < G.n && if G.P.one j then
    G.P.W[w]!.ps.all fun u => G.P.W[u.1]!.t == 5 && fr[u.2]! || G.P.W[u.2]!.t == 5 && fr[u.1]! else fr[w]!
/-- Wire u is (al u).2 times wire (al u).1; words are constants if given. -/
def alias (w : Option (Array V)) : Al := pass G.P.W fun a q => let c := fun u => (Al.at a u).1 == G.n; let s := fun u => (Al.at a u).2
  if q.t = 0 then (a.size, 1) else if q.t ≠ 1 then w.elim (a.size, 1) fun w => (G.n, word w (PFile.key G.fw a.size q))
  else if q.xs.all c && q.ls.all (c ·.1) && q.ps.all fun u => c u.1 && c u.2 then
    (G.n, q.kc + lsum q.xs s + lsum q.ls (fun u => u.2 * s u.1) + lsum q.ps fun u => s u.1 * s u.2)
  else if q.kc ≠ 0 then (a.size, 1) else match q.xs, q.ls, q.ps with
    | [], [u], [] => ((Al.at a u.1).1, u.2 * s u.1)
    | [], [], [u] => if c u.1 then ((Al.at a u.2).1, s u.1 * s u.2) else if c u.2 then ((Al.at a u.1).1, s u.1 * s u.2) else (a.size, 1)
    | _, _, _ => (a.size, 1)
variable (al : Al)
def add (o : V) (u : Nat) (c : F) : V := let z := al.at u; if z.1 = G.n then acc o G.n (c * z.2) else acc o u c
def start (nu : V) : V := let na := G.P.az.size
  (List.range G.P.fx.size).foldl (fun o j => acc (acc o (G.n + 1 + j) nu[na + j]!) G.n (nu[na + j]! * G.P.fx[j]!.2))
    ((List.range na).foldl (fun o j => G.add al o G.P.az[j]! (if G.P.one j then 1 else nu[j]!)) (.replicate G.size 0))
def expand (o : V) (w : Nat) : V := let q := G.P.W[w]!; if q.t ≠ 1 then o else let c := o[w]!
  (q.ps.zipIdx G.p0[w]!).foldl (fun o z => let x := al.at z.1.1; if x.1 = G.n then G.add al o z.1.2 (c * x.2) else
      let y := al.at z.1.2; if y.1 = G.n then G.add al o z.1.1 (c * y.2) else acc o (G.b + z.2) c)
    (q.ls.foldl (fun o u => G.add al o u.1 (c * u.2)) (q.xs.foldl (fun o u => G.add al o u c) (acc (acc o w c) G.n (c * q.kc))))
/-- The weights of the products of a cover wire move to the other factors. -/
def take1 (c : Nat) : List (Nat × Bool) → V → List (Nat × F) → V × List (Nat × F)
  | [], o, t => (o, t)
  | z :: l, o, t => let u := G.pr[z.1]!; let x := al.at (if z.2 then u.2 else u.1)
    if x.1 = c then let k := o[G.b + z.1]!; take1 c l (acc o (G.b + z.1) k) ((if z.2 then u.1 else u.2, k * x.2) :: t) else take1 c l o t
abbrev Tk := Array (Nat × List (Nat × F))
def take : List Ent → V → Tk → V × Tk
  | [], o, t => (o, t)
  | e :: l, o, t => let r := G.take1 al e.c e.ts o []; take l r.1 (t.push (e.c, r.2))
end Prog
def give (A B : V) (off : Nat) (T : Prog.Tk) (o : V) : V := (List.range T.size).foldl (fun o j => let y := B[off + j]!
  T[j]!.2.foldl (fun o z => acc o z.1 (y * z.2)) (acc o T[j]!.1 A[off + j]!)) o
def eqL (r : List F) : V := let a := r.toArray; eqt (a[·]!) 1 r.length
def eqs : List F → F → XP (List F × F)
  | [], v => .pure ([], v)
  | r :: l, v => (eqr id r v).bind fun o => (eqs l o.2).bind fun s => .pure (o.1 :: s.1, s.2)
/-- k cross rounds on length n, the closing; the weights on A and B. -/
def cross : Nat → Nat → F → F → XP (V × V × F)
  | 0, n, p, v => send n 0 fun a => round 6 n 0 0 fun g => let i := p⁻¹; .pure (g.map (· * i), a.map (· * i), (v + dot g a n) * i)
  | k + 1, n, p, v => send 2 0 fun m => round 7 1 0 0 fun x => let y : F := if x[0]! = 0 then 1 else x[0]!; let h := (n + 1) / 2
    (cross k h (p * y) (m[0]! + y * v + y * y * m[1]!)).bind fun w =>
    .pure (tab n fun j => if j < h then w.1[j]! else w.1[j - h]! * y, tab n fun j => if j < h then w.2.1[j]! * y else w.2.1[j - h]!, w.2.2)
variable {ι : Type}
/-- A batched group or one thin record: record i has its calls from site c + i s on. -/
structure Un (ι : Type) where
  G : Prog
  bat : Bool
  its : Array ι
  (c s : Nat)
  nu : V
  al : Al
/-- Weights, point, the products taken, their first place. -/
structure Dy (ι : Type) where
  u : Un ι
  o : V
  r : List F
  T : Prog.Tk
  off : Nat
def Un.md (u : Un ι) : Mode := if u.bat then u.G.bat else u.G.thin
def down1 (d : Nat) (x : Dy ι) (v : F) : XP (Dy ι × F) := let ⟨u, o, r, _, _⟩ := x
  let o := u.md.sums[d]!.foldl (u.G.expand u.al) o; let k := o[u.G.n]!; let e := eqL r
  let t := u.G.take u.al u.md.ents[d]! (acc o u.G.n k) #[]; let v := v + k * sum u.its.size (e[·]!)
  if t.2.size = 0 then .pure (⟨u, t.1, r, t.2, 0⟩, v) else (eqs r v).bind fun s => .pure (⟨u, t.1, s.1, t.2, 0⟩, s.2)
def downs (d : Nat) : List (Dy ι) → F → XP (List (Dy ι) × F)
  | [], v => .pure ([], v)
  | x :: l, v => (down1 d x v).bind fun o => (downs d l o.2).bind fun s => .pure (o.1 :: s.1, s.2)
def halvings (stop : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n ≤ stop then 0 else halvings stop f ((n + 1) / 2) + 1
/-- Places (not proved, tested): from (folded, length) the first places, the length, the number of cross rounds. -/
def places (l : List (Bool × Nat)) : List Nat × Nat × Nat :=
  let f := l.filter (·.1); let S := f.foldl (fun s z => max s (2 ^ lg z.2)) 0
  let r := l.foldl (fun (s : List Nat × Nat × Nat) z => if z.1 then (s.2.1 :: s.1, s.2.1 + S, s.2.2) else (s.2.2 :: s.1, s.2.1, s.2.2 + z.2))
    ([], 0, (f.length - 1) * S + (f.getLast?.map (·.2)).getD 0)
  let n := if S = 0 then r.2.2 else max S (2 ^ lg r.2.2)
  (r.1.reverse, n, halvings (if S = 0 then 4 else 1) 64 n)
def Dy.Apart (x y : Dy ι) : Prop := x.off + x.T.size ≤ y.off ∨ y.off + y.T.size ≤ x.off
instance (x y : Dy ι) : Decidable (x.Apart y) := by unfold Dy.Apart; infer_instance
def level (d : Nat) (l : List (Dy ι)) (v : F) : XP (List (Dy ι) × F) := (downs d l v).bind fun s =>
  let p := places (s.1.map fun x => (d == 1 && x.u.md.fold, x.T.size)); let l := s.1.zipIdx.map fun z => {z.1 with off := p.1[z.2]!}
  test (l.Pairwise Dy.Apart ∧ ∀ x ∈ l, x.off + x.T.size ≤ p.2.1) fun _ => if p.2.1 = 0 then .pure (l, s.2) else
  (cross p.2.2 p.2.1 1 s.2).bind fun w => .pure (l.map fun x => {x with o := give w.1 w.2.1 x.off x.T x.o}, w.2.2)
def levels : Nat → List (Dy ι) → F → XP (List (Dy ι) × F)
  | 0, l, v => .pure (l, v)
  | d + 1, l, v => (level d l v).bind fun s => levels d s.1 s.2
variable (wd : ι → V → Array V)
def Un.pub (u : Un ι) (w : Nat) : Bool := u.bat && w < u.G.n && 2 ≤ u.G.P.W[w]!.t
/-- Only views and, if batched, words are left. -/
def Dy.done (x : Dy ι) : Bool := (List.range x.o.size).all fun w => x.o[w]! == 0 || x.u.pub w || (x.u.G.vw w).isSome
def Dy.pubs (x : Dy ι) : F := if !x.u.bat then 0 else
  let e := eqL x.r; let pw := ((List.range x.o.size).filter x.u.pub).map fun w => (x.o[w]!, PFile.key x.u.G.fw w x.u.G.P.W[w]!)
  let t := (x.u.its.map fun i => Task.spawn fun _ => let a := wd i x.u.nu; lsum pw fun z => z.1 * word a z.2).map Task.get
  dot e t x.u.its.size
def lanes (Em : V) (m : Nat) (c : F) (l : List Nat) (T : V) : V := l.foldl (fun T l => if l = NOL then T else acc T (m + l % 50) (c * Em[l / 50]!)) T
/-- The weight of bit z of lane q < 50 at 64 q + z; E weighs the sites. -/
def Dy.form (x : Dy ι) (E : V) : V := let G := x.u.G; let e := eqL x.r; let nm := G.P.mp.size + 1
  let Em := tab G.P.ncall fun m => sum x.u.its.size fun i => e[i]! * E[x.u.c + i * x.u.s + m]!
  let T := (List.range x.o.size).foldl (fun T w => match G.vw w with
    | none => T
    | some z => lanes Em (100 * z.1 + 50) x.o[w]! z.2.2 (lanes Em (100 * z.1) x.o[w]! z.2.1 T)) (.replicate (100 * nm) 0)
  tab 3200 fun k => sum (2 * nm) fun m => let t := T[50 * m + k / 64]!; if t = 0 then 0 else t * (G.P.img (m / 2))[64 * (m % 2) + k % 64]!
def last (L : Nat) (l : List (Dy ι)) (v : F) : XP Front := test (l.all (·.done)) fun _ =>
  (rounds (fun _ => sumr id) L 0 (v + lsum l (·.pubs wd))).bind fun s => let E := eqL s.1; let U := l.map (·.form E)
  .pure ⟨s.2, s.1.toArray, tab 1600 fun n => lsum U (·[128 * (n / 64) + n % 64]!), tab 1600 fun n => lsum U (·[128 * (n / 64) + 64 + n % 64]!)⟩
/-- The items of one program; c is the first site. -/
structure Grp (ι : Type) where
  G : Prog
  its : Array ι
  c : Nat
namespace Grp
variable (g : Grp ι)
def bat : Bool := 2 < g.its.size
def s : Nat := if g.bat then (g.G.P.ncall + 63) / 64 * 64 else g.G.P.ncall
def len : Nat := g.its.size * g.s
def mk1 (its : Array ι) (c : Nat) (nu : V) (w : Option (Array V)) (r : List F) : Dy ι := let al := g.G.alias w
  ⟨⟨g.G, g.bat, its, c, g.s, nu, al⟩, g.G.start al nu, r, #[], 0⟩
def units (th : V) (et : F) (r : List F) : List (Dy ι) := let nu := fun s => tab g.G.P.nr fun j => s * th[j]!
  if g.bat then [g.mk1 g.its g.c (nu et) none r] else
  let e := eqL r; g.its.toList.zipIdx.map fun z => let nu := nu (et * e[z.2]!); g.mk1 #[z.1] (g.c + z.2 * g.s) nu (wd z.1 nu) []
end Grp
def maxL (l : List Nat) : Nat := l.foldr max 0
def front (gs : List (Grp ι)) (L : Nat) : XP Front :=
  let RB := maxL (gs.map fun g => lg g.G.P.nr); let GB := lg gs.length; let IB := maxL (gs.map fun g => lg g.its.size)
  test (RB + GB + IB ≤ 32) fun _ => round 10 (RB + GB + IB) 0 0 fun co =>
  let th := pwt (co[·]!) 1 RB; let et := pwt (co[RB + ·]!) 1 GB
  (levels 5 (gs.zipIdx.flatMap fun z => z.1.units wd th et[z.2]! ((List.range (lg z.1.its.size)).map (co[RB + GB + ·]!))) 0).bind fun s =>
  last wd L s.1 s.2
/-- Batched groups take the first sites. -/
def groups (zs : List (Prog × Array ι)) : List (Grp ι) := let x : List (Grp ι) := (zs.filter (0 < ·.2.size)).map fun z => ⟨z.1, z.2, 0⟩
  let s := fun (b : Bool) (l : List (Grp ι)) => ((l.filter (·.bat == b)).map (·.len)).sum
  x.zipIdx.map fun z => {z.1 with c := (if z.1.bat then 0 else s true x) + s z.1.bat (x.take z.2)}
def sites (gs : List (Grp ι)) : Nat := maxL (gs.map fun g => g.c + g.len)
end ByteValidator.SealFront
