import LinkTest.OuterLevels
import LedgerSpec.Derivations
import LedgerSpec.TickHistory
/-! Rows of the small circuit; the load test is in LoadTest.lean. -/
namespace PrimeDesign.CircuitLink
abbrev O := Obj (histFile cf)
/-- A header: type (8 to 18; 1 to 7 number the objects of builders), three integers, five words. -/
structure Hd where (t i j k : K) (a b c d e : W)
def Hd.words (x : Hd) : List W := [w4 x.t x.i x.j x.k, x.a, x.b, x.c, x.d, x.e]
def Hd.obj (x : Hd) : O := let i := x.i.toNat; let j := x.j.toNat; let a := swap x.a; let b := swap x.b
  let c := swap x.c; let d := swap x.d; let e := swap x.e
  match x.t.toNat with
  | 8 => .seg a i j b c | 9 => .secret a c j d
  | 10 => .clearHd c a i j b | 11 => .liveHd c i b | 12 => .sph c a e b d i | 13 => .ouh a b i | 14 => .act b (.ofNat 72 (i + 2 ^ 64 * j)) c
  | 15 => .stamp b c | 16 => .auths d e c | 17 => .range c | 18 => .bun b d c | _ => .range 0
/-- What rows take for granted of a child's header. -/
def Hd.Fit (x : Hd) : Prop := let i := x.i.toNat < 2 ^ 20; let j := x.j.toNat < 2 ^ 20
  match x.t.toNat with | 11 => i | 8 => i ∧ j ∧ x.k = 0 ∧ x.d = 0 ∧ x.e = 0 | 9 => x.b ≠ 0 ∧ x.a = x.b | 10 => i ∧ j ∧ x.d ≠ 0 ∧ x.c = x.d | _ => True
structure HF where (t i j k : Form) (a b c d e : Dv)
def HF.val (y : Tab) (x : HF) : Hd := ⟨ev y x.t, ev y x.i, ev y x.j, ev y x.k, x.a.val y, x.b.val y, x.c.val y, x.d.val y, x.e.val y⟩
variable (X : Ctx)
def out (o x : HF) : G Unit := chk (X.e o.t x.t && X.e o.i x.i && X.e o.j x.j && X.e o.k x.k && X.ed o.a x.a && X.ed o.b x.b && X.ed o.c x.c && X.ed o.d x.d && X.ed o.e x.e)
/-- Names Y, D, L, R and the words under them; extra: mem Y + mem D = mem L + mem R + words. -/
structure Sm where (Y D L R : Dv) (yw xw : List Dv)
def sums (k : Kind) : G Sm := do
  let d := if 255 < X.one then 3 else 9; let a ← pair X d k; let b ← pair X d k; let p := if d = 3 then a else b; let r := if d = 3 then b else a
  pure ⟨p.1, p.2.1, r.1, r.2.1, p.2.2, r.2.2⟩
def extra (s : Sm) (l : List Dv) : G Unit := if 255 < X.one then netG X (s.xw ++ l ++ .replicate (5 - l.length) d0) s.yw else netK X 1 (s.xw ++ l ++ .replicate (1 - l.length) d0) s.yw
def dg (rk : Dv) (t : Option Dv) (p q : Dv) : G Dv := do nzd X p; nzd X q; let g ← gate X (p.add q); pure (← hh X .dg [some rk, t, some (p.add g.2), some (q.add g.2)]).2
def spendRoot (l _r o : HF) : G Unit := do
  let s ← sums X .act; let e := X.cw (eps X.z .act); eqd X s.D e; eqd X s.L e; eqd X s.R e
  let q ← hh X .pk [none, none]; eqd X q.2 l.d
  let al ← hh X .sp [none, some l.c]; let rk ← hh X .rk [some al.2, some q.1[0]!]
  extra X s [← dg X rk.2 none l.a l.e]; out X o ⟨X.k 14, l.i, [], [], d0, l.b, s.Y, d0, d0⟩
def gather (l r o : HF) : G Unit := do
  let s ← sums X .wd; eqd X s.L l.c; eqd X s.R r.c; extra X s []; eqd X l.b r.b; out X o ⟨X.k 15, [], [], [], d0, l.b, s.Y, d0, d0⟩
def head : G (HF × Dv) := do
  let q ← hh X .hd (.replicate 6 none); let t := q.1[0]!; pure (⟨t.a, t.b, t.c, t.d, q.1[1]!, q.1[2]!, q.1[3]!, q.1[4]!, q.1[5]!⟩, q.2)
def File.pub (f : File) : Dv := ⟨col f.out[0]!, col f.out[1]!, col f.out[2]!, col f.out[3]!⟩
def File.root (f : File) (i : Nat) : Dv := ⟨col f.kid[4 * i]!, col f.kid[4 * i + 1]!, col f.kid[4 * i + 2]!, col f.kid[4 * i + 3]!⟩
/-- Types of the children (0: none) and the program. -/
structure Rule where (tl tr : K) (run : Ctx → HF → HF → HF → G Unit)
end PrimeDesign.CircuitLink
