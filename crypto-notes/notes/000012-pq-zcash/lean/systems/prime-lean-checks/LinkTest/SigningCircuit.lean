import LinkTest.LoadTest
/-! The check for the signing circuit sg. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
structure Sn where (avk m top : Dv) (t pl : Form)
def placeF : List (Form × Dv × Dv × Dv) → Form | [a, b, c, d] => add a.1 (add (scl 2 b.1) (add (scl 4 c.1) (scl 8 d.1))) | _ => []
def signedG : G Sn := do
  let q ← hh X .kl [none, none]; let p ← climb X .kn q.2 4
  let a ← hh X .pol [none, some ((outs p).getLastD q.2), none]; let t := a.1[0]!.b; eqd X a.1[0]! ⟨X.k 1, t, [], []⟩; lec X t 16
  let g ← hh X .msg [none, none, some a.2]; sigG X q.1[0]! g.2; pure ⟨a.2, g.1[0]!, g.1[1]!, t, placeF p⟩
/-- One or more links down to c0; their roots, then zeros. -/
def walkG (s : Sn) : G (List Dv) := do
  let u ← unary X 16; eq1 X (u.headD []) []; let p ← linksG X s.avk s.m s.top ((u.take 16).map (add · (X.k 1)))
  let _ ← ((hot u).zip (s.top :: p.map (·.1))).mapM fun x => dot0 X [(x.1, x.2.add (X.cw (hx X.z .c0 [0])))]; pure (p.map (·.2))
def pub (f : File) : G HF := do let o ← head X; eqd X o.2 f.pub; pure o.1
def authOut (o : HF) (A s u : Dv) : G Unit := out X o ⟨X.k 16, [], [], [], d0, d0, A, s, u⟩
def sgIn (on : Bool) (l : HF) (s : Sn) (o h n : Dv) : G Unit :=
  if on then do eqd X o l.e; eqd X h l.d else do eq1 X n.a []; eq1 X n.b s.t; eqd X l.c (X.cw (eps X.z .act))
def sgOut (wk : Bool) (f : File) (l : HF) (s : Sn) (o st : Dv) (lf : Form) : G Unit :=
  if wk then do eq1 X lf []; let y ← oneChunk X .act (← walkG X s); authOut X (← pub X f) y d0 o else do authOut X (← pub X f) l.c st o
def sgApp (on wk : Bool) : App := fun X f => do
  let l ← head X; kidG X f 0 (if on then 16 else 0) l; let s ← signedG X; let o ← h1 X .on [s.avk, s.m]
  let q ← hh X .sg [some s.avk, some s.m, some s.top, none]; let n := q.1[3]!; eqd X n ⟨n.a, n.b, [], []⟩; sgIn X on l.1 s o q.2 n
  le X (X.k 1) n.b; le X n.a s.pl; let p ← plus X s.pl (X.k 1); let lf ← minus X n.b (X.k 1)
  sgOut X wk f l.1 s o (← h1 X .sg [s.avk, s.m, s.top, ⟨p, lf, [], []⟩]) lf
def firstBit (f : File) : Form := (f.rows.findSome? fun r => if r.ps = [(r.c, r.c)] then some r.c.a else none).getD []
def planSg : Plan := ⟨onBit fun _ f => firstBit f, [onBit fun X f => (nth 17 0 X f).headD []], fun ks => [sgApp (ks[1]! = 0) (ks[0]! = 1)]⟩
end PrimeDesign.CircuitLink
