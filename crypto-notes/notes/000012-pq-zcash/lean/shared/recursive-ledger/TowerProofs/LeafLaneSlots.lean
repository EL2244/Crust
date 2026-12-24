import TowerProofs.SlotPrograms
import TowerProofs.RegisterPrograms
/-! A leaf lane in slot form against its program in byte form. -/
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows
/-- untrusted view numbers: low half, high half, bits, squares; C = call tiles, o = outer index of the public unit -/
structure LP where
  (lo hi C o : Nat)
  (bit fr : Nat → Nat)
def im (VT : Array (Array Q)) (v i : Nat) : Q := (VT.getD v #[]).getD i 0
/-- the embedding of GF(2^64) -/
def emb (VT : Array (Array Q)) (lo : Nat) (a : TowerField.K) : Q := ap VT lo (q2 a 0)
def LP.ok (L : LP) (VT : Array (Array Q)) : Bool := let m := im VT L.lo
  (m 0 = 1 ∧ m 1 * m 63 = m 4 + m 3 + m 1 + 1 ∧ L.lo < 4096 ∧ L.hi < 4096) && (List.range 63).all (fun i => m (i + 1) = m 1 * m i) &&
  (List.range 64).all (fun i => m (64 + i) = 0 ∧ im VT L.hi i = 0 ∧ im VT L.hi (64 + i) = m i) &&
  (List.range 128).all (fun j => L.bit j < 4096 ∧ (List.range 128).all fun i => im VT (L.bit j) i = if i = j then 1 else 0) &&
  (List.range 4096).all fun v => L.fr v < 4096 ∧ (List.range 128).all fun i => im VT (L.fr v) i = im VT v i * im VT v i
def hloc (C h : Nat) : Nat := ((C + h / 4096) * 64 + h / 32 % 64) * 4096 + 20 + h / 2048 % 2 * 16 + h % 32 / 2
/-- the client as the program file numbers its hints -/
def toBin (C : Nat) (W : Client) : Client := ⟨W.cal, fun h i => W.hnt (hloc C h) (64 * (h % 2) + i)⟩
def vl (v : Nat) (l : Fm) : Fm := l.map fun e => (e.1 + v, 1 * e.2)
def wform (C ty a b : Nat) : Fm := if ty = 0 then cw a (if b < 4 then b / 2 else b / 2 - 2) else if ty = 1 then cw a (6 + b / 2) ++ cw a (8 + b / 2) else if ty = 2 then cw a (8 + b / 2) ++ cw a (b / 2) else pl (hloc C a)
variable (L : LP) (VT : Array (Array Q))
def locF (q : Loc) : Option Row := let h := if q.ty = 3 then q.a % 2 else q.b % 2
  if q.ty = 4 ∧ q.bit = 0 ∧ q.a < 3000 then some ⟨[], pl (L.o * 4096 + 52 + (1 + q.a))⟩
  else if q.ty < 4 ∧ q.bit ≤ 64 ∧ (q.b < 4 ∨ q.ty = 0 ∧ q.b < 16) then some ⟨[], vl (if q.bit = 0 then (if h = 0 then L.lo else L.hi) else L.bit (64 * h + (q.bit - 1))) (wform L.C q.ty q.a q.b)⟩ else none
def sqF (l : Fm) : Fm := l.map fun e => (if e.1 = 0 then 0 else (e.1 - 1) / 4096 * 4096 + L.fr ((e.1 - 1) % 4096) + 1, e.2 * e.2)
def Row.add (a b : Row) : Row := ⟨a.ps ++ b.ps, a.c ++ b.c⟩
variable (X : Nat → Option Row)
def li (v : Nat) : Option Fm := (X v).bind fun r => if r.ps = [] then some r.c else none
def linR (c : TowerField.K) : List (Nat × TowerField.K) → Option Row
  | [] => some ⟨[], [(0, emb VT L.lo c)]⟩
  | t :: l => do let a ← X t.1; let r ← linR c l; let k := emb VT L.lo t.2; some (Row.add ⟨a.ps.map fun p => (scale k p.1, p.2), scale k a.c⟩ r)
def termR : List (Bool × V3 × V3) → Option (Row × Row × Row)
  | [] => some (⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩)
  | t :: l => do
    let r ← termR l; let x0 ← li X t.2.1.x; let x1 ← li X t.2.1.y; let x2 ← li X t.2.1.z; let y0 ← li X t.2.2.x; let y1 ← li X t.2.2.y; let y2 ← li X t.2.2.z
    some (if t.1 then (Row.add ⟨[], sqF L x0⟩ r.1, Row.add ⟨[], sqF L x2⟩ r.2.1, Row.add ⟨[], sqF L x1 ++ sqF L x2⟩ r.2.2) else
      (Row.add ⟨[(x0, y0), (x1, y2), (x2, y1)], []⟩ r.1, Row.add ⟨[(x0, y1), (x1, y0 ++ y2), (x2, y1 ++ y2)], []⟩ r.2.1, Row.add ⟨[(x0, y2), (x1, y1), (x2, y0 ++ y2)], []⟩ r.2.2))
def add3 (c : V3) (r : Row × Row × Row) : Option (Row × Row × Row) := do some ((← X c.x).add r.1, (← X c.y).add r.2.1, (← X c.z).add r.2.2)
def tidy (r : Row) : Row := ⟨r.ps.filter fun p => p.1 ≠ [] ∧ p.2 ≠ [], nf r.c⟩
def defR : Op → List (Nat × Option Row)
  | .lin x c ts => [(x, (linR L VT X c ts).map tidy)]
  | .gate 0 n _ _ o c ts => let r := (termR L X ts).bind (add3 X c); [(o.x, r.map fun r => tidy r.1), (o.y, r.map fun r => tidy r.2.1), (o.z, r.map fun r => tidy r.2.2)].take n
  | _ => []
def linkQ (c mask : Nat) : List Nat → Nat → List (Option Row)
  | [], _ => []
  | x :: l, i => if mask.testBit i ∧ i / 4 ≠ 1 then (do some ((← X x).add (← locF L ⟨0, 0, c, i⟩))) :: linkQ c mask l (i + 1) else linkQ c mask l (i + 1)
def rowQ : Op → List (Option Row)
  | .gate 0 .. => []
  | .gate k n _ _ o c ts => let r := ((termR L X ts).bind (add3 X c)).bind fun r => if k = 1 then add3 X o r else some r; [r.map (·.1), r.map (·.2.1), r.map (·.2.2)].take n
  | .call c _ _ _ mask ins => linkQ L X c mask ins 0
  | _ => []
def forms (P : Rows.Prog) : Array (Option Row) :=
  P.ops.foldl (fun X op => (defR L VT (X.getD · none) op).foldl (fun X e => X.setIfInBounds e.1 e.2) X)
    (P.loc.foldl (fun X e => X.setIfInBounds e.1 (locF L e.2)) ((Array.replicate P.nv none).setIfInBounds 0 (some ⟨[], []⟩)))
def leafChk (P : Rows.Prog) (com : Nat → Bool) (G : Prog) (find : Row → Nat) : Bool := let X := forms L G.view P; let R := G.tb.R
  Rows.wf P com && G.wf && L.ok G.view && (G.inb = 6 ∧ G.ct.toList.take P.ct.length = P.ct) &&
  (P.ops.all fun op => (rowQ L (X.getD · none) op).all fun r => match r with | some r => let r := nrm r.ps r.c; R[find r]? = some r | none => false) &&
  (P.xi.flatMap V3.l).zipIdx.all fun x => (li (X.getD · none) x.1).map nf = some (nf (G.fl G.sx x.2))
end TowerProofs.SlotProgramsModel
