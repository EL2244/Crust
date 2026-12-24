import LinkTest.LoadCore
import LinkStatement.CallFraming
/-! Gadgets as searches. -/
namespace PrimeDesign.CircuitLink
structure Dv where (a b c d : Form)
def Dv.val (y : Tab) (x : Dv) : W := w4 (ev y x.a) (ev y x.b) (ev y x.c) (ev y x.d)
def Dv.l (x : Dv) : List Form := [x.a, x.b, x.c, x.d]
def Dv.add (x u : Dv) : Dv := ⟨CircuitLink.add x.a u.a, CircuitLink.add x.b u.b, CircuitLink.add x.c u.c, CircuitLink.add x.d u.d⟩
def d0 : Dv := ⟨[], [], [], []⟩
instance : Inhabited Dv := ⟨d0⟩
def col (i : Nat) : Form := [(i, 1)]
def dAt (i : Nat) : Dv := ⟨col i, col (i + 1), col (i + 2), col (i + 3)⟩
def int (a : Form) : Dv := ⟨a, [], [], []⟩
variable (X : Ctx)
def Ctx.k (c : K) : Form := [(X.one, c)]
def Ctx.cw (w : W) : Dv := ⟨X.k (w.extractLsb' 0 64), X.k (w.extractLsb' 64 64), X.k (w.extractLsb' 128 64), X.k (w.extractLsb' 192 64)⟩
/-- The normal form, or (b) a fresh copy. -/
def Ctx.nf (b : Bool) (f : Form) : Form := let f := N X.m f
  if b then (((X.rows X.il (f.take 1)).filterMap fun r => if r.ps = [] then some (add r.c f) else none).find? (·.length = 1)).getD f else f
def Dv.nf (x : Dv) (X : Ctx) (b : Bool) : Dv := ⟨X.nf b x.a, X.nf b x.b, X.nf b x.c, X.nf b x.d⟩
def Ctx.e (a b : Form) : Bool := let f := N X.m (add a b); f = [] || (X.rows X.il (f.take 1)).contains ⟨[], f⟩
def Ctx.ed (x u : Dv) : Bool := X.e x.a u.a && X.e x.b u.b && X.e x.c u.c && X.e x.d u.d
def eq1 (a b : Form) : G Unit := chk (X.e a b)
def eqd (x u : Dv) : G Unit := chk (X.ed x u)
/-- Forms equal to the sum of the products. -/
def Ctx.dot (ps : List (Form × Form)) (c : Form) : List Form := let s := canon X.one X.m ⟨ps, c⟩
  if s.ps = [] then [s.c] else (X.rows X.ib (s.ps.headD default).2).filterMap fun r => if r.ps = s.ps then some (add r.c s.c) else none
def Ctx.has (ps : List (Form × Form)) (c : Form) : Bool := (X.dot ps c).contains []
def Ctx.bit (b : Form) : Bool := X.has [(b, b)] b
def kdot (ps : List (Form × Form)) : G Form := pickAny (X.dot ps []) some
/-- The sum of bit times word is zero. -/
def dot0 (ps : List (Form × Dv)) : G Unit := chk ([Dv.a, Dv.b, Dv.c, Dv.d].all fun j => X.has (ps.map fun p => (p.1, j p.2)) [])
/-- b is 0 if x is. -/
def nzIf (x : Dv) (b : Form) : G Unit := let l := x.l.map (N X.m); chk ((X.rows X.ib l[0]!).any fun r => r.ps.map (·.2) = l ∧ X.e r.c b)
def nzd (x : Dv) : G Unit := nzIf X x (X.k 1)
def by1 (b : Form) (x : Dv) : G Dv := do pure ⟨← kdot X [(b, x.a)], ← kdot X [(b, x.b)], ← kdot X [(b, x.c)], ← kdot X [(b, x.d)]⟩
/-- A bit that some row multiplies by a. -/
def bitOn (a : Form) : G Form := let a := N X.m a
  pickAny (if a = [] then [[]] else (X.rows X.ib a).map fun r => (r.ps.headD default).1) fun b => if X.bit b then some b else none
/-- A bit b and b x. -/
def gate (x : Dv) : G (Form × Dv) := do let b ← bitOn X x.a; pure (b, ← by1 X b x)
/-- n + 1 rising bits, the last 1. -/
def rising : List Form → Bool | a :: b :: l => X.bit a && X.has [(a, add b (X.k 1))] [] && rising (b :: l) | [a] => X.e a (X.k 1) | [] => false
def unary (n : Nat) : G (List Form) := pickAny X.us fun u => if u.length = n + 1 ∧ rising X u then some u else none
def hot (u : List Form) : List Form := List.zipWith add u ([] :: u)
def numF (h : List Form) : Form := h.zipIdx.foldr (fun x s => add (scl (.ofNat 64 x.2) x.1) s) []
def eights {α : Type} : Nat → List α → List (List α) | 0, _ => [] | _, [] => [] | n + 1, l => l.take 8 :: eights n (l.drop 8)
/-- The item at the hot place. -/
def pick1 (l : List (Form × Form)) : G Form :=
  pickAny (((l.take 2).flatMap fun p => (X.rows X.ia (N X.m p.1)).map (fun r => add (r.ps.headD default).2 p.2) ++ [p.2]).find? fun t =>
    (eights l.length l).all fun g => X.has (g.map fun p => (p.1, add p.2 t)) []).toList some
def pick (u : List Form) (it : List Dv) : G Dv := do
  let f := fun j : Dv → Form => pick1 X ((hot u).zip (it.map j)); pure ⟨← f Dv.a, ← f Dv.b, ← f Dv.c, ← f Dv.d⟩
def ikap : K := kinv 0x7800000000000000
/-- A block with this key, control word g + 0x78.. b (b a bit) and message; gives its column and b. -/
def call (key : Dv) (g : K) (m0 m1 : Option Dv) : G (Nat × Form) := next X.ord X.nb fun q => let i := 256 * q
  if X.one / 256 ≤ q && X.ed key (dAt (i + 176)) && X.e (col (i + 166)) [] && m0.all (X.ed · (dAt (i + 168))) && m1.all (X.ed · (dAt (i + 172))) then
    let c := N X.m (add (col (i + 167)) (X.k g)); let b := scl ikap c
    if c = scl 0x7800000000000000 b ∧ X.bit b then some (i, b) else none
  else none
def hs (s : Dv) : List (Option Dv) → G (List Dv × Dv)
  | [] => pure ([], s)
  | [a] => do let r ← call X s 0x100000a00000020 a (some d0); pure ([a.getD (dAt (r.1 + 168))], dAt (r.1 + 184))
  | [a, b] => do let r ← call X s 0x100000a00000040 a b; pure ([a.getD (dAt (r.1 + 168)), b.getD (dAt (r.1 + 172))], dAt (r.1 + 184))
  | a :: b :: l => do
    let r ← call X s 0x100000000000040 a b; let t ← hs (dAt (r.1 + 184)) l; pure (a.getD (dAt (r.1 + 168)) :: b.getD (dAt (r.1 + 172)) :: t.1, t.2)
def hh (t : Tag) (l : List (Option Dv)) : G (List Dv × Dv) := hs X (X.cw (X.z.cv (tags.idxOf t))) l
/-- n path steps above x: side bit, both words, digest, from the bottom up. -/
def climb (t : Tag) (x : Dv) : Nat → G (List (Form × Dv × Dv × Dv))
  | 0 => pure []
  | n + 1 => do
    let r ← call X (X.cw (X.z.cv (tags.idxOf t))) 0x1900000a00000040 none none; eqd X x (dAt (r.1 + 180))
    pure ((r.2, dAt (r.1 + 168), dAt (r.1 + 172), dAt (r.1 + 184)) :: (← climb t (dAt (r.1 + 184)) n))
def adder (a b : Form) : G Nat := let a := N X.m a; let b := N X.m b
  pickAny (X.ax.getD (mixHash (hsh a) (hsh b)) []) fun q => if (q < X.nb ∧ X.one / 256 ≤ q ∧ X.ad) ∧ N X.m (col (256 * q + 188)) = a ∧ N X.m (col (256 * q + 189)) = b then some (256 * q) else none
def band (a b : Form) : G Form := do pure (col ((← adder X a b) + 192))
/-- Sum and carry of a + b + c. -/
def alu (a b c : Form) : G (Form × Form) := do
  let i ← adder X a b; let co := add (col (i + 191)) (scl 2 c); chk (X.bit co); pure (add a (add b (col (i + 190))), co)
def plus (a b : Form) : G Form := do pure (← alu X a b []).1
def minus (a b : Form) : G Form := do pure (← alu X a (add b (X.k (-1))) (X.k 1)).1
def le (a b : Form) : G Unit := do eq1 X (← alu X b (add a (X.k (-1))) (X.k 1)).2 (X.k 1)
def hx (z : Cf) (t : Tag) (l : List W) : W := (md z (z.cv (tags.idxOf t)) l).2
def em (z : Cf) : Nat → W | 0 => hx z .ch (.replicate 16 0) | h + 1 => let v := em z h; hx z .nd [v, v]
def eps (z : Cf) (k : Kind) : W := hx z .list [w4 (lo k.w + 1) 0 0 0, em z 0]
def chunk : G (List Dv × Dv) := hh X .ch (.replicate 16 none)
/-- One level of a pair of lists: nodes with their side bits; gives the next level and the right halves. -/
def level (e : Dv) (pv : List (Form × Dv)) : List (Form × Dv) → G (List (Form × Dv) × List Dv)
  | [] => pure ([], [])
  | [x] => do let r ← hh X .nd [some x.2, none]; dot0 X (pv ++ [(X.k 1, r.1[1]!.add e)]); pure ([(x.1, r.2)], [r.1[1]!])
  | x :: v :: l => do
    let r ← hh X .nd [some x.2, none]; dot0 X ((add v.1 (X.k 1), v.2.add e) :: pv ++ [(X.k 1, r.1[1]!.add e)])
    let t ← level e [(v.1, v.2.add e)] l; pure ((x.1, r.2) :: t.1, r.1[1]! :: t.2)
/-- n levels from height h: for each side, (node below, right half) a level, and the top. -/
def levels (h : Nat) (l : List (Form × Dv)) : Nat → G (List ((Dv × Dv) × Dv × Dv) × Dv × Dv)
  | 0 => do chk (l.length = 2); pure ([], l[0]!.2, l[1]!.2)
  | n + 1 => do
    let r ← level X (X.cw (em X.z h)) [] l; let t ← levels (h + 1) r.1 n
    pure ((((l.headD default).2, r.2.headD d0), (l.getLastD default).2, r.2.getLastD d0) :: t.1, t.2)
def named (k : Kind) (l : List (Dv × Dv)) (top : Dv) : G Dv := do
  let u ← unary X l.length; let r ← pick X u (l.map (·.1) ++ [top])
  let _ ← (u.zip l).zipIdx.mapM fun x => dot0 X [(x.1.1, x.1.2.2.add (X.cw (em X.z x.2)))]
  pure (← hh X .list [some ⟨X.k (lo k.w + 1), numF (hot u), [], []⟩, some r]).2
/-- Two names and all words under them. -/
def pair (d : Nat) (k : Kind) : G (Dv × Dv × List Dv) := do
  let c ← (List.range (2 ^ d + 1)).mapM fun _ => chunk X
  let u ← unary X (2 ^ d - 1); let t ← levels X 0 (([] :: u).zip (c.map (·.2))) d
  pure (← named X k (t.1.map (·.1)) t.2.1, ← named X k (t.1.map (·.2)) t.2.2, c.flatMap (·.1))
/-- A layer of switches on words with their length hints: upper and lower outputs; m switches, the rest pass. -/
def layer (lim : Nat) (f : Bool) : Nat → List (Dv × Nat) → G (List (Dv × Nat) × List (Dv × Nat))
  | m + 1, a :: b :: l => do
    let e := (← gate X (a.1.add b.1)).2; let r ← layer lim (!f) m l; let n := a.2 + b.2 + 1; let c := decide (lim < n); let n := if c then 1 else n
    let p := if (b.2 < a.2) = f then (a.1.add e, b.1.add e) else (b.1.add e, a.1.add e)
    pure ((p.1.nf X (c && f), if f then n else 1) :: r.1, (p.2.nf X (c && !f), if f then 1 else n) :: r.2)
  | _, l => pure (l.take (l.length / 2), l.drop (l.length / 2))
def waks (lim : Nat) : Nat → List (Dv × Nat) → List (Dv × Nat) → G Unit
  | _, [], [] => pure ()
  | _, [a], [b] => eqd X a.1 b.1
  | _, [a, a'], [b, b'] => do let e := (← gate X (a.1.add a'.1)).2; eqd X (a.1.add e) b.1; eqd X (a'.1.add e) b'.1
  | k + 1, a, b => do let s ← layer X lim false (a.length / 2) a; let t ← layer X lim false ((a.length - 1) / 2) b; once (waks lim k s.1 t.1); once (waks lim k s.2 t.2)
  | _, _, _ => chk false
/-- The words of a are those of b, zero words apart. -/
def netG (a b : List Dv) : G Unit := let n := max a.length b.length
  waks X 9 20 (a.map (·, 1) ++ .replicate (n - a.length) (d0, 0)) (b.map (·, 1) ++ .replicate (n - b.length) (d0, 0))
end PrimeDesign.CircuitLink
