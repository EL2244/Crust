import LinkStatement.ProofHeaders
import LinkTest.PlanLoading
/-! The port test on node rows. -/
namespace PrimeDesign.CircuitLink.Entry
/-- A hint: wires, constants, the picks' rows. -/
def facts (f : File) : List KR := let l := f.rows.flatMap (·.ks)
  let m := l.filter fun r => r.c = [] ∧ r.ps.length = 1 ∧ r.ps.all fun p => p.2.length = 1 ∧ p.1.length ≤ 8 ∧ (p.1 ++ p.2).all fun x => x.2 = 1 ∧ x.1 ≠ f.one
  let b := index (m.flatMap fun r => r.ps.flatMap fun p => p.1 ++ p.2) fun x => .ofNat x.1
  m ++ l.filter fun r => r.ps = [] ∧ (r.c.length ≤ 2 ∨ r.c.countP (fun x => !b.contains (.ofNat x.1)) ≤ 1)
def ctx (z : Cf) (f : File) (l : List KR) : Ctx := Ctx.under ⟨z, f.one, f.nb, f.add, f.sig, .replicate (256 * f.nb) none, l.toArray, {}, {}, {}, {}, [], #[]⟩ []
variable (X : Ctx)
def blk (q : Nat) (s a b : Dv) (t f : K) : Bool := let i := 256 * q; let g := f ||| 0x100000000000000
  (q < X.nb ∧ X.one / 256 ≤ q ∧ g.getLsbD 56 ∧ g &&& 0xff000000ff = f) && X.ed s (dAt (i + 176)) && X.ed a (dAt (i + 168)) && X.ed b (dAt (i + 172)) && X.e (col (i + 166)) (X.k t) && X.e (col (i + 167)) (X.k g)
def wf (c : Nat → Nat) (n j : Nat) : Form := if j < n then col (c j) else []
def wv (c : Nat → Nat) (n j : Nat) : Dv := ⟨wf c n j, wf c n (j + 1), wf c n (j + 2), wf c n (j + 3)⟩
def spanG (q c : Nat → Nat) (s : Dv) : List Nat → Bool × Dv
  | [] => (true, s)
  | i :: r => let x := spanG q c (dAt (256 * q i + 184)) r
    (blk X (q i) s (wv c 172 (8 * i)) (wv c 172 (8 * i + 4)) (.ofNat 64 (i / 15)) (if i = 14 then 0x200000040 else if i = 15 then 0x100000040 else if i = 21 then 0x200000028 else 64) && x.1, x.2)
abbrev Jx := Std.HashMap UInt64 (List Nat)
def outs : Jx := index (List.range X.nb) fun q => hsh (N X.m (col (256 * q + 184)))
def maker (o : Jx) (a : Form) : Nat := (o.getD (hsh (N X.m a)) []).headD 0
def back (o : Jx) : Nat → Form → List Nat → List Nat | 0, _, l => l | n + 1, a, l => let q := maker X o a; back o n (col (256 * q + 176)) (q :: l)
/-- Hints: the blocks of the header under d, its parent last. -/
def under (o : Jx) (d : Dv) : Array Nat := let p := maker X o d.a; (back X o 15 (col (256 * p + 168)) (back X o 7 (col (256 * p + 172)) [p])).toArray
def cols (q : Nat → Nat) (j : Nat) : Nat := 256 * q (j / 8) + 168 + j % 8
/-- d is the digest of a header with this id, key and root. -/
def hdrG (q : Nat → Nat) (d : Dv) (id : Form) (key root : Dv) : Bool := let c := cols q
  let a := spanG X q c (X.cw (X.z.cv 64)) (.range 15); let b := spanG X q c (X.cw (X.z.cv 65)) (.range' 15 7)
  a.1 && b.1 && blk X (q 22) (X.cw (X.z.cv 65)) a.2 b.2 0 0xc00000040 && X.ed d (dAt (256 * q 22 + 184)) && X.e (wf c 172 0) id && X.ed (wv c 172 2) key && X.ed (wv c 172 6) root
/-- After the first nonzero word all are zero; the sum is 1; c is the mix. -/
def oneHot (c : Form) : List (K × Form) → Form → Form → Bool
  | [], run, mix => X.e run (X.k 1) && X.e c mix
  | x :: l, run, mix => X.has [(run, x.2)] [] && oneHot c l (add run x.2) (add mix (scl x.1 x.2))
def handC (p : Port) (i : Nat) : Nat := if i < 4 then 256 * p.a + 172 + i else 256 * p.b + 164 + i
def bitsOf (big : List Form) (p : Port) (i : K) : Form := let c := handC p 5
  match big.find? (·.contains (c, 1)) with | some g => ((g.erase (c, 1)).filter (·.2 = i)).map (·.1, 1) | none => X.k 1
def slot (o : Jx) (big : List Form) (key root : Dv) (p : Port) : Bool := let h := wv (handC p) 8; let q := under X o (h 1)
  blk X p.a (X.cw (X.z.cv (66 + p.st))) key (h 0) 0 64 && blk X p.b (dAt (256 * p.a + 184)) (h 4) d0 0 0xa00000028 &&
  oneHot X (wf (handC p) 8 5) (p.ids.map fun i => (i, bitsOf X big p i)) [] [] && hdrG X (q.getD · 0) (h 1) (wf (handC p) 8 5) key root
def port (z : Cf) (f : File) (id : K) (ps : List Port) : Bool := let l := facts f; let X := ctx z f l; let o := outs X; let big := (l.map (·.c)).filter (2 < ·.length)
  let d := wv (f.one + ·) 8 1; let q := under X o d
  f.kid.length / 4 - 1 = ps.length && hdrG X (q.getD · 0) d (X.k id) (f.root ps.length) f.pub && ps.zipIdx.all fun p => slot X o big (f.root ps.length) (f.root p.2) p.1 && p.1.ids.all fun i => N X.m (bitsOf X big p.1 i) ≠ []
end PrimeDesign.CircuitLink.Entry
