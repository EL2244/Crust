import LinkTest.AnchorRows
/-! Reads on gap paths; the id sync. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
/-- One epoch: of nf(mk, e), or of a free word chained on s. -/
def readG (s : Dv) : Option Dv → G (Lk × Dv)
  | some mk => do let k ← look X; let x ← h1 X .nf [mk, int k.e]; gap X x k; pure (k, x)
  | none => do let k ← look X; let q ← hh X .sq [some s, none]; gap X q.1[1]! k; pure (k, q.2)
def readsFrom (mk : Option Dv) (p : Lk × Dv) : List Form → G (List (Lk × Dv))
  | [] => pure []
  | u :: l => do
    let q ← readG X p.2 mk; dot0 X [(add u (X.k 1), q.1.lo.add p.1.hi)]; dot0 X [(add u (X.k 1), (int q.1.e).add (int p.1.n))]; pure (q :: (← readsFrom mk q l))
/-- The first read; hi, e + 1 and (served reads) s of the last live one. -/
structure Rd where (f : Lk × Dv) (hi s : Dv) (n : Form)
def reads (n : Nat) (mk : Option Dv) (s : Dv) : G Rd := do
  let f ← readG X s mk; let u ← unary X n; let o := f :: (← readsFrom X mk f (u.take n))
  let hi ← pick X u (o.map (·.1.hi)); let e ← pick1 X ((hot u).zip (o.map (·.1.n))); lec X f.1.e (EM - 1); lec X e EM
  pure ⟨f, hi, ← pick X u (o.map fun q => if mk.isSome then q.1.hi else q.2), e⟩
/-- cm is in the file that the first read opened. -/
def birth (n : Nt) (r : Rd) : G Unit := do let q ← fileLeaf X; eqd X q.1 n.cm; eqd X q.2.2 r.f.1.root
/-- a is a position under the tree of the anchor q. -/
def underG (a : Dv) (q : Dv × Dv × Dv) : G Unit := do eqd X ((outs (← climb X .ys a 20)).getLastD d0) q.1; notEm X a; eqd X q.2.1 q.2.2
/-- g = 1 needs x ≠ 0. -/
def neIf (g : Form) (x : Dv) : G Unit := let l := x.l.map (N X.m); chk ((X.rows X.ib l[0]!).any fun r => r.ps.map (·.2) = l ∧ X.has [(g, add r.c (X.k 1))] [])
/-- a is the target, or under the tree. -/
def usame (a : Dv) (q : Dv × Dv × Dv) : G Unit := do
  let b ← bitOn X (a.add q.2.2).a; let g := add b (X.k 1); dot0 X [(b, a.add q.2.2)]; neIf X g (a.add (X.cw (hx X.z .em [0])))
  dot0 X [(g, ((outs (← climb X .ys a 20)).getLastD d0).add q.1)]; dot0 X [(g, q.2.1.add q.2.2)]
variable (n : Nat) (l o : HF)
def syncNew : G Unit := do let x ← note X; let r ← reads X n x.mky d0; birth X x r; lvOut X o r.n r.hi x.cm
def syncOld : G Unit := do let x ← note X; let r ← reads X n x.mky d0; eqd X r.f.1.lo l.b; eqd X x.cm l.c; eq1 X r.f.1.e l.i; lvOut X o r.n r.hi x.cm
def readNew : G Unit := do
  let q ← hh X .s0 [none]; let r ← reads X n none q.2; eqd X q.1[0]! (int r.f.1.e); out X o ⟨X.k 8, r.f.1.e, r.n, [], r.f.1.lo, r.hi, r.s, d0, d0⟩
def readOld : G Unit := do let r ← reads X n none l.c; eqd X r.f.1.lo l.b; eq1 X r.f.1.e l.j; out X o ⟨X.k 8, l.i, r.n, [], l.a, r.hi, r.s, d0, d0⟩
/-- One child's header first, the new header last. -/
def Rule.go1 (p : Rule) : App := fun X f => do
  let l ← head X; let s ← here; let o ← head X; eqd X o.2 f.pub; kidG X f 0 p.tl l; chk (p.tr = 0); seek s; p.run X l.1 l.1 o.1
def blkOf (key : Dv) : Nat := 256 * ((List.range X.nb).find? fun q => X.one / 256 ≤ q && X.ed key (dAt (256 * q + 176))).getD 0
def planS (n : Nat) : Plan := let h := fun X : Ctx => blkOf X (X.cw (X.z.cv 1))
  ⟨onBit fun X _ => scl (kinv 3) (add (col (h X + 168)) (X.k 8)), [onBit fun X f => let d := dAt (blkOf X (dAt (blkOf X (dAt (h X + 184)) + 184)) + 184)
    (((X.rows X.ib (N X.m (add d.a (f.root 0).a))).headD ⟨[], []⟩).ps.headD default).1],
   fun ks => [(if ks = [0, 0] then r1 11 (syncOld · n) else if ks = [1, 0] then r0 (syncNew · n) else if ks = [0, 1] then r1 8 (readOld · n) else r0 (readNew · n)).go1]⟩
end PrimeDesign.CircuitLink
