import RecursiveNode.HeadGates
/-! The recursive design's steps that collect approvals: the circuit rl, and the circuits null and sgx, whose roots are H_item(ok, .). Leaves for the signature statement S are read with the ideal signature scheme box, and spend authority is the predicate Signed. Key proofs enter by two predicates on (f, kw): lk (the link's leaf holds) and rr (the key proofs verify). -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (sg : W → W → Bool) (d : Nat) (alg : U) (lk rr : W → W → Bool)
/-- rows (active, row, message that it verifies) on (need, mask of used places) -/
def rows (kr msg : W) : List (Bool × Rb W × W) → U → U → Option (U × U)
  | [], n, l => some (n, l)
  | (a, r, m) :: s, n, l => let p := (r.place (val o)).toNat
    if r.shape == (2, 0, 0, d) && sg (r.key (val o)) m && (!a || (r.under (val o) kr).2.ok && m == msg && decide (1 ≤ n) && (decide (p < 64) && !l.toNat.testBit p))
      then rows kr msg s (if a then n - 1 else n) (if a then .ofNat (l.toNat ||| 2 ^ p) else l) else none
/-- the rows on the word x -/
def core (w : Gw W) : Option (U × U) := if (!w.on || w.x == hc o (okC o w.need w.last w.msg w.au)) && (w.on || decide (1 ≤ w.t)) && ((w.on && !w.rs.any (·.1)) || w.au == hc o (polC o d alg w.t w.kr w.hv))
  then rows o sg d w.kr w.msg w.rs (if w.on then w.need else w.t) (if w.on then w.last else 0) else none
def coreC (w : Gw W) : Cs W := okC o w.need w.last w.msg w.au :: polC o d alg w.t w.kr w.hv :: rowC o (w.rs.map (·.2.1))
def gTop (w : Gw W) (y : U × U) : Call W := (DomainTagNumber.it, [hc o (w.out o y), if w.keep && !w.nul then w.ca else zero o])
def k1 : Cfg := ⟨1, 0, 0, 0, 0, false⟩
/-- a leaf: word, S joins, S replaces (the circuit has it for leaf 0 only), S is masked as H_lk(item, kw), the S -/
structure Lf (W : Type) where
  (u kw : W)
  (e rep m : Bool)
  y : SPub W U
  w : SWit W U Bool
def Lf.dl (x : Lf W) : Call W := (1050, [itemS (val o) x.y, x.kw])
def Lf.it (x : Lf W) : W := if x.m then hc o (x.dl o) else itemS (val o) x.y
def Lf.out (x : Lf W) : W := if x.e then (if x.rep then x.it o else sn o x.u (x.it o)) else x.u
structure Rl (W : Type) where
  w : RecursiveRows.Wit W
  (t x : W)
  (s0 s1 : Slot W)
  g : Gw W
  lv : List (Lf W)
  j : List Bool
def Rl.inn (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.u)) w.j
def Rl.out (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.out o)) w.j
def Rl.ok (w : Rl W) (kid : W) (y : U × U) : Bool := w.w.ok o P k1 [kid] && (Step.n k1 [kid] w.w).root o == o.H DomainTagNumber.it [w.t, w.x] && w.s0.ok o true 5 w.t && w.s1.ok o true 5 w.t && w.g.x == w.s0.v &&
  core o sg d alg w.g == some y && (w.inn o).1 == w.s1.v && w.lv.all fun x => (R o P Hs box (.s x.y) (.s x.w)).isSome && (!x.e || y.1 == 0 && w.g.au == x.w.au && w.g.msg == x.w.msg (val o) P x.y)
/-- A leaf u of the link's tree. If the bit e is set, the link word of f and k is paired with u, or replaces u if rep is set too. -/
structure Le (W : Type) where
  (u f k : W)
  (e rep : Bool)
def Le.dl (x : Le W) : Call W := (1050, [x.f, x.k])
def Le.out (x : Le W) : W := if x.e then (if x.rep then hc o x.dl else sn o x.u (hc o x.dl)) else x.u
structure Re (W : Type) where
  w : RecursiveRows.Wit W
  (t x : W)
  s : Slot W
  lv : List (Le W)
  j : List Bool
def Re.inn (w : Re W) := tree o false false w.lv.length (w.lv.map (·.u)) w.j
def Re.out (w : Re W) := tree o false false w.lv.length (w.lv.map (·.out o)) w.j
def Re.ok (w : Re W) (kid : W) : Bool := w.w.ok o P k1 [kid] && (Step.n k1 [kid] w.w).root o == o.H DomainTagNumber.it [w.t, w.x] && w.s.ok o true 5 w.t && (w.inn o).1 == w.s.v && w.lv.all fun x => !x.e || lk x.f x.k
/-- the slot of the state word, the numbers of the layout, the head's variables, the records of the pay file -/
structure Hu (W : Type) where
  s : Slot W
  (d g C : Nat)
  k : W4
  v : CompiledCircuits.Vars W U Bool
  q : List ((W × W) × Bool)
inductive StStep (W : Type)
  | baseStep (s : Step W) | g (w : Gw W) (y : U × U) | r (kid : W) (w : Rl W) (y : U × U) | l (f kw : W) | a (q : List ((W × W) × Bool)) | e (kid : W) (w : Re W) | u (kid : W) (w : Re W) (h : Hu W)
/-- the list of a row leaf -/
def raL (q : List ((W × W) × Bool)) := chain o (zero o) (q.map fun x => (o.H 1051 [x.1.1, x.1.2], x.2))
def Hu.out (h : Hu W) (t : W) : W := if h.v.b 1 then sn o (stU (val o) h.v h.d h.g h.k) t else t
def Hu.ps (h : Hu W) : List ((W × W) × Bool) := (psU h.d h.g).map fun a => ((h.v.w 0, uU (val o) h.v a), h.v.b a)
def raC (q : List ((W × W) × Bool)) : Cs W := (raL o q).2 ++ q.map fun x => (1051, [x.1.1, x.1.2])
def Hu.okC (h : Hu W) (n m : U) : Call W := (1074, [(val o).n2 n m, auU (val o) h.v h.d, h.v.w 0])
def Hu.lkC (h : Hu W) (a : Nat) : Cs W := let k := [h.v.w (a + 2), h.v.w a]; (202, [h.v.w (a + 1), h.v.w a]) :: (DomainTagNumber.kl, k) :: climbC o DomainTagNumber.kn (o.H DomainTagNumber.kl k) (pth h.v (a + 3) h.d)
def Hu.lfC (h : Hu W) (a : Nat) : Cs W := let al := [h.v.w (a + 1), (val o).n2 0 (h.v.n 3)]; let au := auU (val o) h.v h.d; let rk := o.H DomainTagNumber.al al :: (blU h.v h.C a).map (owOf (val o) au)
  (DomainTagNumber.al, al) :: (DomainTagNumber.A, [o.H DomainTagNumber.rk rk, h.v.w (a + 2)]) :: (DomainTagNumber.rk, rk) :: (blU h.v h.C a).map fun b => (DomainTagNumber.ow, [au, b])
def Hu.calls (h : Hu W) (n : Nat) : Cs W := let y := (runU (val o) h.v h.d h.g).2
  h.okC o (h.v.n 0) (h.v.n 1) :: h.okC o y.1 ((val o).bits y.2) :: (1072, [auU (val o) h.v h.d, vU (val o) h.v h.k]) :: (1071, [h.v.w 4, h.v.w 0, (val o).n (h.v.n 3), kU (val o) h.k]) :: polC o h.d 1 (h.v.n 2) (h.v.w 1) (h.v.w 2) ::
  (ups o h.s.v h.s.p).2 ++ raC o h.q ++ raC o (h.ps o) ++ (psU h.d (h.g + 1)).flatMap (h.lkC o) ++ (range n).flatMap fun i => h.lfC o (lfU h.d h.g h.C i)
def Hu.ok (h : Hu W) (w : Re W) : Bool := (h.d == d && h.C == P.C) && h.s.ok o true 5 w.t && (headU (val o) h.v h.d h.g h.k h.s.v).all (·.2.ok) && (h.q.all (fun x => rr x.1.1 x.1.2) && (raL o h.q).1 == h.v.w 3) &&
  w.lv.zipIdx.all fun x => !x.1.e || hdU (val o) h.v && x.1.f == cellU (val o) h.v h.d h.C (lfU h.d h.g h.C x.2) && x.1.k == vU (val o) h.v h.k
/-- the base steps inside -/
def StStep.base : StStep W → List (Step W)
  | baseStep s => [s] | g .. | l .. | a _ => [] | e kid w | u kid w _ => [.n k1 [kid] w.w] | r kid w _ => .n k1 [kid] w.w :: (w.lv.filter (·.e)).map fun x => .s x.y x.w
def StStep.root : StStep W → W
  | baseStep s => s.root o | g w y => if w.nul && !w.keep then zero o else hc o (gTop o w y) | r _ w _ => o.H DomainTagNumber.it [(w.out o).1, w.x]
  | l f kw => o.H DomainTagNumber.it [o.H 1050 [f, kw], zero o] | a q => o.H DomainTagNumber.it [(raL o q).1, zero o] | e _ w => o.H DomainTagNumber.it [(w.out o).1, w.x]
  | u _ w h => o.H DomainTagNumber.it [h.out o (w.out o).1, w.x]
def StStep.own : StStep W → Cs W
  | baseStep _ => [] | g w y => (DomainTagNumber.it, [w.x, w.ca]) :: w.out o y :: gTop o w y :: coreC o d alg w
  | r _ w _ => (DomainTagNumber.it, [w.t, w.x]) :: (DomainTagNumber.it, [(w.out o).1, w.x]) :: (ups o w.s0.v w.s0.p).2 ++ (ups o w.s1.v w.s1.p).2 ++ coreC o d alg w.g ++ (w.inn o).2 ++ (w.out o).2 ++ w.lv.flatMap fun x => [(tsn, [x.u, x.it o]), x.dl o]
  | l f kw => [(DomainTagNumber.it, [o.H 1050 [f, kw], zero o]), (1050, [f, kw])] | a q => (DomainTagNumber.it, [(raL o q).1, zero o]) :: (raL o q).2 ++ q.map fun x => (1051, [x.1.1, x.1.2])
  | e _ w => (DomainTagNumber.it, [w.t, w.x]) :: (DomainTagNumber.it, [(w.out o).1, w.x]) :: (ups o w.s.v w.s.p).2 ++ (w.inn o).2 ++ (w.out o).2 ++ w.lv.flatMap fun x => [(tsn, [x.u, hc o x.dl]), x.dl]
  | u _ w h => (DomainTagNumber.it, [w.t, w.x]) :: (DomainTagNumber.it, [h.out o (w.out o).1, w.x]) :: (tsn, [stU (val o) h.v h.d h.g h.k, (w.out o).1]) :: (ups o w.s.v w.s.p).2 ++ (w.inn o).2 ++ (w.out o).2 ++ (w.lv.flatMap fun x => [(tsn, [x.u, hc o x.dl]), x.dl]) ++ h.calls o w.lv.length
def StStep.calls (s : StStep W) : Cs W := s.own o d alg ++ s.base.flatMap (·.calls o)
def StStep.ok (known : List W) : StStep W → Bool
  | baseStep s => s.ok o P Hs box known
  | g w y => (if w.nul then w.x == zero o else known.contains w.kid && (!(w.on || w.keep) || w.kid == o.H DomainTagNumber.it [w.x, w.ca])) && core o sg d alg w == some y
  | r kid w y => known.contains kid && w.ok o P Hs sg d alg kid y
  | l f kw => lk f kw | a q => q.all fun x => rr x.1.1 x.1.2
  | e kid w => known.contains kid && w.ok o P lk kid
  | u kid w h => known.contains kid && w.ok o P lk kid && h.ok o P d rr w
def valid : List (StStep W) → Bool
  | [] => true
  | s :: r => s.ok o P Hs sg d alg lk rr (r.map (·.root o)) && valid r
/-! The statement: a cell shows its S item, or H_lk(item, kw) if the design gives it a kw. -/
def word2 (K : SPub W U → Option W) (f : Fact W) : Call W := match f with
  | .s y => (match K y with | some k => (1050, [itemS (val o) y, k]) | none => dsC o y) | f => word o f
def unit2 (K : SPub W U → Option W) (fs : List (Fact W)) : W × Cs W := let c := fs.map (word2 o K); let t := full o false (c.map (hc o)); (t.1, fs.map (word o) ++ c ++ t.2)
def els2 (K : SPub W U → Option W) (p : Pack W) : List (W × Cs W) := p.map fun y => unit2 o K (y.1.facts o P y.2.2)
end LedgerRules.RecursiveRows.RecursiveSoundness
