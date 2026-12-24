import LedgerRules.Wallet
/-! Kit for traces against R and apply. Words are naturals, H a 60-bit mixer (no security claim). -/
open LedgerRules LedgerRules.ChainCircuits
namespace Tr
def mx (a x : UInt64) : UInt64 := let y := (a ^^^ x) * 0x9E3779B97F4A7C15; let y := (y ^^^ (y >>> 29)) * 0xBF58476D1CE4E5B9; (y ^^^ (y >>> 32)) + a * 0x94D049BB133111EB
def mix (a : UInt64) (x : Nat) : UInt64 := if x < 2^62 then mx a x.toUInt64 else mx (mx (mx (mx (a + 1) x.toUInt64) (x >>> 64).toUInt64) (x >>> 128).toUInt64) (x >>> 192).toUInt64
def o : Ops Nat := { H := fun t xs => (mx (xs.foldl mix (mx (mx 7 t.toUInt64) xs.length.toUInt64)) 1 >>> 3 ||| 0x1000000000000000).toNat, num := Int.toNat, lt := (· < ·) }
abbrev A := val o
/-- toy lock: key c = H(kappa, n), born at n <= x -/
def lock : Virt := ⟨true, (1, 1, 0, 0), fun A _ r => A.H 128 [A.H 129 (r.ws ++ r.ns.map A.n)], fun A _ _ _ => (A.z, A.z), fun A _ _ r => (A.cB false, r.ws.headD A.z),
  fun A _ _ r => (A.tt, A.H 129 (r.ws ++ r.ns.map A.n), r.ns.headD (A.cN 0)), fun A _ x r => [(.slot 9, .isT A.tt (A.le (r.ns.headD (A.cN 0)) x))]⟩
def r0 (k : Nat := 0) (n : U := 0) : Row Nat U Bool := ⟨[k], [n], [], []⟩
def P0 : Par := { vt := lock, room := 16, one := false, C := 2, lgE := 2, L := 1, dI := 4, dH := 6, MAX := 2^61, maxN := 5 }
def par (two : Bool) (off : List Ck) : Par := { P0 with own := two, off := off.contains }
def Hs (P : Par) := hGap P P.own 8
abbrev VW := VWit Nat U Bool
abbrev Ps := Pos Nat U Bool
structure Nt where (au bl nk rcm psi : Nat) (v : U) deriving DecidableEq, Inhabited
def kw (P : Par) (au r : Nat) (nk : Nat := au + 1) : Nat := kOf A r (o.H DomainTagNumber.pk [u A P .i_pk_o (owOf A au 0), o.H DomainTagNumber.nk [nk]])
def Nt.cm (P : Par) (n : Nt) : Nat := cmOf A (kw P n.au n.rcm n.nk) n.psi n.v
structure Tx where (b : Body Nat) (h : Nat) (anc : Nat) (vs : List (List (LWit Nat U Bool) × VW)) (ss : List (SWit Nat U Bool))
structure Ch (P : Par) where
  sts : List (St Nat (Win Nat))   -- newest first, one a length
  blks : List (Blk Nat) := []             -- oldest first
  sigs : List (Nat × Nat) := []
  ln : List (List Nat × Int) := [([], 0)]
  ar : List (Anc Nat)                     -- by length
variable {P : Par}

def Ch.new (P : Par) : Ch P := { sts := [genesis o P (Hs P)], ar := (Arch.init o P (Hs P)).ancs }
def Ch.n (c : Ch P) := c.blks.length
def thief := 500
def why (l : Cks Nat U Bool) : String := toString (repr ((l.find? fun c => !(P.off c.1 || c.2.ok)).map (·.1)))
def Ch.add (c : Ch P) (ts : List Tx) (ms : List (Nat × Nat × U) := []) : Except String (Ch P) := do
  let b : Blk Nat := [ts.map fun t => (t.b, t.h, t.anc)]
  let s0 := c.sts.headD (genesis o P (Hs P))
  let (s, ln) ← (applyL o P (Hs P) (lane0 P) (s0, c.ln.headD ([], 0)) b ms).mapError fun e => toString (repr e)
  for t in ts do
    for k in List.range t.b.As.length do
      if !P.off .coverV then match t.vs[k]? with
        | none => throw "coverV"
        | some (l, w) => if (R o P (Hs P) box (.v (t.b.vpub o P t.anc k)) (.v l w)).isNone then
            throw (if l.isEmpty then why (P := P) (V A P (Hs P) (t.b.vpub o P t.anc k) w) else "lift " ++ why (P := P) ((l.take 1).flatMap (Lift A P t.anc) ++ V A P (Hs P) (t.b.vpub o P ((l.getLast?.map (·.low)).getD 0) k) w))
      if !P.off .coverS then match t.ss[k]? with
        | none => throw "coverS"
        | some w => match R o P (Hs P) box (.s (t.b.spub o P k)) (.s w) with
          | none => throw (why (P := P) (S A P box (t.b.spub o P k) w))
          | some q => if !q.all fun x => x.1 ≥ thief || c.sigs.contains x then throw "sSig"
  pure { c with sts := s :: c.sts, blks := c.blks ++ [b], ln := ln :: c.ln, ar := c.ar ++ [⟨s.n, s.fr.root o DomainTagNumber.nd, (Hs P).root o s.hs, (s0.sp o P).root o DomainTagNumber.sp⟩] }
def Ch.to (c : Ch P) (n : Nat) : Except String (Ch P) := (List.range (n - c.n)).foldlM (fun c _ => c.add []) c
def Ch.cut (c : Ch P) (n : Nat) : Ch P := { c with sts := c.sts.drop (c.n - n), blks := c.blks.take n, ln := c.ln.drop (c.n - n), ar := c.ar.take (n + 1) }
def Ch.anc (c : Ch P) (h : Nat) : Nat := (((c.sts[c.n - h]?).bind (·.ancs.head?)).map (·.2)).getD 0
def Ch.sps (c : Ch P) (h : Nat) : List Nat := ((List.range h).filter fun j => P.x j == P.x h).map c.anc
def Ch.path (c : Ch P) (h x : Nat) (late := false) : Path Nat Bool :=
  let ls := (c.blks.take h).map Blk.leaves; let ix := (List.range h).filter fun t => (ls.getD t []).contains x
  let t := (if late then ix.getLast? else ix.head?).getD 0; let l := ls.getD t []
  pathOf o DomainTagNumber.nd P.dI l (l.idxOf x) ++ pathOf o DomainTagNumber.nd P.dH (ls.map (root o DomainTagNumber.nd P.dI)) t
inductive Ac | sp (n : Nt) (th : Nat := 0) | out (au : Nat) (v : U) (s : Nat := 0) | lk (k : Nat) (n : U)
structure Ce where (au : Nat) (as : List Ac) (lo : U := 0) (hi : U := 9)
structure Opt where
  (w : Option U := none) (cap : U := 2) (fee : U := 1) (vbal till : U := 0) (coin lane : Nat := 0) (branch : U := 1) (chg : Option Nat := none) (memo : Nat := 0) (bal : Bool := false)
  (ed : Nat → VW → VW := fun _ w => w)
/-- honest-shaped bundle at the anchor of length h; ed edits a witness before its cell word is computed -/
def mk (c : Ch P) (h : Nat) (cs : List Ce) (q : Opt := {}) : Tx := Id.run do
  let st := (c.sts[c.n - h]?).getD (genesis o P (Hs P)); let e : U := .ofNat (P.x h); let n := cs.length
  let all := cs.flatMap (·.as); let hd : Hd Nat := ⟨.ofNat all.length, [], q.vbal, q.branch, q.till, q.coin, q.lane, [q.memo]⟩
  let g0 := (all.findSome? fun | .sp x _ => some (x.cm P) | _ => none); let gr := g0.getD (hd.u o); let rho := o.H DomainTagNumber.r [9, gr]
  let net : U := all.foldl (fun s a => match a with | .sp x _ => s + x.v | .out _ v _ => s - v | _ => s) 0
  let mut prev : Link Nat U Bool := ⟨0, 0, 0, 77, 0, false⟩; let mut ws : List VW := []; let mut ls := []; let mut gs := []; let mut done := false
  for (x, k) in cs.zipIdx do
    let zp := List.replicate (P.dI + P.dH) (false, 0); let ow := owOf A x.au 0
    let mut ps : List Ps := []
    for a in x.as do
      match a with
      | .sp y th => ps := ps ++ [⟨true, !done, false, y.v, owOf A y.au 0, y.nk, th, y.psi, y.rcm, c.path h (y.cm P), r0⟩]; done := true
      | .out au v s => ps := ps ++ [⟨false, false, false, v, ow, s, 3, kw P au s, 0, zp, r0⟩]
      | .lk k b => ps := ps ++ [⟨false, false, true, 0, ow, 0, 0, 0, 0, zp, r0 k b⟩]
    let on := (List.range P.C).map (fun i => decide (i < ps.length)); ps := ps ++ .replicate (P.C - ps.length) ⟨false, false, false, 0, ow, 0, 0, 0, 0, zp, r0⟩
    let hi := ((Hs P).build o ((c.blks.take h).map (Blk.view o P ·)) (ps.map (·.key A P e))).getD (((Hs P).build o [] []).getD [])
    let w : VW := q.ed k ⟨e, st.fr.root o DomainTagNumber.nd, (Hs P).root o st.hs, ((c.ar[h]?).map (·.sp)).getD 0, alOf o P 0 x.lo x.hi, rho, 9, gr, k == 0, k == 0 && g0.isNone, 99, ps, prev, kw P (q.chg.getD x.au) 99, if k + 1 = n then q.w.getD (net - q.vbal) else 0, if k + 1 = n then q.cap else 0, hi⟩
    let w := if q.bal && k + 1 == n then { w with w := ((ws ++ [w]).flatMap (·.pos) |>.take all.length).foldl (fun s p => if p.sp then s + p.v else s - p.v) (0 - q.vbal) } else w
    let pub : VPub Nat U Bool := ⟨0, k == 0, k + 1 == n, false, 0, 0, 0, on.map (·, 0, 0), if k = 0 then q.vbal else 0, 0, 0, e⟩
    prev := w.link A P pub; ls := ls ++ [prev]; ws := ws ++ [w]; gs := gs ++ (w.pos.take x.as.length).map fun p => (p.g0 A P (Hs P) w.rho w.e, p.g1 A P (Hs P) w.rho w.e)
  let As := ls.map (·.cell A P); let lw := ws.getLast?
  let ws' := ws.zipIdx.map fun (w, k) => ([], if k = 0 then { w with prev := { prev with s := w.prev.s } } else w)
  let b : Body Nat := { hd with As, x := e, pairs := gs, fee := q.fee, cmF := (lw.map fun w => cmOf A w.kF (u A P .i_cmF_A (As.getLastD 0)) (w.w - q.fee)).getD 0 }
  pure ⟨b, h, c.anc h, ws', (cs.zip (ws.zip ls)).map fun (x, w, l) => ⟨x.au, w.al, l.rest A P, .replicate P.C 0, x.lo, x.hi, []⟩⟩
def Ch.as (c : Ch P) (Q : Par) : Ch Q := ⟨c.sts, c.blks, c.sigs, c.ln, c.ar⟩
def Ch.sign (c : Ch P) (au : Nat) (t : Tx) (lo : U := 0) (hi : U := 9) : Ch P := { c with sigs := (au, msgOf A P (t.b.m o P) lo hi) :: c.sigs }
def pkw (P : Par) (au : Nat) : Nat := o.H DomainTagNumber.pk [u A P .i_pk_o (owOf A au 0), o.H DomainTagNumber.nk [au + 1]]
def au0 : Auth := { box with au := fun _ sd => sd }
/-- the model's device on cells [lo, hi) of the plan (cs, t), for the header of wire; returns value leaving -/
def Ch.press (c : Ch P) (cs : List Ce) (t wire : Tx) (lo hi : Nat) (chg : Nat := 100) (tau : Option Nat := none) : Except String (Ch P × Int) := do
  let cells : List (Cell Nat) := (((cs.zip t.vs).zipIdx.drop lo).take (hi - lo)).map fun ((x, _, w), k) =>
    let l := w.link A P (t.b.vpub o P 0 k)
    ⟨(x.as.zip w.pos).map fun (a, p) => match a with
      | .sp y th => ⟨true, ⟨pkw P y.au, y.psi, y.rcm, y.v⟩, th, none⟩ | .out au v s => ⟨false, ⟨pkw P au, p.psi A P w.rho, s, v⟩, 3, none⟩ | .lk k b => ⟨false, ⟨0, 0, 0, 0⟩, 0, some (r0 k b)⟩,
     .replicate P.C 0, 0, w.rho, l.s, w.x1, l.owed, if k + 1 = cs.length then some (pkw P chg, 99, w.w, w.cap) else none⟩
  let q : SReq Nat := ⟨wire.b.toHd, lo, cells, [], tau⟩
  if let some x := (q.cks o P au0 (fun _ q => P.off .dVirt || q.plain) 100).find? fun x => !(P.off x.1 || x.2) then throw (toString (repr x.1))
  pure ({ c with sigs := if tau.isNone then (100, q.msg o P) :: c.sigs else c.sigs }, (q.display o P).net + 1000 * (q.display o P).rest)
/-- victim 100 (notes 0-2), thief 500 (3, 4): 100 each, made in block 1; chain of 3 blocks -/
def world (P : Par) : Except String (Ch P × List Nt) := do
  let c ← (Ch.new P).to 1; let who := [100, 100, 100, 500, 500]
  let t := mk c 1 [⟨500, [.out 100 100 0, .out 100 100 1], 0, 9⟩, ⟨500, [.out 100 100 2, .out 500 100 3], 0, 9⟩, ⟨500, [.out 500 100 4], 0, 9⟩] { vbal := 0 - 502, coin := 7 }
  let c ← c.add [t]; let c ← c.to 3
  pure (c, who.zipIdx.map fun (a, i) => ⟨a, 0, a + 1, i, u A P .i_psi (t.b.pairs.getD i (0, 0)).2, 100⟩)
end Tr
