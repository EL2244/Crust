import RecursiveVerifier.NodeText
import RecursiveVerifier.LayerVerifierText
import GenericNodeText.TextStateCheck
import RecursiveGate.VerifierHandOff
/-! The text of a whole node (build and accumulate, with a second accumulator; no tags; at most one region in the registry). Generic in the hash layer, the children's verifiers and all sizes.
    Variables: own header 0.., child j at 1000 (j + 1).., its picks 500 further, 300 the app's root, 304 the bit, 308 the trapdoor key; fresh ones from 99000. -/
namespace GenericNodeText
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText
open CompiledCircuits.FrameRows (xr v4)
/-- row, block and id bits of an accumulator (i = 0: none); q = it has a second value, for the region's matrix with nr row and s block bits -/
structure Dm where
  (g b i : Nat)
  q : Bool
  (nr s : Nat)
def Dm.n1 (d : Dm) : Nat := d.g + d.b + 8 + (5 + d.i)
def Dm.pt (d : Dm) : Nat := if d.q then max d.n1 (22 + d.nr + d.s) else d.n1
def Dm.n (d : Dm) : Nat := if d.i = 0 then 10 else 10 + 3 * (d.pt + 1 + d.q.toNat)
/-- a claim: row point, with skip point z and s_6(z); slot table; slot or id point; block table or point; word point; value -/
structure Cl where
  row : List E
  sk : Option (E × E)
  tb : Option (List E)
  sel : List E
  bt : Bool
  (blk wd : List E)
  v : E
/-- a factor of a weight: point, table, Lagrange basis at z -/
inductive Lw | pt (p : List E) | tab (t : List E) | lag (z : E)
/-- a claim on the region's matrix: lanes, rows, block, word, selector; value -/
structure Cr where
  f : List Lw
  v : E
/-- ids, accumulator, lax rank test, rank floor; the child's shape: wide, with a region, block bits, verifier (owner, rank, key, statement) -/
structure Slot where
  ids : List Nat
  dm : Dm
  (lax wide reg : Bool)
  (flo nb : Nat)
  vf : Nat → Tm → D Tm → List Tm → M RecursiveGate.Vo
/-- the claims on the child's accumulator (header words h), on the block rows, on the glue rows -/
def c0 (d : Dm) (h : List Tm) : Cl := let p := els (h.drop 10) d.n1; ⟨p.take d.g, none, none, p.drop (d.g + d.b + 8), false, (p.drop d.g).take d.b, (p.drop (d.g + d.b)).take 8, el (h.drop 10) (3 * d.pt)⟩
def c1 (wide : Bool) (nb : Nat) (y : RecursiveGate.Vo) : Cl := let q := (y.gp.drop (nb - 10)).reverse
  if wide then ⟨q.drop 6 ++ q.take 6, none, some [Z, Z, Z, y.al, y.a2, O], [], true, y.s, y.rl, y.v1⟩ else ⟨y.xz.take 8, some (y.gp.headD Z, y.s6), some [y.al, y.a2, O], [], true, y.s, y.rl, y.v1⟩
def c2 (ids : List E) (y : RecursiveGate.Vo) : Cl := ⟨y.xz.drop 6, none, some y.cf, ids, false, y.rw.drop 8, y.rw.take 8, y.v2⟩
def Dm.cut (d : Dm) : List Nat := [6, 6, d.nr, d.s, 8, 2]
def cuts {α} : List Nat → List α → List (List α) | [], _ => [] | n :: l, r => r.take n :: cuts l (r.drop n)
/-- the claim on the child's second value and that of its region -/
def r0 (d : Dm) (h : List Tm) : Cr := ⟨(cuts d.cut (els (h.drop 10) d.pt)).map .pt, el (h.drop 10) (3 * (d.pt + 1))⟩
def r1 (d : Dm) (y : RecursiveGate.Vo) : List Cr := let b := y.gp.tail.take d.s
  [⟨[.lag (y.gp.headD Z), .tab y.s, .pt (y.xz.take (8 + d.s)), .pt b, .pt y.rl, .tab [y.al, y.a2, O, Z]], g y.vr 0⟩]
/-- the digest fb of n words, as 4 free words; its calls are not read -/
def fbW (n : Nat) : M (List Tm) := do let c := (n + 7) / 8; let v ← fresh 4 fun v => replicate (c + (c + 15) / 16 - 2) (.c v true false 0 []) ++ [.c v true false 4 []]; pure (R 4 fun i => FrameRows.v (v + i))
/-- band; slots; pads; trapdoor call; no adder; tag word of the fold; keys of headers, pads (two), trapdoor call; tau -/
structure Nd where
  (id lo hi : Nat)
  kids : List Slot
  dm : Dm
  (zk tp wide : Bool)
  tw : Nat
  (ka kp kc kt t0 t1 : Dg)
/-- the low 16 bits of w; the others are 0 -/
def lo16 (w : Tm) : M (List Tm) := do
  let v ← fresh 16 fun v => (R 16 fun i => [.d (v + i) (ap (.tst i) [w]), .w (v + i)]).flatten
  let b := R 16 fun i => ap (.bit (v + i)) []; zeros [xr w (lin 0 (R 16 fun i => (.twoPow 64 i, gk b i)))]; pure b
/-- the bit x < y, without an adder -/
def ltW (x y : Tm) : M Tm := do let a ← lo16 x; let b ← lo16 y; fl (fun l i => do let u ← mulk (xr (gk a i) (gk b i)) (xr l (gk b i)); pure (xr u l)) (cs 0) (range 16)
def hdr (d : Dm) (o : Nat) : List Tm := R d.n fun i => FrameRows.v (o + i)
structure Kd where
  j : Nat
  h : D Tm
  y : RecursiveGate.Vo
  m : List Tm
  cl : List Cl
  cr : List Cr
  fb : List Tm
variable (kh : D Tm → List Tm → M (D Tm)) (H : Tm → WideChildren.Hl) (N : Nd)
def ge (x y : Tm) : M Unit := if N.wide then do let l ← ltW x y; zeros [l] else geq x y
def lt (x y : Tm) : M Unit := if N.wide then do let l ← ltW x y; zeros [xr l (cs 1)] else less x y
def kid (x : Slot × Nat) : M Kd := do
  let pk := x.1.ids; let d := x.1.dm; let o := 1000 * x.2 + 1000; let rk := FrameRows.v (o + 1); let id := FrameRows.v o
  note (.s x.2 :: (if pk.length = 1 then [] else R pk.length fun i => .w (o + 500 + i)) ++ [.w (o + 1)])
  zeros (FrameRows.pick id (cs 0) (cs 0) (o + 500) (pk.map (.ofNat 64))); (if x.1.lax then ge N (FrameRows.v 1) rk else lt N rk (FrameRows.v 1)); (if 0 < x.1.flo then ge N rk (c64 x.1.flo) else pure ())
  let h ← kh (mapD cs N.ka) (hdr d o); eqs (v4 (o + 2)).l (v4 2).l
  let y ← x.1.vf x.2 rk (v4 2) (cs 1 :: h.l ++ [id, rk, cs 0])
  let f ← (if x.1.reg then do let f ← fbW (331 + 3 * (y.xz ++ y.rw ++ y.gp).length); let _ ← div O y.s6; pure f else pure []); note [.s x.2]
  pure ⟨x.2, h, y, hdr d o, (if d.i = 0 then [] else [c0 d (hdr d o)]) ++ [c1 x.1.wide x.1.nb y, c2 (R N.dm.i fun b => k (mix pk o (· / 2 ^ b % 2))) y], (if d.q then [r0 d (hdr d o)] else []) ++ if x.1.reg then r1 N.dm y else [], f⟩
/-- the pads, and the words that bind them: T, k, d -/
def pads : M (List E × List Tm) := do
  let p ← news (3 * N.dm.pt); let a ← kh (mapD cs N.kp) p; let t ← vars true (hint 6 15 []); let y ← news 12; let d ← kh (mapD cs N.kc) y
  let _ ← mp (fun q => is (R 8 fun i => (k (gk t (q + i)), k (gk y (4 + i)))) (k (xr (gk y q) (xr (gk a.l q) (gk t (11 + q)))))) (range 4); pure (els p N.dm.pt, t ++ d.l)
/-- a point padded with zeros, or a table on the low n bits and a point above -/
def part (t : Option (List E)) (e p r : List E) (n : Nat) : M (List E) := match t with
  | none => do need (p.length ≤ r.length); pure (eqPad p r)
  | some t => do need (t.length ≤ 2 ^ n ∧ p.length + n ≤ r.length); let a ← dot (t.zip e); pure (a :: eqPad p (r.drop n))
/-- the weight of a claim at the point r -/
def wt (d : Dm) (r e64 e32 b64 : List E) (x : Cl) : M E := do
  let a ← (match x.sk with
    | none => part none [] x.row (r.take d.g) 0
    | some y => do let l ← mp (fun i => div y.2 (y.1 + k (cs (omK i)))) (range 64); let a ← part none [] x.row (r.take 8) 0; let b ← part (some l) e64 [] ((r.take d.g).drop 8) 6; pure (a ++ b))
  let b ← part x.tb e32 x.sel (r.drop (d.g + d.b + 8)) 5; let c ← part (if x.bt then some x.blk else none) b64 (if x.bt then [] else x.blk) ((r.drop d.g).take d.b) 6; let e ← part none [] x.wd ((r.drop (d.g + d.b)).take 8) 0
  prod (a ++ b ++ c ++ e)
/-- sum of e_i prod_(j != i) d_j over the first j + n + 1 places; s, p = sum and product up to place j -/
def lagS (d e : Nat → E) : Nat → Nat → E → E → M E
  | 0, _, s, _ => pure s
  | n + 1, j, s, p => do let s ← dot [(s, d (j + 1)), (p, e (j + 1))]; let p ← (if n = 0 then pure p else mad p (d (j + 1))); lagS d e n (j + 1) s p
/-- the factors at the coordinates r; e = their eq table -/
def fac (e r : List E) : Lw → M (List E)
  | .pt p => part none [] p r 0
  | .tab t => do need (e.length = 2 ^ r.length); part (some t) e [] r r.length
  | .lag z => do let d := fun i => z + k (cs (omK i)); need (e.length = 64 ∧ r.length = 6); let a ← lagS d (g e) 63 0 (g e 0) (d 0); pure [a]
def wr (e r : List (List E)) (x : Cr) : M E := do need (x.f.length = 6); let a ← mp (fun i => fac (e.getD i []) (r.getD i []) (x.f.getD i (.pt []))) (range 6); prod a.flatten
/-- the region's share: the claim c becomes c + u y; mu = the powers left -/
def fold2 (ks : List Kd) (r mu : List E) (c : E) : M (E × List E) := do
  let p := cuts N.dm.cut r; need (N.dm.cut.sum ≤ r.length); let e ← mp (fun i => if N.kids.any (·.reg) ∧ i % 5 < 2 then eqM (p.getD i []) (2 ^ (p.getD i []).length) else pure []) (range 6)
  let u ← mp (fun x => do note [.s x.j]; let a ← mp (wr e p) x.cr; note [.s x.j]; pure a) ks
  let a ← dot (u.flatten.zip mu); let a ← fl (fun a x => mad a x a) a (r.drop N.dm.cut.sum); let y ← elem (hint 8 3 (r.flatMap E.l)); let c ← mad a y c; pure (c, [y])
/-- all claims fold into the accumulator of the own header -/
def fold (ks : List Kd) : M Unit := do
  let d := N.dm; let Y := H (xr (c64 N.tw) (sc 4096 (xr (FrameRows.v 1) (sc 1048576 (FrameRows.v 0))))); let t ← Y.start (v4 2); let p ← (if N.zk then pads kh N else pure (ZS d.pt, []))
  let t ← Y.ab t (ks.flatMap (fun x => x.fb ++ x.y.st.l ++ xr (gk x.m 0) (sc 256 (gk x.m 1)) :: x.y.v1.l) ++ ks.flatMap (fun x => x.y.v2.l ++ x.y.vr.flatMap E.l) ++ p.2) false
  let v := ks.flatMap (·.cl.map (·.v)); let w := ks.flatMap (·.cr.map (·.v)); let mu ← pows (Y.ch t) ((v ++ w).length - 1)
  let c ← dot ((v ++ w).zip mu); let o ← WideChildren.sr Y false p.1 t c; let r := o.1; let q := r.take d.n1
  let e64 ← eqM (((q.take d.g).drop 8).take 6) 64; let e32 ← eqM ((q.drop (d.g + d.b + 8)).take 5) 32; let b64 ← eqM (((q.drop d.g).take d.b).take 6) 64
  let u ← mp (fun x => do note [.s x.j]; let a ← mp (wt d q e64 e32 b64) x.cl; note [.s x.j]; pure a) ks
  let a ← dot (u.flatten.zip mu); let a ← fl (fun a x => mad a x a) a (r.drop d.n1); let z ← (if d.q then fold2 N ks r (mu.drop v.length) o.2.1 else do need w.isEmpty; pure (o.2.1, []))
  let y ← elem (hint 7 3 (r.flatMap E.l)); is [(a, y)] z.1; need (0 < d.i); eqs ((hdr d 0).drop 10) ((r ++ y :: z.2).flatMap E.l)
def tp : M Unit := do
  let b := ap (.bit 304) []; note (R 9 fun i => .w (if i < 5 then 300 + i else 303 + i)); let y ← call 98 (cs 0) 33 27 true (v4 308) (mapD cs N.kt) ⟨cs 255, cs 0, cs 0, cs 0⟩
  zeros (zipWith (fun p q => ap .gate [xr p q, ap .not [b]]) (v4 6).l (v4 300).l ++ zipWith (fun p q => ap .gate [xr p (cs q), b]) y (N.t0.l ++ N.t1.l))
/-- gives the own digest and the children; a leaf's accumulator has the point 0 -/
def node : M (D Tm × List Kd) := do
  note ([2, 3, 4, 5, 1, 0].map .w); zeros [xr (FrameRows.v 0) (c64 N.id)]; ge N (FrameRows.v 1) (c64 N.lo); ge N (c64 N.hi) (FrameRows.v 1)
  let ks ← mp (kid kh N) N.kids.zipIdx; (if N.kids.isEmpty then zeros (((hdr N.dm 0).drop 10).take (3 * N.dm.pt)) else fold kh H N ks); let h ← kh (mapD cs N.ka) (hdr N.dm 0); (if N.tp then tp N else eqs (v4 6).l (v4 300).l); pure (h, ks)
def run := (node kh H N).run { nv := 99000 }
/-- as the ports of the frame: the app's root; for each child root, digest, id, rank -/
def ports (ks : List Kd) : List Tm := (v4 300).l ++ ks.flatMap fun x => (q4 x.m 6).l ++ x.h.l ++ [gk x.m 0, gk x.m 1]
/-- THE TEST of a node's rows T; pc = columns of the ports; p, L are advice -/
def check (T : Array RowChecker.Row) (cap : Nat) (pc : List Nat) (p : Prog) (L : Lay) : Bool := let y := run kh H N; chkS T (index T).find cap y.2 (y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) (ports y.1.2) pc p L
end GenericNodeText
