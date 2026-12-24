import Radius
import LedgerRules.HiddenChildVerifierLemmas
/-! The text of a hidden child's verifier with index tags and a mask: its calls as events, the rows that tie them, the check against the table. Column = 256 block + word. -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField
open HiddenVerifierText hiding Qr Ix Sp Text tg colR node gpR nr walk check Gp last ht idF blks shape
/-- three bits: lower node, upper node, columns of the bits (top first); one bit: the node; the last bit of a cap: its column -/
inductive Gp | tri (lo up p q r : Nat) | one (b : Nat) | cap (c : Nat)
def last : List Gp → Nat → Nat
  | .tri _ b .. :: s, _ | .one b :: s, _ => last s b | _, v => v
def ht : List Gp → Nat
  | [] => 0 | .tri .. :: s => ht s + 3 | .one _ :: s => ht s + 1 | .cap _ :: _ => 1
def blks : List Gp → List Nat
  | .tri a b .. :: s => a :: b :: blks s | .one b :: s => b :: blks s | _ => []
def capb : List Gp → Option Nat
  | [] => none | .cap c :: _ => some c | _ :: s => capb s
def shape (d : Nat) : List (Option Bool) := .replicate (d / 3) (some true) ++ if d % 3 = 0 then [] else .replicate (d % 3 - 1) (some false) ++ [none]
def Gp.t : Gp → Option Bool | .tri .. => some true | .one _ => some false | _ => none
/-- ck = the word that holds (j mod 4) 2^d; os = the masked-off bits -/
structure Qr where
  (j c0 idx : Nat) (ck : Option Nat) (cs os : List Nat) (gs : List Gp)
structure Ix where
  alu : Option Nat
  am : Nat
  qs : List Qr
/-- block; second half shown; squeezes; steps that hold tops; ground bits and their block; tree asked -/
structure Sp where
  (b : Nat) (hi : Bool) (sq : List Nat) (cm g gb l : Nat) (ix : List Ix)
structure Text where
  fd : List K
  sp : List Sp
  (nc nw dp : Nat → Nat)
  /-- the mask: step, word, its column; low bits, block of its range test -/
  (mb mi mc jm rg : Nat)
  rows : List RowChecker.Row
/-- kind (1 step, 2 squeeze; 4 column and 5 node are the kinds of the tower), level, height or block, index or step -/
@[irreducible] def tg (k a b i : Nat) : K := .ofNat 64 (i + 4294967296 * (k + 16 * a + 256 * b + rung(0x3320000, 0x3340000)))
def eqL (a b : Kv) : Rq := ([], a ++ b)
def tf (b : Nat) (k : K) : Kv := [(256 * b + 166, 1), (168, k)]
def colR (l : Nat) (p : Kv) : List Nat → Nat → Nat → List Rq
  | [], _, _ => []
  | b :: r, a, v => eqs (256 * b + 176) (256 * v + 184) 4 ++ eqL (tf b (tg 4 l (a + 1) 0)) p :: cst (256 * b + 167) 0x0100001b00000040 :: colR l p r (a + 1) b
def b3 (p q r : Kv) : List Rq := let x := [p, q, r, p, q, r]; [prs p (fx 0 x), prs r (fx 1 x), prs (add q r) (fx 2 x)]
def lb (h b : Nat) : Kv := scl (.twoPow 64 h) (scl i1 [(256 * b + 167, 1), (168, v0)])
def gpR (l : Nat) (z : Kv) : List Gp → Nat → Nat → Kv → List Rq
  | [], _, _, t => [eqL t z]
  | .cap c :: _, _, _, t => [eqL t ((c, 1) :: z), ([(vr c, vr c)], vr c)]
  | .tri lo up p q r :: s, G, v, t => let T := [(256 * lo + 167, 1), (256 * up + 167, 1), (q, c2), (p, c1), (r, c1)]; let u := tf up (tg 5 l (2 * G + 1) 0); let h := ht s
      [([(vr q, [(r, c1)])], T), ([([(p, 1), (168, 5)], T)], [(256 * up + 167, 1), (168, v0), (p, c1)]), eqL (tf lo (tg 5 l (2 * G) 0)) (lb h up ++ u), eqL t ((p, .twoPow 64 (h + 2)) :: (q, .twoPow 64 (h + 1)) :: (r, .twoPow 64 h) :: u)] ++
        b3 (vr p) (vr q) (vr r) ++ eqs (256 * lo + 180) (256 * v + 184) 4 ++ eqs (256 * up + 180) (256 * lo + 184) 4 ++ gpR l z s (G + 1) up u
  | .one b :: s, G, v, t => let u := tf b (tg 5 l (2 * G) 0)
      [([([(256 * b + 167, 1), (168, v0)], [(256 * b + 167, 1), (168, v0 ^^^ c1)])], []), eqL t (lb (ht s) b ++ u)] ++ eqs (256 * b + 180) (256 * v + 184) 4 ++ gpR l z s (G + 1) b u
def pk {α} (d : Nat) (f : α → Kv) (l : List α) (k : Nat) : Kv := (l.zipIdx k).flatMap fun q => scl (.twoPow 64 (q.2 * d)) (f q.1)
def Qr.R (q : Qr) (l d : Nat) (r : List Nat) : List Rq := let p := tf q.c0 (tg 4 l 0 0); let J : K := .ofNat 64 (2 ^ d * q.j); let c : K := .ofNat 64 (2 ^ d * (q.j % 4)); let o := fun i : Nat => (q.os[i]?.map vr).getD []
  cst (256 * q.c0 + 167) 0x0100001b00000040 :: eqL (vr q.idx) (pk 1 vr q.os 0) :: colR l p q.cs 0 q.c0 ++ gpR l (q.ck.elim (CompiledCircuits.ck J) fun w => [(w, 1), (168, c ^^^ J)]) q.gs 0 (q.cs.getLastD q.c0) p ++ q.ck.toList.map (cst · c) ++
  ((List.range q.os.length).flatMap fun i => b3 (o (i / 3 * 3)) (o (i / 3 * 3 + 1)) (o (i / 3 * 3 + 2))) ++ let e := 256 * last q.gs (q.cs.getLastD q.c0) + 184; let u := 256 * r.getD q.j 0
    (capb q.gs).elim (eqs e (256 * r.getD (q.j / 2) 0 + (168 + 4 * (q.j % 2))) 4) fun c => (List.range 4).map fun i => ([(vr c, [(u + 168 + i, 1), (u + 172 + i, 1)])], [(e + i, 1), (u + 168 + i, 1)])
def Qr.cols (q : Qr) : List Nat := List.range' (256 * q.c0 + 176) 4 ++ (q.c0 :: q.cs).flatMap fun b => List.range' (256 * b + 168) 8
def andF (b x : Nat) (y z : Kv) : List Rq := [eqL (vr (256 * b + 188)) (vr x), eqL (vr (256 * b + 189)) y, eqL z (vr (256 * b + 192))]
def rp (k d : Nat) : K := (List.range k).foldr (fun i a => a ^^^ .twoPow 64 (i * d)) 0
def Ix.R (x : Ix) (t : Text) (l d cw : Nat) (r : List Nat) : List Rq := let y := pk d (fun q => tf q.c0 (tg 4 l 0 0 ^^^ .ofNat 64 (2 ^ d * q.j))) x.qs 0; let s := pk d (vr ·.idx) x.qs 0 ++ y
  eqL (vr t.mc) (vr (256 * t.mb + 168 + t.mi)) :: x.alu.elim [eqL s (vr cw)] (andR · cw (x.qs.length * d) s) ++ andF x.am cw (scl (rp x.qs.length d) [(t.mc, 1), (168, .ofNat 64 (2 ^ d - 2 ^ t.jm))]) y ++ x.qs.flatMap (·.R l d r)
def nr (s : Sp) (H : List Nat) : List (List Nat) := if s.cm = 0 then [] else [((s.b :: H).take s.cm).reverse]
variable (t : Text)
/-- rows, blocks read, side conditions; H = steps so far (newest first), R = roots -/
def walk : List Sp → List Nat → List (List Nat) → List Rq × List Nat × Bool
  | [], _, _ => (andF t.rg t.mc (ck (.ofNat 64 (2 ^ 64 - 2 ^ t.jm))) [], [t.rg], true)
  | s :: l, H, R => let R' := R ++ nr s H; let y := walk l (s.b :: H) R'; let n := H.length; let r := R'.getD s.l []; let d := t.dp s.l; let cw := s.sq.flatMap outs
    ((match H with | [] => (List.range 4).map fun i => cst (256 * s.b + 176 + i) (t.fd.getD i 0) | v :: _ => eqs (256 * s.b + 176) (256 * v + 184) 4) ++ call s.b (tg 1 0 0 n) s.hi ++
      (s.sq.zipIdx.flatMap fun q => eqs (256 * q.1 + 168) (256 * s.b + 168) 12 ++ call q.1 (tg 2 0 q.2 n) true) ++ (if s.g = 0 then [] else andR s.gb (256 * s.b + 183) s.g []) ++
      (s.ix.zipIdx.flatMap fun x => x.1.R t s.l d (cw.getD x.2 0) r) ++ y.1,
    s.b :: s.gb :: s.sq ++ (s.ix.flatMap fun x => x.am :: x.alu.toList ++ x.qs.flatMap fun q => q.c0 :: q.cs ++ blks q.gs) ++ y.2.1,
    decide (n < 65536 ∧ s.sq.length ≤ 256 ∧ s.g ≤ 64 ∧ (s.g = 0 ∨ s.hi) ∧ s.ix.length ≤ 8 * s.sq.length ∧ s.l < 16 ∧ t.mi < 8 ∧ t.nc s.l < 256 ∧ (t.sp.map (·.cm)).getD n 0 = s.cm) &&
      s.ix.all (fun x => decide (x.qs.length * d ≤ 64 ∧ (x.alu = none → x.qs.length * d = 64) ∧ t.mb ∈ s.b :: H) && x.qs.all fun q => q.cs.length = t.nc s.l ∧ (q.gs.map Gp.t = shape d ∧ ht q.gs = d ∧ (capb q.gs = none ↔ d % 3 = 0)) ∧ (if d % 3 = 0 then q.j / 2 else q.j) < r.length ∧ q.os.length ≤ d ∧ 2 ^ d * q.j + 2 ^ d ≤ 2 ^ 32) && y.2.2)
/-- THE CHECK: every row of the text is in the table T -/
def check (T : Array RowChecker.Row) (cap : Nat) (find : RowChecker.Row → Nat) (m : Map) : Bool := let y := walk t t.sp [] []
  y.2.2 && y.2.1.all (fun b => 0 < b && m.b b < cap) && (y.1.map raw ++ t.rows).all fun r => (parts (m.r r)).all fun x => T[find x]? = some x
end CompiledCircuits.IndexedVerifierText
