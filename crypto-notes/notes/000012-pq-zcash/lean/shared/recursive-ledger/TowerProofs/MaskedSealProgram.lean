import TowerProofs.SmallSealSoundness
import TowerProofs.MaskedFormat
/-! The masked small seal, all of it as one program on values. -/
namespace TowerProofs.ReferenceVerifier
open VP VO IndexMaps Vk
/-- next pad, public part, form on the pads -/
structure PX where
  j : ℕ
  c : Q
  l : List (ℕ × Q)
namespace PX
variable (v : PX)
def ad (x : Q) : PX := { v with c := v.c + x }
def sc (x : Q) : PX := ⟨v.j, x * v.c, v.l.map fun y => (y.1, x * y.2)⟩
/-- a times (the word m plus the next pad) -/
def tk (a m : Q) : PX := ⟨v.j + 1, v.c + a * m, (v.j, a) :: v.l⟩
def on (i : ℕ) (a : Q) : PX := { v with l := (i, a) :: v.l }
def qd (x a : Q) (m : ℕ → Q) : PX := ((v.sc x).tk 1 (m 0)).tk (a + x * x) (m 1)
end PX
namespace VP
def crM : List Q → List Q → PX → VP (List Q × PX)
  | [], rs, v => ret (rs, v)
  | c :: l, rs, v => rcv 2 fun m => ch 1 fun x => crM l (rs ++ [x]) ((v.tk (c + x) (m 0)).tk (c + x * x) (m 1))
def qrM : ℕ → List Q → PX → VP (List Q × PX)
  | 0, rs, v => ret (rs, v)
  | n + 1, rs, v => rcv 2 fun m => ch 1 fun x => qrM n (rs ++ [x]) (v.qd x x m)
def haM (g : ℕ) : ℕ → ℕ → PX → VP (PX × Q × Array Q × Array Q)
  | 0, _, v => rcv 1 fun a => ch g fun r => ret (v.ad (r * a 0), 1, #[r], #[a 0])
  | n + 1, e, v => rcv 2 fun m => ch 1 fun x => (haM g n ((e + 1) / 2) (v.qd x 0 m)).bind fun o => let h := (e + 1) / 2
      ret (o.1, o.2.1 * x, tb e fun i => if i < h then gd o.2.2.1 i else gd o.2.2.1 (i - h) * x, tb e fun i => if i < h then gd o.2.2.2 i * x else gd o.2.2.2 (i - h))
/-- a pad is entry e, against 0 -/
def idle (g e : ℕ) (v : PX) : VP (PX × Q × Array Q × Array Q) := (haM g (lg (e + 1)) (e + 1) { v with j := v.j + 1 }).bind fun o => ret (o.1.on v.j (gd o.2.2.1 e), o.2)
def layM (pre : List Q → Q) : ℕ → List Q → Array Q → PX → VP (List Q × Array Q × PX)
  | 0, c, U, v => ret (c, U, v)
  | l + 1, c, U, v => (crM c [] (v.ad ((sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * pre c))).bind fun p => (idle 0 960 p.2).bind fun o => layM pre l p.1 (back1 U o.2.1 o.2.2.1 o.2.2.2) o.1
def adda (a : Array Q) (l : List (ℕ × Q)) : Array Q := l.foldl (fun a x => a.modify x.1 (· + x.2)) a
def monA : List Q → Array Q
  | [] => #[1]
  | x :: r => let a := monA r; tb (2 * a.size) fun i => if i % 2 = 0 then gd a (i / 2) else x * gd a (i / 2)
end VP
namespace Vk
variable (k : Vk)
def pullA (l : List ℕ) (a : Q × Array Q) : Q × Array Q := l.foldl (fun a i => match k.P.w[i]? with
  | some (KeccakPrograms.Wire.sum c ls _) => let (x, w) := a; let o := gd w i; (x + c * o, adda w (ls.map fun t => (t.2, if t.1 = 1 then o else t.1 * o))) | _ => a) a
def stM (pre : List Q → Q) : ℕ → List Q → Array Q → PX → VP (List Q × Array Q × PX)
  | 0, c, w, v => .ret (c, w, v)
  | l + 1, c, w, v => let p := k.pullA (k.cov (l + 1) 0).toList (0, w); let cu := k.cov (l + 1) 1
      (crM c [] (v.ad (p.1 * pre c))).bind fun y => (idle 1 cu.size y.2).bind fun o => if o.2.1 = 0 then .rej else let t := o.2.1⁻¹
      stM pre l y.1 (adda p.2 ((List.range cu.size).flatMap fun e => let b := t * gd o.2.2.2 e; (cu[e]!, t * gd o.2.2.1 e) :: (k.terms (l + 1) e).map fun q => (q.1, b * gd p.2 q.2))) (o.1.sc t)
end Vk
namespace VO
variable (f : Fmt) (L : Lu)
/-- the eighth coordinate of a pin is its last coin -/
def pvM (w m : ℕ → Q) : Pv := let n := 8 + L.nv; (fun p => if p < L.np then (((List.range n).map fun i => w (pix L.nv i + n * p)).set 16 (f.om p)).set 17 (f.om (p / 2)) else [], m, fun i => m (L.np + i))
def foM (P : Pv) : ℕ → List Q → PX → (ℕ → Q) → VP (List Q × PX × (ℕ → Q))
  | 0, rs, v, a => .ret (rs, v, a)
  | n + 1, rs, v, a => .rcv (if rs = [] then 2 else 2 + L.np) fun m => .ch L.gf fun x => foM P n (rs ++ [x]) (v.qd x x m) fun p => a p + (x + (P.1 p).getD rs.length 0) * if rs = [] then P.2.2 p else m (2 + p)
def arF (a : Array Q) : Fn := fun r D => let G := fT (eqL r) a; sm G.size fun i => gd G i * gd D i
/-- seven padded folds and the eighth; gives coins, last coin, value, pin values, dual weight -/
def f8 (P : Pv) (v : PX) : VP (List Q × Q × Q × (ℕ → Q) × Array Q) := (foM L P 7 [] v P.2.1).bind fun a => if a.2.1.j ≤ 2048 ∧ a.2.1.l.all (·.1 < 2048) then
  .rcv (2 + L.np) fun m => .ch L.gf fun z => .ret (a.1, z, m 0 + z * (a.2.1.c + m 1 + z * m 1), fun p => a.2.2 p + (z + (P.1 p).getD 7 0) * m (2 + p), acc 3072 (a.2.1.l.map fun y => (1024 + y.1, y.2))) else .rej
def opM (Z U : Lu) (r : List Lu) (P : Pv) (F : Fn) (v : PX) : VO := let S := SY f; lift f.X (f8 L P v) fun a => comV f U fun P' => let z := a.1 ++ [a.2.1]
  qryV f L S 0 P z (fun y D => let r := y.drop 8; (1 + a.2.1) * F (a.1 ++ r) D + a.2.1 * arF a.2.2.2.2 r D) a.2.2.1 a.2.2.2.1 (opnV f S Z r U 2 3 [z] P')
end VO
namespace Vs
variable (s : Vs)
/-- client bits short of 7; bits of a unit; the point on a unit; order of the rounds of a layer, its inverse -/
def jj : ℕ := 7 - s.LN
def ub : ℕ := 13 + s.hb - s.jj
def MU : ℕ := 11 >>> (s.hb - 2 - s.jj) + 2
def pu (xr c : List Q) : List Q := ((s.pt xr c).drop 5).take s.ub
def sX : List ℕ := let n := s.LN; [0, 1, 2, n, n + 1, n + 2, n + 3] ++ List.range' 7 (n - 7) ++ List.range' (n + 6 + s.jj) (s.k.LC - s.jj) ++ [n + 4, n + 5] ++ [6, 3, 4, 5].map fun b => if b < n then b else b + 6
def sY : List ℕ := (List.range s.sX.length).map s.sX.idxOf
def prX (c : List Q) : Q := let a := eqA ((pick 0 c s.sY).drop (s.LN + 6)); sm s.k.f.neu (gd a)
/-- blocks of 128 clients that are present; their weight at a client point (low bit first); the table over their units -/
def blk : ℕ := s.k.f.NE
def liv (c : List Q) : Q := let a := eqA (c.drop 7); sm s.blk (gd a)
def hj (xr c : List Q) : Array Q := let a := eqA (c.drop 7); let u := eqA (xr.drop (11 + s.hb)); tb (s.blk * s.NU) fun h => gd a (h / s.NU) * gd u (h % s.NU)
/-- x = words of the statement, y = first coins -/
def headY (x : ℕ → Q) (y : List Q) : VP (List Q × En × PX) := let k := s.k; let g := k.f.gg; let az := k.P.az.toArray; let fa := k.P.fx.toArray; let nf := k.P.fx.length; let nu := monA (y.drop (g + 3)); let n := k.P.w.size; let na := k.P.az.length
  (k.stM (fun c => s.liv (k.unp c)) k.DM (y.take (g + 3)) (acc (n + nf) ((List.range (na + nf)).map fun i => (if i < na then az.getD i 0 else n + (i - na), gd nu i))) ⟨0, 0, []⟩).bind fun o =>
  let p := k.pullA (k.cov 0 0).toList (0, o.2.1); let e := eqA o.1; let pm := tb (4 * k.ni) fun t => sm e.size fun j => if k.nat j / 2 ^ 7 < s.blk then gd e j * SlotProgramsModel.q2 (pubK x (k.ni * k.nat j) t) 0 else 0
  .ret (k.unp o.1, s.ents (k.ord.map (gd p.2)) ((R k.fx.size).map fun i => gd o.2.1 (n + i)),
    o.2.2.ad ((p.1 + sm nf fun i => (fa.getD i ([], [], 0)).2.2 * gd o.2.1 (n + i)) * s.liv (k.unp o.1) + ls k.ord fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub t) => gd p.2 i * gd pm t | _ => 0))
/-- value, coins of the ring switch, claims (point, table over units) -/
structure ResM where
  (v : PX) (sg : Array Q) (t : List (List Q × Array Q))
def hM (n c : Q) (h : Array Q) : Array Q := tb (s.MU + h.size) fun i => if i < s.MU then if i + 1 = s.MU then n else 0 else c * gd h (i - s.MU)
def backM (c : List Q) (E : En) (v : PX) : VP ResM := let n := 1600 * s.k.f.neu
  .rcv 1 fun v1 => (qrM (s.k.LC + 6) [] (v.tk 1 (v1 0))).bind fun b => (layM (fun c => s.liv ((pick 0 c s.sY).take s.LN) * s.prX c) 24 (pick 0 (c ++ b.1) s.sX) (s.mkU E (eqA b.1)) b.2).bind fun y => .ch 0 fun mu =>
  let p := pick 0 y.1 s.sY; let e := eqA (p.drop s.LN); let U := y.2.1
  (qrM (s.PB + 6) [] ((((y.2.2.ad (s.liv (p.take s.LN) * sm n fun i => gd e (i / 25) * s.kb i fun z => gd U (64 * (i % 25) + z))).sc mu).on v.j 1).ad (v1 0 + s.liv c * ls E fun x => if x.2.2 % 2 = 0 then x.1 * s.kb (x.2.2 / 2) (s.mp x.2.1) else 0))).bind fun xi =>
  let xr := pick 0 xi.1 s.κ; let ez := eqA (xr.take 6); let ep := eqA (xr.drop 6); let dm := tb s.nm fun m => sm 64 fun z => gd ez z * s.mp m z; let du := tb 25 fun l => sm 64 fun z => gd ez z * gd U (64 * l + z)
  let ec := eqA ((s.pt xr c).take 5); let TF := tb 32 s.k.f.TF
  .rcv 1 fun a => .ch 0 fun n3 => .rcv 32 fun w => .chv 33 fun sg => let sg := Array.ofFn sg
    .ret ⟨(((xi.2.tk n3 (a 0)).ad (sm 32 fun i => gd ec i * w i)).sc (gd sg 32)).ad (sm 32 fun j => gd sg j * sm 32 fun i => gd TF i * sq j (w i)), sg,
      [(s.pu xr c, s.hM n3 (ls E fun x => if x.2.2 % 2 = 0 then x.1 * ((s.PS (x.2.2 / 2)).elim 0 (gd ep) * gd dm x.2.1) else 0) (s.hj xr c)),
       (s.pu xr (p.take s.LN), s.hM 0 (mu * sm n fun i => gd e (i / 25) * ((s.PS i).elim 0 (gd ep) * gd du (i % 25))) (s.hj xr (p.take s.LN)))]⟩
def wtM (o : ResM) : Fn := fun z D => let b := s.ub; let e := eqA (z.drop b); ls o.t fun x => if ¬ (x.1.length = b ∧ x.2.size ≤ 2 ^ (s.k.f.LN + 16 - s.ub)) then 0 else
  sm 32 fun j => let l := eqL (x.1.map (sq j)); let T := fT (l.drop z.length) D; gd o.sg j * (p2 l z * sm x.2.size fun i => sq j (gd x.2 i) * (gd e (i % e.size) * gd T (i / e.size)))
variable (L U Z : Lu) (r : List Lu)
def allM (P : Pv) (x : ℕ → Q) : VO := .cn (5 + s.k.f.X) (s.LN + s.k.NRB) fun w => lift s.k.f.X ((s.headY x (List.ofFn fun i : Fin (s.k.f.gg + 3 + s.k.NRB) => w (if i < s.k.f.gg then s.k.f.gg - 1 - i else i))).bind fun g => s.backM g.1 g.2.1 g.2.2) fun o => opM s.k.f L Z U r P (s.wtM o) o.v
def schM : List It := .coin (5 + s.k.f.X) (s.LN + s.k.NRB) :: its s.k.f.X (((List.range s.k.DM).flatMap fun i => rr (s.LN + lg ((s.k.cov (s.k.DM - i) 1).size + 1)) ++ [(none, 1), (some 1, 1)]) ++
  (none, 1) :: rr (s.k.LC + 6) ++ (List.replicate 24 (rr (s.LN + s.k.LC + 16) ++ [(none, 1), (some 0, 1)])).flatten ++ (some 0, 1) :: rr (s.PB + 6) ++ [(none, 1), (some 0, 1), (none, 32), (some 0, 33)]) ++ sch s.k.f Z (U :: r) L 0 2
/-- sx = the program for given words of the statement (nx of them). Arguments of 0: words after the statement, statement, coins and words of the pins -/
def tvX (sx : (ℕ → Q) → Vs) (t : ℕ) (F : List (List Q)) : Q := if 4 ≤ t then tb4 (t - 4) F else let a := fun i => (F.getD i []).toArray; let W := a 0; let x := a 1; let w := a 2; let m := a 3
  if run (gd W) ((sx (gd x)).allM L U Z r (pvM s.k.f L (gd w) (gd m)) (gd x)) (s.schM L U Z r) 0 then 0 else 1
def refX (nx : ℕ) : List Ins := let a := L.np * (L.R + L.nv); let b := a + 2 * L.np; let q := s.schM L U Z r
  VO.ins (L.cm s.k.f) 0 ++ .stm 1 b nx :: .lag 0 :: .chk (tabT 0 [vars (b + nx) (VO.len q), vars b nx, vars 0 a, vars a (2 * L.np)]) :: VO.ins q (b + nx)
end Vs
end TowerProofs.ReferenceVerifier
