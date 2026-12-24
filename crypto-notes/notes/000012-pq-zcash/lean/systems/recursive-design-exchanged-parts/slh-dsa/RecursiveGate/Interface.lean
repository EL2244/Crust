import RecursiveGate.KeyedBlake3Xof
import RecursiveVerifier.PointerTranscript
import RecursiveVerifier.Shapes
import Region.FoldTableDefs
import RecursiveVerifier.EvaluatorTables
import RecursiveVerifier.WideLayoutStep
import RecursiveVerifier.CarryBlockRows
import LedgerRules.JoinedDerivation
/-! The interface: a registry, acceptance on a log of whole messages, claims, the fold, the good events, what a node's rows give. Definitions only. -/
open Finset Classical
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider
open Rows (D Out)
open ChildLayoutSteps (Cell)
abbrev Asg := ℕ → K
abbrev Sg := List (List K × Cell)
def cD (x : Leaf.Dg) : D := ⟨x.a, x.b, x.c, x.d⟩
def uD (x : D) : Leaf.Dg := ⟨x.a, x.b, x.c, x.d⟩
def xo (c : CompiledCircuits.Cf) (z : Wi) : Cell := fun j => let y := xof c (uD z.1) (ms z) j; ⟨cD y.1, cD y.2⟩
/-- the messages whose calls under c all lie in B -/
def WB (c : CompiledCircuits.Cf) (B : Cu → Prop) : Log Wi Cell := fun e => e.2 = xo c e.1 ∧ let y := top c (uD e.1.1) (ms e.1); ∀ u ∈ y.1 :: y.2, B u
def Rn {α} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f
/-- for each step: it ends its segment; that segment starts with a root -/
def steps (sg : List (ℕ × Bool)) : List (Bool × Bool) := sg.flatMap fun s => Rn ((s.1 + 123) / 124) fun j => (j == (s.1 - 1) / 124, s.2)
/-- places from the root message down to the leaf of X -/
def route (d X : ℕ) : List ℕ := (8 * (X / 2 ^ d) + 4 * (X.testBit (d - 1)).toNat) :: (Rn (d - 1) fun h => 4 * (X.testBit h).toNat).reverse
/-- what defines the two matrix claims of a run; gp = z (narrow), nb + 4 coins (wide) -/
structure Pt where
  (mu al : FF)
  (gp xz rl rw : List FF)
  s : ℕ → FF
noncomputable def cn (G : Sg) (i : ℕ) (o := 0) : FF := el (G.getD i default).2 o
noncomputable def cns (G : Sg) (a n : ℕ) : List FF := Rn n fun i => cn G (a + i)
/-- the fold coins from segment a on -/
noncomputable def rp (G : Sg) (s : Shp) : List Ln → ℕ → List FF
  | [], a => cns G (a + 2) (s.kk + s.mm) ++ cns G (a + 4 + s.kk + s.mm + s.li) s.mh
  | n :: l, a => cns G (a + 2) n.R ++ rp G s l (a + 2 + n.R)
noncomputable def ptP (G : Sg) : Shp ⊕ Shw → Pt
  | .inl s => let n := s.nb + 8; let y := s.zk.toNat; let a := 13 + n + 2 * y; let r := rp G s [] (a + s.k0 + y)
    ⟨cn G 1 ^ 2 ^ (s.nb + 2), cn G (3 + n + y), [cn G 2], cns G 3 n, cns G (4 + n + y) 8, r.take (8 - s.k0) ++ cns G a s.k0 ++ r.drop (8 - s.k0), dE (G.getD (a - 1) default).1⟩
  | .inr w => let n := w.s.nb; let a := 2 * n + 23; let r := rp G w.s w.ls (a + w.l0.R)
    ⟨cn G 1 4 ^ 2 ^ (n + 2), cn G (2 * n + 13), cns G (n + 9) (n + 4), cns G 2 3 ++ cns G 2 (n + 5), cns G (2 * n + 14) 8, r.take (8 - w.l0.R) ++ cns G a w.l0.R ++ r.drop (8 - w.l0.R), dE (G.getD (a - 1) default).1⟩
/-- no seeded level; o = place of a fold coin in its cell -/
noncomputable def cnf (G : Sg) (o a n : ℕ) : List FF := Rn n fun i => cn G (a + i) o
noncomputable def ru (G : Sg) (o : ℕ) : List Ln → Ln → ℕ → List FF
  | [], n, a => cns G (a + 1) n.m
  | U :: l, _, a => cnf G o (a + 2) U.R ++ ru G o l U (a + 2 + U.R)
noncomputable def ptU (w : Shw) (G : Sg) : Pt := let s := w.s; let n := s.nb; let z := s.zk.toNat; let o := min s.gf 1; let a := if s.k0 = 7 then 2 * n + 13 else n + 11 + z; let r := ru G o w.ls w.l0 (a + 10 + z + s.k0 + z)
  ⟨cn G 1 (if s.k0 = 7 then 4 else 0) ^ 2 ^ (n + 2), cn G a, if s.k0 = 7 then cns G (n + 9) (n + 4) else cns G 2 1, if s.k0 = 7 then cns G 2 3 ++ cns G 2 (n + 5) else cns G 3 (n + 8), cns G (a + 1) 8,
    r.take (8 - s.k0) ++ cnf G o (a + 10 + z) s.k0 ++ r.drop (8 - s.k0), dE (G.getD (a + 9 + z) default).1⟩
/-- a region: gp = z, s block coins -/
noncomputable def ptR (w : Shw) (G : Sg) : Pt := let n := w.s.nb; let a := 2; let b := n + 11; let r := rp G w.s w.ls (b + n + 16); let al := cn G b
  ⟨cn G (a - 1) ^ 2 ^ (n + 2), al, cn G a :: cns G (b + 1) (RegionReader.s w.s.rx), cns G (a + 1) (n + 8), cns G (b + 1 + n) 8,
    r.take 2 ++ cns G (b + n + 10) 6 ++ r.drop 2, dE (G.getD (b + n + 9) default).1⟩
noncomputable def pt (G : Sg) (x : Shp ⊕ Shw) : Pt := (Sx.un x).elim (ptP G x) fun w => if w.s.rg then ptR w G else ptU w G
/-- a header with its digest and its run; for a child also the words of v1 (region: and 4 free words), v2 (region: and v3) -/
structure Nm where
  m : List K
  d : D
  G : Sg
  (v1 v2 : List K)
def Nm.id (n : Nm) : ℕ := (n.m.getD 0 0).toNat
def Nm.x (n : Nm) : List K := 1 :: n.d.l ++ [n.m.getD 0 0, n.m.getD 1 0, 0]
/-- key, block file, circuit files; by id: shape, ids of each slot, block and id bits of the accumulator -/
structure Rg where
  key : D
  k : ByteArray
  C : ℕ → ByteArray
  ids : List ℕ
  sh : ℕ → Shp ⊕ Shw
  kids : ℕ → List (List ℕ)
  (nb ib : ℕ → ℕ)
namespace Rg
variable (R : Rg) (B : Log Wi Cell) (i : ℕ) (n : Nm)
def s : Shp := (R.sh i).elim id (·.s)
def ly : Tag.Sh := Sx.ly (R.sh i)
def kl : ℕ → ℕ → List ℕ := (R.sh i).elim (fun _ => kr R.k) fun _ => kw R.k
def n1 : ℕ := R.nb i + 2 + R.nb i + 8 + (5 + R.ib i)
/-- the id has the region; its accumulator has a second value; the region -/
def rg : Bool := (R.s i).rg
def nq : Bool := R.ids.any fun j => R.rg j && j < 2 ^ R.ib i
def rd : ByteArray := (R.ids.find? R.rg).elim .empty fun j => (R.s j).rx
/-- rounds of the fold -/
def np : ℕ := if R.nq i then max (R.n1 i) (RegionReader.n2 R.rd) else R.n1 i
theorem n1_le : R.n1 i ≤ R.np i := by unfold np; split <;> omega
/-- closed tests -/
def Ok : Prop := kOk R.k = true ∧ kwOk R.k = true ∧ ∀ i ∈ R.ids, (0 < i ∧ i < 256 ∧ 12 ≤ R.nb i ∧ 3 * R.np i < 2000 ∧ (R.kids i).length ≤ 64 ∧ (steps (R.ly i).sg).length < 1024 ∧
    (R.nq i → RegionReader.n2 R.rd ≤ R.np i) ∧ (R.rg i → (R.s i).rx = R.rd ∧ R.ib i = 0) ∧ ∀ p ∈ R.kids i, ∀ j ∈ p, R.rg j = R.rg (p.headD 0)) ∧ Sx.Ok (R.sh i) ∧ cOk (R.C i) (R.s i).zb (R.s i).nb = true ∧
  (∀ j, 0 < j → j < 2 ^ R.ib i → ∃ zb nb, nb ≤ R.nb i ∧ cOk (R.C j) zb nb = true) ∧ ∀ p ∈ R.kids i, ∀ j ∈ p, j ∈ R.ids ∧ j < 2 ^ R.ib i ∧ (R.s j).nb ≤ R.nb i ∧ R.nb j ≤ R.nb i ∧ R.ib j ≤ R.ib i
/-- the format is the id in the statement -/
@[reducible] def lay : WholeMessageStep.Lay := ⟨ℕ, fun z => ((ms z).getD 9 0).toNat, R.key, fun i j => ((steps (R.ly i).sg).getD j default).1, fun i j => ((steps (R.ly i).sg).getD j default).2, fun i l => route ((R.ly i).d l), fun i => (R.ly i).w⟩
/-- THE VERIFIER, with true claims -/
noncomputable def V : IOP (List K) Cell (List K) (List K × List K) := Sx.VL (R.kl i) (fun _ => Gm (R.C i)) (R.sh i)
/-- the accumulator of the header m is true; a flat id (ib = 0) has none -/
def Dec (m : List K) : Prop := R.ib i ≠ 0 → dE (m.drop 10) (R.np i) = mle (Rn (R.n1 i) (dE (m.drop 10))) (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C)) ∧
  (R.nq i → dE (m.drop 10) (R.np i + 1) = mle (Rn (RegionReader.n2 R.rd) (dE (m.drop 10))) (Mz (RegionReader.nw R.rd) (RegionReader.s R.rd) (RegionReader.M2 R.rd)))
/-- ACCEPTED ON CALLS OF B -/
def Acc : Prop := n.id ∈ R.ids ∧ w4 n.m 2 = R.key ∧ Pa B [] n.m n.d ∧ R.Dec n.id n.m ∧ ∃ e, R.lay.Acc B n.id (R.V n.id) n.G (n.x, e)
@[reducible] noncomputable def fr : Fr FF Cell := { (R.s i).fr fun q r => mbL (R.kl i q r) with Mg := fun q r => mgL (256 * (R.s i).zb) (Gm (R.C i) q r) }
noncomputable def cf (p : Pt) (q : ℕ) : FF := (if (R.sh i).isRight ∧ (q = 2 ∨ q = 8) then p.al ^ 9 else 1) * (R.fr i).cf p.mu p.al p.xz q
/-- the claims on blocks and glue are true -/
def Tr2 : Prop := let i := n.id; let p := pt n.G (R.sh i)
  dE n.v1 0 = ∑ c ∈ range 64, mle p.rl (fun j => (if (R.sh i).isRight then (wf (R.fr i) ((R.s i).nb - 11)).M p.al p.gp else (R.fr i).M (p.gp.headD 0) p.al p.xz) (j + 256 * c)) * p.s c ∧
  dE n.v2 0 = mle p.rw fun y => ∑ q ∈ range 32, R.cf i p q * mle (p.xz.drop 6) ((R.fr i).Mg q · y)
@[reducible] noncomputable def fx : Fx FF Cell := RegionReader.fx (R.s i).rx (R.fr i)
/-- all claims of the run are true -/
def Tru : Prop := R.Tr2 n ∧ (R.rg n.id → let p := pt n.G (R.sh n.id); let P := R.fx n.id
  dE n.v2 1 = P.V3 (p.gp.headD 0) p.al p.xz p.rl p.gp.tail p.s)
def st : D := (n.G.map fun y => (y.2 0).lo).getLastD R.key
/-- a child as the fold reads it -/
def Kid (p : List ℕ) (n : Nm) : Prop := n.id ∈ p ∧ Pa B [] n.m n.d ∧ R.lay.Run B n.id (steps (R.ly n.id).sg).length n.G (R.st n) ∧ (n.G.headD default).1 = n.x ∧ n.v1.length = 3 + 4 * (R.rg n.id).toNat ∧ n.v2.length = 3 + 3 * (R.rg n.id).toNat
/-- weights of the three claims of a child on the cube of id i: accumulator, block rows, glue -/
noncomputable def wt (j : ℕ) : ℕ → FF := let p := pt n.G (R.sh n.id); let b := R.nb n.id; let a := fun o l => eqT (Rn l fun t => dE (n.m.drop 10) (o + t)); let g := (p.gp.drop ((R.s n.id).nb - 10)).reverse
  t4 (R.nb i + 2) (R.nb i) fun x y z q => if j = 0 then a 0 (b + 2) x * a (b + 2) b y * a (b + 2 + b) 8 z * a (b + 2 + b + 8) (5 + R.ib n.id) q else if j = 1 then
    if (R.sh n.id).isRight then eqT (g.drop 6 ++ g.take 6) x * trunc 64 p.s y * eqT p.rl z * [0, 0, 0, p.al, p.al ^ 2, 1].getD q 0
    else trunc 64 ((R.fr n.id).lag (p.gp.headD 0)) (x / 2 ^ 8) * eqT (p.xz.take 8) (x % 2 ^ 8) * trunc 64 p.s y * eqT p.rl z * [p.al, p.al ^ 2, 1].getD q 0
  else eqT (p.xz.drop 6) x * eqT (p.rw.drop 8) y * eqT (p.rw.take 8) z * if q / 32 = n.id then R.cf n.id p (q % 32) else 0
/-- the claims (value, weight) of a child on the registry's table -/
noncomputable def c1 : List (FF × (ℕ → FF)) := (if R.ib n.id = 0 then [] else [(dE (n.m.drop 10) (R.np n.id), R.wt i n 0)]) ++ [(dE n.v1 0, R.wt i n 1), (dE n.v2 0, R.wt i n 2)]
/-- and on the region's -/
noncomputable def c2 : List (FF × (ℕ → FF)) := let j := n.id; let g := RegionReader.nw R.rd; let p := pt n.G (R.sh j); let P := R.fx j
  (if R.nq j then [(dE (n.m.drop 10) (R.np j + 1), eqT (Rn (RegionReader.n2 R.rd) (dE (n.m.drop 10))))] else []) ++
    if R.rg j then [(dE n.v2 1, P.w3 g (p.gp.headD 0) p.al p.xz p.rl p.gp.tail p.s)] else []
/-- the weights of l at r, under the powers of μ from o on -/
noncomputable def _root_.RecursiveGate.sw (μ : FF) (r : List FF) (o : ℕ) (l : List (FF × (ℕ → FF))) : FF := ∑ j ∈ range l.length, μ ^ (o + j) * mle r (l.getD j 0).2
variable (ks : List Nm)
noncomputable def cl : List (FF × (ℕ → FF)) := ks.flatMap (R.c1 i) ++ ks.flatMap R.c2
def bind : List K := (ks.flatMap fun y => y.v1.drop 3 ++ (R.st y).l ++ (y.m.getD 0 0 ^^^ kmul (y.m.getD 1 0) 256) :: y.v1.take 3) ++ ks.flatMap (·.v2)
/-- pads p under t = (T, k, d) -/
def Pads (p t : List K) : Prop := if (R.s i).zk then t.length = 19 ∧ ∃ y, Pa B [] y (w4 t 15) ∧ Pa B [] p (.of (fun q => (List.range 8).foldl (fun u j => u ^^^ kmul (t.getD (q + j) 0) (y.getD (4 + j) 0)) (y.getD q 0 ^^^ t.getD (11 + q) 0)) 0) else p = [] ∧ t = []
def fn : ℕ := ((R.kids i).map fun p => 11 + 7 * (R.rg (p.headD 0)).toNat).sum + 19 * (R.s i).zk.toNat
@[reducible] def flay : WholeMessageStep.Lay := ⟨Unit, fun _ => (), R.key, fun _ j => (R.fn i - 1) / 124 ≤ j, fun _ _ => false, fun _ _ _ => [], fun _ _ => 0⟩
/-- the fold's verifier accepts from the children's claims to the accumulator of the header m -/
def Fold (m : List K) : Prop := ∃ p t o G a, R.Pads B i p t ∧ wds o = R.bind ks ++ t ∧ (R.flay i).Ex B () ((fld dE ch (dE p) (R.cl i ks).length (R.np i) fun j => ((R.cl i ks).getD j 0).1).andThen .ret) 0 R.key o (wds o) [] false G a ∧
  a.2.1 = Rn (R.np i) (dE (m.drop 10)) ∧ let l := ks.flatMap (R.c1 i); a.2.2 = sw a.1 (a.2.1.take (R.n1 i)) 0 l * eqT (a.2.1.drop (R.n1 i)) 0 * dE (m.drop 10) (R.np i) +
    sw a.1 (a.2.1.take (RegionReader.n2 R.rd)) l.length (ks.flatMap R.c2) * eqT (a.2.1.drop (RegionReader.n2 R.rd)) 0 * dE (m.drop 10) (R.np i + 1)
/-- GOOD EVENT of the fold: digests bind, a true folded claim has true parts -/
def Last : Prop := ¬ sig.Col B ∧ ∀ i ∈ R.ids, ∀ ks m, List.Forall₂ (R.Kid B) (R.kids i) ks → R.Fold B i ks m → R.Dec i m → ∀ y ∈ ks, R.Dec y.id y.m ∧ R.Tru y
noncomputable def VN : IOP (List K) Cell (List K) Ov := if i ∈ R.ids then Sx.VN (R.kl i) (fun _ => Gm (R.C i)) (R.sh i) else .rej
/-- v = the words of THE table decoded from U (Sx.Tb.one) -/
def Tb (U : List (Tab (List K))) (o : Ov) (v : Asg) : Prop := RowsX (R.s i) (R.kl i) (Gm (R.C i)) o.1.1 v ∧ Sx.Tb (R.kl i) U o v (R.sh i)
/-- GOOD EVENT of the step -/
def Step (D : Finset (Wi × Cell)) : Prop := R.lay.Good R.VN (fun i U o => ∃ v, R.Tb i U o v) D
def Named (v : Asg) : Prop := ∃ tr o, (R.lay.fmt.Acc B n.id (ver (R.VN n.id)) [] tr o ∧ coins tr = n.G.map (·.2)) ∧ o.1.1 = n.x ∧ R.Tb n.id (R.lay.fmt.tabs B n.id tr) o v
/-- WHAT A NODE'S ROWS GIVE; F = the columns of the frame ports -/
def Node (F : List ℕ) (w : Asg) (m : List K) : Prop := Pa B [] m (cD (Leaf.d4 w 169)) ∧ CompiledCircuits.FrameRows.ten ((F.map w).drop 4) = ks.map (fun y => y.d.l ++ [y.m.getD 0 0, y.m.getD 1 0]) ∧ (w4 m 2 = R.key →
  List.Forall₂ (R.Kid B) (R.kids i) ks ∧ (∀ y ∈ ks, w4 y.m 2 = R.key ∧ (R.Tru y → ∃ e, R.lay.Acc B y.id (R.V y.id) y.G (y.x, e))) ∧ (ks ≠ [] → R.Fold B i ks m))
end Rg
end RecursiveGate
