import TowerProofs.MaskedStateMonad
import TowerProofs.MaskedFormat
/-! The masked reference by sections, and the value statements (HM). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Fmt
variable (f : Fmt)
def T0m (RS : LV) : LV := eql (sl RS 11 (f.LN - 1)) ((f.nU + 3) / 4)
def emT (RS : LV) : Tm := g (f.T0m RS) ((f.nU - 1) / 4) * g (eql (sl RS 9 2)) ((f.nU - 1) % 4)
def ETm (RS : LV) : LV := (R (2 * f.C + f.H)).map fun u => let u := if u < 2 * f.C then 4 * (u / 2) + u % 2 else 4 * f.neu + u - 2 * f.C; g (f.T0m RS) (u / 4 + 1) * g (eql (sl RS 9 2)) (u % 4)
def e7T (rc : LV) : LV := (R (8 * f.nu - 7)).map fun i => g (eqt (sl rc 9 (lg f.nu)) f.nu) (i / 8) * g (eqt (sl rc 6 3)) (i % 8)
def TPT (rc : LV) : LV := (R (2 * f.C + f.H)).map fun u => g (eqt (sl rc 9 (lg f.nu)) f.nu) (u / 2) * (if u % 2 = 0 then g rc (9 + lg f.nu) + 1 else g rc (9 + lg f.nu))
def uM (sg rho rc r : LV) : Tm := tabT f.tab [eqt (sl rho (f.sp - 6) 6), eqt (sl rho (f.sp - 12) 6), eqt (rho.take (f.sp - 12)) ((f.pns + 4095) / 4096), eqt (r.drop 5),
  (eqt [g rc (9 + lg f.nu)]).flatMap fun x => (eqt (r.take 5)).map (x * ·), sg, eqt (rc.take 6), f.e7T rc]
def pwT (rc : LV) : Tm := g (f.e7T rc) (8 * f.nu - 8) * g (eqt (rc.take 6)) 0 * (g rc (9 + lg f.nu) + 1)
def GS : List (List (Option ℕ)) := (f.clm.map (·.2)).eraseDups.mergeSort fun a b => key a ≤ key b
def ksT (t : List (Option ℕ)) : List ℕ := [0, 2, 5, 1, 3, 4, 6, 7].filterMap (t.getD · none)
def cfT (pt : List LV) (eta : LV) (t : List (Option ℕ)) : Tm := prod (dot (f.clm.zipIdx.filterMap fun (u, i) => if u.2 = t then some (g (eqt eta f.clm.length) i, g ((R 48).map (tabT · ((pt.take 8).map fun l => eqt l))) u.1) else none))
  ([0, 2, 5, 1, 3, 4, 6, 7].filterMap fun i => if t.getD i none = none then some (g ((ZT pt).getD i []) 0) else none)
def clM (rho : LV) (al : Tm) (s : LV) : Cl := ⟨0, FP (9 + lg f.neu) rho al [] [], [], [g s 0, g s 1], eqt (sl rho 3 (lg f.neu)) f.neu, sl rho (3 + lg f.neu) 6 ++ rho.take 3⟩
def e1T (po : ℕ) (rho : LV) : Tm := g (eqt (rho.take (f.sp - 11)) (po / 2048 + 1)) (po / 2048)
def bitM (x : ℕ × ℕ × Tm × ℕ) : ℕ × LV := (x.1, (R x.2.1).map fun j => .view (mat fun i => if i = x.2.2.2 + j then 1 else 0) x.2.2.1)
/-- the value of a sealed column c under the key KY, the seven folds zs and the eighth coin -/
def xM (KY zs : LV) (Zm : Tm) (c : LV) : Tm := let ms := (R 16).map fun j => mat fun i => if i / 8 % 8 = j % 8 then f.TF (j / 8 * 16 + i / 64 * 8 + i % 8) else 0
  let c := (R 33).map fun j => ip (KY.drop j) (c.drop 33) (g c j); let a := fun j i => Tm.view (ms.getD j #[]) (g c i)
  let x := ip ((R 128).map fun j => a (j % 8) (j / 8 * 2) + a (8 + j % 8) (j / 8 * 2 + 1)) (eql zs); dot [(Zm, x + g c 32)] x
def cjM (L : List Cl) (NK si xi rc GV : LV) : Tm := let RS := GV.drop 6; let ic := icT RS
  dot ((R 32).map fun j => let m := fun (x : Tm) (a b : LV) => prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1); let x := m 1 (sl rc 2 7) ic
    (m (g si j) ([0, 1, 2, 5, 6, 7].map (g xi)) GV, dot ((x, fr (g NK 1 * g rc 0 * g rc 1) j * (f.emT RS * g ic 7 * g ic 8)) :: (m x (rc.take 2) (ic.drop 7), ip (f.TPT rc) (f.ETm RS) 0 j) ::
      L.zipIdx.map fun (c, l) => (m (m (fr (g NK (l + 2)) j) c.ls (RS.drop 9)) c.lo ic, ip c.eu (f.T0m RS).tail 0 j))))
end Fmt
def unK {Msg : Type} (dK : Msg → ℕ → Q) (ky s : Msg) (j : ℕ) : Q := dK s j + ∑ i ∈ range 5, dK ky (j + i) * dK s (33 + i)
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def RLM (l : ℕ) (c : Cl) (x : ClX Q) : Prop := (∀ r : LV, r.length = 11 → x.U (C.dl r) = C.D (uL l c r) ∧ x.pb (C.dl r) = 0) ∧
  ∀ j < 32, ∀ RS : LV, RS.length = f.LN + 10 → x.w j (C.dl RS) = C.E j c.ls (RS.drop 9) * C.E j c.lo (icT RS) * C.D (ip c.eu (f.T0m RS).tail 0 j)
def Eta (η : List Q) (h : LV) : Prop := (∀ i < 7, η.getD i 0 = C.D (g h i)) ∧ η.getD 7 0 = C.D (g h (f.LN + 16)) ∧
  ∀ GV : LV, GV.length = f.LN + 16 → tenE 0 (eqP (η.drop 8)) (C.dl (GV.drop 7)) = C.D (prod 1 ((List.range' 7 (f.LN + 16 - 7)).map fun j => g GV j + g h j + 1))
/-- for e = plM f P, y = slotM f P TB (dl S), w1 = w1s (nU - 1), A = clms f TB, zc, fl those of mkV, L ky = lvM c (unK dK ky) f q p -/
structure HM (D : Pads) (po : ℕ) (S : LV) (e : PlE Q) (y : SlotE Q) (w1 : List Q → ℕ → Ev Q) (A : Clms Q) (zc : ℕ → List Q → Q) (fl : ℕ → ℕ × List (ℕ × ℕ)) (q : Lv) (L : Msg → LvX Q Cell Msg) : Prop where
  c : ∀ l < 4, ∀ al (rho : LV), rho.length = 9 + lg f.neu + 13 → e.C l (C.D al) ((C.dl rho).drop (9 + lg f.neu)) ((C.dl rho).take (9 + lg f.neu)) =
    C.D (tabT (7 + l) (FP (9 + lg f.neu) rho al [1] (f.cfv l (eqt (sl rho 3 (lg f.neu)) f.neu) (eqt (sl rho (3 + lg f.neu) 6)))))
  W : ∀ l < 4, 0 < l → ∀ al (rho q : LV), rho.length = 9 + lg f.neu + 13 → q.length = 13 → e.W l (C.D al) ((C.dl rho).drop (9 + lg f.neu)) (C.dl q) = C.D (tabT (3 + l) (FP (9 + lg f.neu) rho al (eqt (q.drop 7)) (eqt (q.take 7))))
  fin : ∀ l < 4, ∀ al (rho s : LV), rho.length = 9 + lg f.neu + 13 → s.length = IndexMaps.ns l →
    C.RLM f l (f.clM rho al s) ⟨0, fun r => e.U l (C.D al) ((C.dl rho).drop (9 + lg f.neu)) (C.dl s ++ r), e.w l ((C.dl rho).take (9 + lg f.neu)) (C.dl s), fun _ => 0⟩
  num : A.kv = lg f.clm.length ∧ A.nf = f.fac.length ∧ ∀ i < 8, A.gb i = f.gb ([2, 1, 0, 5, 4, 3, 7, 6].getD i 0)
  gr : ∀ (a : ℕ → LV) (eta : LV) (φ : ℕ × List (ℕ × ℕ) → Q), (∀ i < 8, (a i).length = A.gb i) → eta.length = A.kv → ∑ i ∈ range (2 ^ A.kv), eqT (C.dl eta) i * (zc i (C.dl ((List.range 8).flatMap a)) * φ (fl i)) =
    (f.GS.map fun t => C.D (f.cfT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, eta] eta t) * φ ((ksT t).headD 0, chain D ((ksT t).take 1) (ksT t).tail)).sum
  kap : ∀ (a : ℕ → LV) (eta rho : LV) be, (∀ i < 8, (a i).length = A.gb i) → eta.length = A.kv → rho.length = f.sp →
    ∑ m ∈ range (A.nf + 1), C.D be ^ (m + 1) * y.kt (C.dl eta) (C.dl ((List.range 8).flatMap a)) m (C.dl rho) = C.D (f.kapT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, eta] (pw be (f.fac.length + 2)) rho)
  om : ∀ nu rho : LV, f.sp ≤ nu.length → rho.length = f.sp → y.om ((C.dl nu).take f.sp) (C.dl rho) = C.D (f.omega nu rho)
  U : ∀ t rho rc r : LV, t.length = 2 → rho.length = f.sp → rc.length = 10 + lg f.nu → r.length = 11 →
    y.F (C.dl t).reverse (C.dl rho) (C.dl rc) (C.dl r) = C.D (f.uM (eqt t) rho rc r) ∧ y.pb (C.dl rc) [] (C.dl r) = C.D (f.pwT rc) * C.D (pK (f.pubs S []) r)
  w : ∀ j < 32, ∀ rc RS : LV, rc.length = 10 + lg f.nu → RS.length = f.LN + 10 → y.w (C.dl rc) [] j (C.dl RS) = C.E j (sl rc 2 7) (icT RS) * C.E j (rc.take 2) ((icT RS).drop 7) * C.D (ip (f.TPT rc) (f.ETm RS) 0 j) ∧
    w1 (C.dl rc) j (C.dl RS) = C.E j (sl rc 2 7) (icT RS) * (C.D (g rc 0) * C.D (g rc 1)) ^ 2 ^ j * C.D (f.emT RS * g (icT RS) 7 * g (icT RS) 8)
  lv : ∀ ky, (L ky).R = 8 ∧ (L ky).np = q.np ∧ (L ky).t = q.t ∧ (L ky).nv = f.LN + 9 ∧ q.np ≠ 0 ∧ (L ky).fch = C.c.rd (q.gf + f.X) (· 0)
  pin : ∀ ky, ∃ π, (L ky).pin = C.c.rd (q.gf + f.X) π ∧ ∀ (o : LV) w, o.length = q.np * (f.LN + 1 + 16 - 0) → (∀ i < o.length, w i = C.D (g o i)) → ∀ p < q.np,
    C.Eta f ((L ky).eta (π w) p) ({ f with LN := f.LN + 1 }.ptT 0 0 o p)
  qch : ∀ ky, ∃ π : (ℕ → Q) → (L ky).Q, (L ky).qch = C.c.rd q.gq (fun w => (π w, fun j : Fin ((L ky).np + (L ky).t) => w (if j < (L ky).np then (L ky).t + ((L ky).t + 3) / 4 + j else j - (L ky).np))) ∧
    ∀ (o : LV) (w : ℕ → Q), o.length = q.t + (q.t + 3) / 4 + q.np → (∀ i < o.length, w i = C.D (g o i)) → (qsT q o).length = q.t ∧
      List.Forall₂ (fun x (u : Fin (L ky).c.n) => C.pos (bitM x) = u ∧ ∀ GV : LV, GV.length = f.LN + 16 → (L ky).ge u (C.dl (GV.drop 7)) = C.D (f.geT 7 GV x)) (qsT q o) ((L ky).ps (π w))
  dec : ∀ (KY zs c : LV) Zm, KY.length = 37 → zs.length = 7 → c.length = 38 → mle (C.dl zs ++ [C.D Zm]) ((L (C.enc (C.dl KY))).dec (C.enc (C.dl c))) = C.D (f.xM KY zs Zm c)
  /-- the weights of the pads: x-slots po + c (2048 | po, po + 2048 ≤ 2^sp), places 256 (nU - 1) + c of the row -/
  p1 : ∀ (rho : LV) n c, rho.length = f.sp → c < n → n ≤ 2048 → trunc (2 ^ f.sp) (eqT (C.dl rho)) (IndexMaps.brev f.sp (po + c)) = C.D (f.e1T po rho) * C.D ((eqt (rho.drop (f.sp - 11)) n).toArray.getD c 0)
  p2 : ∀ (GV : LV) n c, GV.length = f.LN + 16 → c < n → n ≤ 256 → trunc (2 ^ (f.LN + 9)) (eqT (C.dl (GV.drop 7))) (256 * (f.nU - 1) + c) = C.D (f.emT (GV.drop 6)) * C.D ((eql (sl GV 7 8) n).toArray.getD c 0)
end Cx
end TowerProofs.ReferenceVerifier
