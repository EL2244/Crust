import TowerProofs.ReferenceRun
/-! The terms of the reference verifier by name, and the hypotheses on evaluators (HP, HT, HK, HL). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Fmt
variable (f : Fmt)
def FB (c : Cl) (s r : LV) : List LV := (c.F.set 3 (eqt (r.drop 5))).set 4 (s.flatMap fun x => (eqt (r.take 5)).map (x * ·))
def uL (l : ℕ) (c : Cl) (r : LV) : Tm := tabT l (FB c (if l % 3 = 0 then eqt c.ls else [1]) r)
def uK (sb : LV) (a : Cl) (r : LV) : Tm := let F0 := FB a (eqt (a.ls.take 1)) r
  if f.al = [] then tabT f.tab F0 else sum (f.al.zipIdx.map fun (t, j) => tabT t.1 (F0.set 5 ((a.F.getD 5 []).map (· * g sb j))))
def pK (PB : LV) (r : LV) : Tm := dot ((R ((PB.length + 63) / 64)).map fun j => (g (eqt (r.take 5)) j, ip (sl PB (64 * j) 64) (eqt (r.drop 5))))
def icT (RS : LV) : LV := [1, 2, 3, 0, 4, 5, 6, 7, 8].map (g RS)
def T0 (RS : LV) : LV := eql (sl RS (11 + f.gg) (f.LN - 1 - f.gg)) ((f.nU + 3) / 4)
def ET (RS : LV) : LV := (R (2 * f.C + f.H)).map fun u => let u := if u < 2 * f.C then 4 * (u / 2) + u % 2 else 4 * f.neu + u - 2 * f.C; g (f.T0 RS) (u / 4) * g (eql (sl RS (9 + f.gg) 2)) (u % 4)
def NT : ℕ := lg f.neu + f.gg
def FP (n : ℕ) (rho : LV) (al : Tm) (a b : LV) : List LV := [eqt (sl rho (n + 7) 6), [1], eqt (sl rho n 7), a, b, pw al 4, [1], [1]]
def euP (rho : LV) : LV := eqt (sl rho 3 (f.NT - f.gg)) f.neu
def tailCl (v : Tm) (s rho rc rp : LV) : Cl := let n := f.sp; let eu := eqt (sl rc 9 (lg f.nu)) f.nu; let e6 := eqt (rc.take 6); let rs := g rc (9 + lg f.nu); let e := eqt (sl rc 6 3)
  let e7 := (R (8 * f.nu - 7)).map fun i => g eu (i / 8) * g e (i % 8)
  ⟨v, [eqt (sl rho (n - 6) 6), eqt (sl rho (n - 12) 6), eqt (rho.take (n - 12)) ((f.pns + 4095) / 4096), [], [], s, e6, e7], rp, [rs, g e7 (8 * f.nu - 8) * g e6 0 * (rs + 1)],
    (R (2 * f.C + f.H)).map fun u => g eu (u / 2) * (if u % 2 = 0 then rs + 1 else rs), rc.take 9⟩
def ZT (pt : List LV) : List LV := pt.map fun l => l.foldl (fun z x => g z 0 * (x + 1) :: z) [1]
def grT (sb : LV) (pt : List LV) (eta fm : LV) : List (Tm × Tm) := let wc := eqt eta f.clm.length; let T := (R 48).map (tabT · ((pt.take 8).map fun l => eqt l))
  ((f.clm.map (·.2)).eraseDups.mergeSort fun a b => key a ≤ key b).map fun k => let o := [0, 2, 5, 1, 3, 4, 6, 7]; let y := (o.filterMap (k.getD · none)).map (g fm)
    (prod (dot (f.clm.zipIdx.filterMap fun (q, i) => if q.2 = k then some (g wc i, dot (f.al.zipIdx.map fun (a, j) => (g sb j, g T q.1 + g T (a.2.getD i 0))) (g T q.1)) else none))
      (o.filterMap fun i => if k.getD i none = none then some (g ((ZT pt).getD i []) 0) else none), prod (g y 0) y.tail)
def kapT (pt : List LV) (bp rho : LV) : Tm := let n := f.sp; let Q := pt.map fun l => (l.reverse.zip rho.reverse).scanl (fun q x => q * (x.2 + x.1 + 1)) (1 : Tm)
  dot ((f.fac ++ [(8, f.voff, f.clm.length)]).zipIdx.map fun ((q : ℕ × ℕ × ℕ), m) => let k := lg q.2.2
    (g bp (m + 1) * prod 1 ((R (n - k)).map fun i => if q.2.1.testBit (n - 1 - i) then g rho i else g rho i + 1), g (Q.getD q.1 []) k * g ((ZT pt).getD q.1 []) k))
end Fmt
namespace Cx
variable {Msg Cell γ : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def E (j : ℕ) (a b : LV) : Q := ee j (C.dl a).reverse (C.dl b)
def wK (a : Cl) (j : ℕ) (RS : LV) : Q := C.E j a.rl (RS.drop 9) * C.E j a.lo (icT RS) * C.D (ip a.eu (f.ET RS) 0 j)
def wL (c : Cl) (j : ℕ) (RS : LV) : Q := C.E j c.rl (RS.drop 9) * C.E j c.ls (RS.drop (9 + f.gg)) * C.D (ip c.eu (f.T0 RS) 0 j) *
  if f.pl then C.E j c.lo (icT RS) else C.D (ip c.lo (eql ((icT RS).drop 2)) 0 j) * C.D (sum ((R 4).map fun i => .sc (sq j (f.v i)) (g (eql ((icT RS).take 2)) i)))
def Rep (u p : LV → Q) (w : ℕ → LV → Q) (v : Tm) (x : ClX Q) : Prop := x.v = C.D v ∧ (∀ r : LV, r.length = 11 → x.U (C.dl r) = u r ∧ x.pb (C.dl r) = p r) ∧
  ∀ j < 32, ∀ RS : LV, RS.length = f.LN + 10 → x.w j (C.dl RS) = w j RS
def RL (l : ℕ) (c : Cl) : ClX Q → Prop := C.Rep f (fun r => C.D (uL l c r)) (fun _ => 0) (C.wL f c) c.v
def RK (sb S : LV) (a : Cl) : ClX Q → Prop := C.Rep f (fun r => C.D (f.uK sb a r)) (fun r => C.D (g a.ls 1) * C.D (pK (f.pubs S a.rl) r)) (C.wK f a) a.v
def RLs (n : ℕ) (L : List Cl) (o : ℕ → ClX Q) : Prop := L.length = n ∧ ∀ j c, L[j]? = some c → C.RL f j c (o j)
structure HP (e : PlE Q) : Prop where
  c : ∀ l < 4, ∀ al (rho : LV), rho.length = 9 + f.NT + 13 → e.C l (C.D al) ((C.dl rho).drop (9 + f.NT)) ((C.dl rho).take (9 + f.NT)) =
    C.D (tabT (7 + l) (FP (9 + f.NT) rho al [1] (f.cfv l (f.euP rho) (eqt (sl rho (3 + f.NT) 6)))))
  W : ∀ l < 4, 0 < l → ∀ al (rho q : LV), rho.length = 9 + f.NT + 13 → q.length = 13 → e.W l (C.D al) ((C.dl rho).drop (9 + f.NT)) (C.dl q) =
    C.D (tabT (3 + l) (FP (9 + f.NT) rho al (eqt (q.drop 7)) (eqt (q.take 7))))
  fin : ∀ l < 4, ∀ al (rho s : LV) v, rho.length = 9 + f.NT + 13 → s.length = IndexMaps.ns l → C.RL f l ⟨v, FP (9 + f.NT) rho al [] [], sl rho (3 + f.NT - f.gg) f.gg, [g s 0, g s 1], f.euP rho, sl rho (3 + f.NT) 6 ++ rho.take 3⟩
    ⟨C.D v, fun r => e.U l (C.D al) ((C.dl rho).drop (9 + f.NT)) (C.dl s ++ r), e.w l ((C.dl rho).take (9 + f.NT)) (C.dl s), fun _ => 0⟩
structure HT (sb S : LV) (e : SlotE Q) : Prop where
  om : ∀ nu rho : LV, f.sp ≤ nu.length → rho.length = f.sp → e.om ((C.dl nu).take f.sp) (C.dl rho) = C.D (f.omega nu rho)
  out : ∀ (t rho rc rp : LV) v, t.length = 2 → rho.length = f.sp → rc.length = 10 + lg f.nu → rp.length = f.gg →
    C.RK f sb S (f.tailCl v (eqt t) rho rc rp) ⟨C.D v, e.F (C.dl t).reverse (C.dl rho) (C.dl rc), e.w (C.dl rc) (C.dl rp), e.pb (C.dl rc) (C.dl rp)⟩
/-- a = the eight groups of coins in the order of the rounds -/
structure HK (sb : LV) (e : SlotE Q) (A : Clms Q) : Prop where
  num : A.kv = lg f.clm.length ∧ A.nf = f.fac.length ∧ A.gbe = lg (f.fac.length + 1) ∧ ∀ i < 8, A.gb i = f.gb ([2, 1, 0, 5, 4, 3, 7, 6].getD i 0)
  gr : ∀ (a : ℕ → LV) (eta fm : LV), (∀ i < 8, (a i).length = A.gb i) → eta.length = A.kv → fm.length = A.nf + 2 → let p := C.dl ((List.range 8).flatMap a)
    ∑ i ∈ range (2 ^ A.kv), eqT (C.dl eta) i * (e.Tb i p * ∏ k ∈ range 8, (A.fa i k).elim (eqT (A.chunk p k) 0) fun m => C.D (g fm m)) =
      ((f.grT sb [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, eta] eta fm).map fun x => C.D x.1 * C.D x.2).sum
  kap : ∀ (a : ℕ → LV) (eta rho : LV) be, (∀ i < 8, (a i).length = A.gb i) → eta.length = A.kv → rho.length = f.sp →
    ∑ m ∈ range (A.nf + 1), C.D be ^ (m + 1) * e.kt (C.dl eta) (C.dl ((List.range 8).flatMap a)) m (C.dl rho) = C.D (f.kapT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, eta] (pw be (f.fac.length + 2)) rho)
end Cx
namespace Fmt
variable (f : Fmt)
def v0 (s sg : LV) : Tm := dot (sg.zipIdx.map fun (y, j) => (y, sum (s.zipIdx.map fun (x, i) => .sc (f.TF i) (fr x j))))
def fbO (l : ℕ) (q : Lv) : ℕ := q.fb + if l = 0 then 6 else 0
def nwO (l : ℕ) (q : Lv) : ℕ := if l = 0 then 32 else 2 ^ fbO l q
def ptT (l g0 : ℕ) (o : LV) (p : ℕ) : LV := let n := f.LN + 16 - g0; let e := List.replicate g0 0 ++ sl o (p * n) n; if l = 0 then (e.set 15 (.con (f.om p))).set 16 (.con (f.om (p / 2))) else e
def qsT (q : Lv) (o : LV) : List (ℕ × ℕ × Tm × ℕ) :=
  ((R 11).reverse.flatMap fun gi => if q.t.testBit gi then (R (2 ^ gi)).map (·, q.lk + lg q.nco - gi) else []).zipIdx.map fun (x, i) => (x.1, x.2, g o (q.t + i / 4), 32 * (i % 4))
def bitsT (x : ℕ × ℕ × Tm × ℕ) : ℕ × LV := (x.1, (R x.2.1).map fun k => .view (((Array.range 128).map fun j => mat fun i => if i = j then 1 else 0).getD (x.2.2.2 + k) #[]) x.2.2.1)
def colT (l : ℕ) (q : Lv) (c : LV) : LV :=
  let ms := (R 16).map fun k => mat fun i => if l = 0 then (if i / 8 % 8 = k % 8 then f.TF (k / 8 * 16 + i / 64 * 8 + i % 8) else 0) else if i / 32 = k % 4 then f.TF (k / 4 * 8 + i % 8) * Q.of (2 ^ (i / 8 % 4)) else 0
  let a := fun k j => Tm.view (ms.getD k #[]) (g c j)
  if l = 0 then (R 128).map fun k => a (k % 8) (k / 8 * 2) + a (8 + k % 8) (k / 8 * 2 + 1) else if fbO l q = 4 then (R 16).map fun k => sum ((R 4).map fun t => a (4 * t + k % 4) (4 * t + k / 4)) else c
def geT (r0 : ℕ) (GV : LV) (x : ℕ × ℕ × Tm × ℕ) : Tm := prod 1 ((R (f.LN + 16 - r0)).reverse.map fun t => g GV (r0 + t) * (.con (f.om (x.1 * 2 ^ x.2.1 / 2 ^ t) + 1) +
  .view (mat fun i => if x.2.2.2 + t ≤ i ∧ i < x.2.2.2 + x.2.1 then f.CB (i - x.2.2.2 - t) else 0) x.2.2.1) + 1)
def wts (q : Lv) (r0 : ℕ) (P : List LV) (o GV : LV) : List (Tm × Tm) := ((qsT q o).zip o).map (fun (x, b) => (f.geT r0 GV x, b)) ++
  (P.zip (o.drop (q.t + (q.t + 3) / 4))).map (fun (h, c) => (prod 1 ((List.range' r0 (f.LN + 16 - r0)).map fun j => g GV j + g h j + 1), c))
/-- the end of pcs, with further weight terms before and after; returns all coins and the clear vector -/
def tl (a b : LV → List (Tm × Tm)) (z : LV × Tm × LV × (LV → List (Tm × Tm))) : G (LV × LV) := do
  let k := f.LN + 16 - z.1.length; let r ← f.rounds k z.2.1; let GV := z.1 ++ r.1; let lo := min k 5; let e := eql (r.1.take lo); let es := eql (r.1.drop lo) ((f.mf + 31) / 2 ^ lo)
  ck [(dot (a GV ++ z.2.2.2 GV ++ b GV), ip es ((R es.length).map fun i => ip (sl z.2.2.1 (i * 2 ^ lo) (2 ^ lo)) e))] r.2; pure (z.1, z.2.2.1)
end Fmt
def cutL : List ℕ → List Q → List (List Q)
  | [], _ => []
  | n :: r, l => l.take n :: cutL r (l.drop n)
namespace Cx
variable {Msg Cell α β γ δ : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def SS (p : List (Tm × Tm)) : Q := (p.map fun x => C.D x.1 * C.D x.2).sum
/-- level l starts at variable g0 -/
structure HL (l g0 : ℕ) (q : Lv) (L : LvX Q Cell Msg) : Prop where
  num : L.R = fbO l q ∧ L.np = q.np ∧ L.t = q.t ∧ g0 + L.R + L.nv = f.LN + 16
  fch : L.fch = C.c.rd (q.gf + f.X) (· 0)
  pin : ∃ π, L.pin = C.c.rd (q.gf + f.X) π ∧ ∀ (o : LV) w, o.length = q.np * (f.LN + 16 - g0) → (∀ i < o.length, w i = C.D (g o i)) → ∀ p < q.np, L.eta (π w) p = C.dl ((f.ptT l g0 o p).drop g0)
  qch : ∃ π : (ℕ → Q) → L.Q, L.qch = C.c.rd q.gq (fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))) ∧ ∀ (o : LV) (w : ℕ → Q), o.length = q.t + (q.t + 3) / 4 + q.np → (∀ i < o.length, w i = C.D (g o i)) →
    (qsT q o).length = q.t ∧ List.Forall₂ (fun x (y : Fin L.c.n) => C.pos (bitsT x) = y ∧ ∀ GV : LV, GV.length = f.LN + 16 → L.ge y (C.dl (GV.drop (g0 + L.R))) = C.D (f.geT (g0 + L.R) GV x)) (qsT q o) (L.ps (π w))
  dec : ∀ c : LV, c.length = nwO l q → ∀ k < 2 ^ L.R, L.dec (C.enc (C.dl c)) k = C.D (g (f.colT l q c) k)
def HLs : ℕ → ℕ → Lv → List Lv → LvX Q Cell Msg → List (LvX Q Cell Msg) → Prop
  | l, g0, q, [], L, [] => C.HL f l g0 q L ∧ L.c.k = f.mf ∧ 0 < f.mf
  | l, g0, q, u :: r, L, U :: s => C.HL f l g0 q L ∧ HLs (l + 1) (g0 + L.R) u r U s
  | _, _, _, _, _, _ => False
def PR (g0 n : ℕ) (P : List LV × LV × LV) (d : Pd Q) : Prop := P.1.length = n ∧
  ∀ j < n, d.eta j = C.dl ((P.1.getD j []).drop g0) ∧ (P.1.getD j []).length = f.LN + 16 ∧ d.al j = C.D (g P.2.1 j) ∧ d.de j = C.D (g P.2.2 j)
end Cx
end TowerProofs.ReferenceVerifier
