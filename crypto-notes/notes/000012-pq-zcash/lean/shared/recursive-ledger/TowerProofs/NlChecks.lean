import TowerProofs.NlTensors
/-! NL: the checks of the NL verifier's run by name, decoders, and the statements on their values. -/
open Finset
set_option linter.unusedVariables false
namespace TowerProofs.ReferenceVerifier
open CellTableRel
namespace NL
variable (s : NL)
def vm (n : ℕ) : Tm → Tm := Tm.view (((Array.range 10).map me).getD n #[])
def s4T (q : ℕ) : Tm → Tm := Tm.view (((Array.range 4).map fun q => mat fun i => if i / 16 = q then s.CB (i % 16) else 0).getD q #[])
def sgT (y : LV × LV) : LV := (R 16).map fun j => g ((R 8).map (co y)) (j % 4) * g ((R 8).map (co y)) (4 + j / 4)
def vT (a : St) (et : Tm) (L0 : List Rd) (y : LV × LV) : Tm := let CLB := s.CLB; let S := (R 16).map (ms y); let sg := sgT y; let Rp := (t4 (L0.map (·.P))).take (8 * CLB)
  sm (ipk ((R (8 * CLB)).map fun i => ipk ((R 16).map fun j => a.w.getD (4096 + 64 * (2 * (i / 8) + j / 8) + 8 * (i % 8) + j % 8) 0) S) Rp :: ipk ((R 16).map fun j => sm (S.zipIdx.map fun (x, i) => .sc (s.CB i) (fr x j))) sg ::
    s.glue a et ((R s.nwd).map fun j => sm ((R 8).map fun i => .sc (TH.getD (8 * i) 0) (g Rp ((44 + j) / 2 * 8 + i))) * sm ((R 8).map fun i => .sc (TH.getD i 0) (g S (j % 2 * 8 + i)))) :: L0.map (·.v) ++ a.v)
def c1T (a : St) (v : Tm) (sg : LV) (L0 L U : List Rd) (y : LV × LV) (A B : Rd) (h : LV × LV) : Tm :=
  let NI := s.NI; let CLB := s.CLB; let kd := s.kd; let CS := s.CS; let HH := kd / 16; let CX := s.CX; let NKR := 8 * CX + 20; let K1 := kd + s.rho - 1; let nb := s.dd + s.cf
  let e0 := a.r.map fun y => [y + 1, y]; let sg := sg.zipIdx.map fun (x, j) => let f := List.zipWith (fun p q => tw p.P q.L j) L L0; U.foldl (fun z r => z * tw r.P (bt e0 0 s.cb) j) (x * g f 0 * (g f 1 * g f 2) * g f 3)
  let b := co y 0; let b2 := fr b 1; let H := (R HH).map (ms h); let pw := a.pw ++ (L0 ++ L ++ U).flatMap (·.w)
  let lv := List.replicate (s.ZN - 1) 0 ++ g pw 0 :: 0 :: pw.tail; let l16 := tn A.P B.P; let q2 := bt e0 (s.cb + 4) (min NI (s.cb + 7)); let q3 := bt e0 (min NI (s.cb + 7)) NI; let q0 := bt e0 (s.cb + 0) (s.cb + 2); let q1 := bt e0 (s.cb + 2) (s.cb + 4)
  (ms y 0 + b * sm (v :: (L ++ U).map (·.v)) + b2 * ms y 1 + b2 * b * ms y 2 + A.v + B.v + ipk ((R HH).map fun i => ipk l16 (lv.drop (16 * i))) H +
    b * sm (sg.zipIdx.map fun (x, j) => let p := q2.map (fr · j); sm (q3.zipIdx.map fun (z, i) => ipk p (H.drop (i * q2.length + s.ZN / 16)) * fr z j) * (x * tw B.P q0 j * tw A.P q1 j)))
def c2T (h g2 : LV × LV) : Tm :=
  let NI := s.NI; let CLB := s.CLB; let kd := s.kd; let CS := s.CS; let HH := kd / 16; let CX := s.CX; let NKR := 8 * CX + 20; let K1 := kd + s.rho - 1; let nb := s.dd + s.cf
  let ze := co h 0; let H := (R HH).map (ms h); let s4 := s.s4T; let zf := (R 8).map fun k => [1, .view (mat fun i => Nat.repeat (fun y => y * y + y) k (Q.of (2 ^ i))) ze]
  let G2 := g2.1.toArray; let zl := bt zf 0 4; let z := (R (HH + 7)).map fun i => s4 3 (G2.getD (4 * i + 3) 0) + g H i
  (ipk ((R ((HH + 22) / 16)).map fun i => ipk (sl z (16 * i) 16) zl) (bt zf 4 8))
structure FT where
  (hd sw hn : LV) (gl g2 : LV × LV) (b ze : Tm) (A B M : Rd) (L N U : List Rd)
/-- the check and the value of query i -/
def qT (z : FT) (w : LV) (i : ℕ) : Tm × Tm :=
  let NI := s.NI; let CLB := s.CLB; let kd := s.kd; let CS := s.CS; let HH := kd / 16; let CX := s.CX; let NKR := 8 * CX + 20; let K1 := kd + s.rho - 1; let nb := s.dd + s.cf
  let hd := z.hd; let sw := z.sw; let hn := z.hn; let gl := z.gl; let g2 := z.g2; let b := z.b; let ze := z.ze; let A := z.A; let B := z.B; let M := z.M; let L := z.L; let N := z.N; let U := z.U; let b2 := fr b 1; let G2 := g2.1.toArray
  let s4 := s.s4T; let cr := (t4 (L.map (·.L))).take (8 * CLB + 4); let zp := (List.range' 2 6).foldl (fun z i => z ++ [if i % 2 = 1 then g z (i - 1) * ze else fr (g z (i / 2)) 1]) [1, ze]
  let t := t4 (N.map (·.L)); let fold := fun (z : LV) => ipk ((R 4).map fun i => ipk t (z.drop (256 * i))) M.L; let P := fun i => (N.map (·.P)).getD i []
  let z := (R (max K1 (kd + 127))).map fun i => (if i < K1 then vm 0 (g gl.1 i) else 0) + if i < kd + 127 then .sc (Q.of 2) (s4 (i % 4) (G2.getD (i / 4) 0)) else 0; let gg := [fold z, fold (z.drop 1024)]
  let KA := ((R (s.CK / 2)).map (prs2 (hd.drop 4))).toArray; let am := (Array.range 64).map fun j => mat fun i => s.cd (Q.of (2 ^ i) * Q.of (2 ^ (j / 8))) (j % 8); let kro := fun k => if k < 8 * CX + 4 then k else k + 4
  let ka := (R (4 * CS)).map fun m => (R NKR).map fun k => let o := kro k; Tm.view (am.getD (m % 8 * 8 + o % 8) #[]) (KA.getD (o / 8 + m / 8) 0); let cy := ka.map (s.crf cr U); let ct := ka.map fold
  let yp := (R s.rho).map fun j => let x := fun n => vm n (g sw (2 * j + 1)); let q := fun i => dgt (P i) (x (6 - 2 * i)) (x (7 - 2 * i)); dgt M.P (x 8) (x 9) ((NKR + 255) / 256) * vm 0 (g sw (2 * j)) * (q 0 * q 1) * (q 2 * q 3)
  let pl := fun i => g g2.2 (6 + i / 4); let S8 := (Array.range 8).map fun j => mat fun i => if i % 64 / 8 = j then s.CB (i / 64 * 8 + i % 8) else 0; let uh := fun (u : LV) => [sm u, g u 0 + g u 2, g u 0 + g u 1, g u 0]
  let mc := mat fun i => Q.of (2 ^ (i % 64 / 8)) * s.CB (i / 64 * 8 + i % 8); let mh := mat fun i => if i % 64 / 8 < 4 then 0 else TH.getD (i % 64 / 8 - 4) 0 * s.CB (i / 64 * 8 + i % 8); let um := mat fun i => qs ((R 4).map fun j => TH.getD j 0 * s.cd (Q.of (2 ^ i)) (4 + j))
  let u0 := uh B.L; let u1 := uh A.L; let px := (Array.range 48).map fun k => mat fun i => if i / 16 = k / 12 ∧ i % 16 < nb then s.om (2 ^ (i % 16) / 2 ^ (k % 12)) else 0
  let sa := (R (CS / 2)).map (prs2 w); let ce := ((R (CX + 3)).map (prs2 (w.drop CS))).toArray; let sq := sa.flatMap fun x => (R 8).map fun j => Tm.view (am.getD j #[]) x; let kp := fun u => ipk sa (KA.toList.drop (CX + u))
  let sy := (R NKR).map fun k => Tm.view (S8.getD (kro k % 8) #[]) (ce.getD (kro k / 8) 0); let x := (R 12).map fun k => Tm.view (px.getD (12 * (i % 4) + k) #[]) (pl i) + .con (s.om (i * 2 ^ nb / 2 ^ k)); let xf := x.map ([1, ·]); let x := g x
  let ca := (R 8).map fun j => s4 (j % 4) (g hn (2 * i + j / 4)); let xl := bt xf 0 4
  (((b * (.view mc (ce.getD (CX + 1) 0) + kp 1) + b2 * (.view mc (ce.getD (CX + 2) 0) + kp 2) + ipk sq cy + s.crf cr U sy) * (dgt u0 (x 0) (x 1) * dgt u1 (x 2) (x 3)) + ipk ca zp),
    (.view mh (ce.getD CX 0) + .sc (Q.of 2) (ipk ca (bt [[1, x 4], [1, x 4 + x 5], [1, x 4 + x 6]] 0 3)) + .view um (kp 0) +
      dgt (P 0) (x 6) (x 7) * dgt (P 1) (x 4) (x 5) * (dgt (P 2) (x 2) (x 3) * dgt (P 3) (x 0) (x 1)) * (dgt M.P (x 8) (x 9) * ipk gg [1, x 10]) +
      ipk ((R ((s.rho + 15) / 16)).map fun j => ipk xl (yp.drop (16 * j))) (bt xf 4 8) * (fold sy + ipk sq ct)))
def gaT (g2 : LV × LV) : LV := (R (s.t - 1)).scanl (fun x _ => x * co g2 0) (co g2 0)
def nw : ℕ := 2 * s.CX + 6 + s.CS
def HH : ℕ := s.kd / 16
def r1 : ℕ := s.rho - 1
def nb : ℕ := s.dd + s.cf
/-- the mode, the limits of the shape, and its certificate -/
class Sh : Prop where
  md : s.md = 15
  cb : s.CB = cbQ
  num : (s.cb + 7 ≤ s.NI ∧ s.NI ≤ 16 ∧ s.cb ≤ 1) ∧ (2 * s.CLB = 44 + s.nwd ∧ 36 ≤ s.CLB ∧ s.CLB ≤ 39) ∧ s.kd = 16 * s.HH ∧ s.rho = s.r1 + 1 ∧ (0 < s.t ∧ s.t ≤ 32) ∧ s.nb ≤ 16 ∧ s.gq ≤ 64 ∧ s.r1 < 256 ∧ 16 * s.HH + max s.r1 127 ≤ 2048
  cert : ∃ A, nlX s.mx (s.t * 2 ^ s.nb) (8 * s.CX + 4 + 16) s.HH (s.r1 + 1) A s.t s.gq
end NL
namespace GeneratorTree
open NL FamilyFormats
noncomputable def dF (m : List Q) (i : ℕ) : F16 := ⟨_, om16 cantorQ (Nat.mod_lt (BitVec.toNat (m.getD (i / 4) 0) / 2 ^ (16 * (i % 4))) (Nat.two_pow_pos 16))⟩
variable (π : FamilyFormats.Par) (s : NL) (pm inst : ℕ → ℕ) (dU : List TowerField.K → ℕ → F16) (d0 : List TowerField.K → fix Q 64)
noncomputable def N0 := nlQ (cA π) s.cb s.NI s.ZN s.HH s.CLB inst (s.G pm) (256 * pm 0 + 168) s.xq s.mx
open Classical in
noncomputable def P0 [S : s.Sh] := spQ (cA π) (cS π) dK (fun m i => KeccakPrograms.lo (m.getD i 0)) dF dU d0 s.t s.nb (8 * s.CX + 4 + 16) s.HH s.r1 (Nat.find S.cert) s.gq s.mx (Nat.find_spec S.cert).2.2.1
variable (ρ : ℕ → Q)
local notation "C0" => cx π ρ
local notation "ι" => algebraMap F16 Q
noncomputable def sgQ (c : Cell0 π) (j : ℕ) : Q := (cA π).wd ((cA π).cw c) (Fin.ofNat 4 j) * (cA π).wd ((cA π).cw c) (4 + Fin.ofNat 4 (j / 4))
/-- the first check of SP.gad at the weight that NL.back returns -/
def H1 : Prop := ∀ (a : NL.St) v y0 m0 (c0 : Cell0 π) L0 o0 v0 L o U oU y m (c : Cell0 π) A B oA h mh (ch : Cell0 π) b0 b1 b2, a.r.length = s.NI → a.pw ≠ [] → Got ρ 32 b0 y0 m0 c0 → (C0).RRs [5, 4, 4, 4] v0 ((C0).dl a.pw) L0 o0 →
  (C0).RRs [5, 4, 4, 4] ((C0).D v) o0.2.2 L o → (C0).RRs s.MU o.2.1 o.2.2 U oU → Got ρ 6 b1 y m c → let x := (C0).D (co y 0)
  (C0).RRs [4, 4] (dK m 0 + x * oU.2.1 + x ^ 2 * dK m 1 + x ^ 3 * dK m 2) [] [A, B] oA → Got ρ (2 * s.HH) b2 h mh ch → (C0).D (s.c1T a v (sgT y0) L0 L U y A B h) = 0 →
  oA.2.1 = ∑ i ∈ range s.HH, TowerProofs.dot 16 (wt rad.P oA.1) (fun j => (fun k => push (range oU.2.2.length) (oU.2.2.getD · 0) (fun i => some (if i = 0 then s.ZN - 1 else s.ZN + i)) k + x * push (range (2 ^ (s.NI - s.cb)))
    (fun k => ∑ j ∈ range 16, TowerProofs.dot s.MU.prod (wt rad.P oU.1) (fun u => TowerProofs.dot 320 (wt rad.P o.1) (fun y => sgQ π c0 j * wt rad.L o0.1 y ^ 2 ^ j) * eqT (((C0).dl a.r).take s.cb) u ^ 2 ^ j) * eqT (((C0).dl a.r).drop s.cb) k ^ 2 ^ j) (fun k => some (s.ZN + k)) k) (sw j + 16 * i)) * dK mh i
variable [s.Sh]
def H2 : Prop := ∀ h mh (ch : Cell0 π) g2 m2 (c2 : Cell0 π) b0 b1, Got ρ (2 * s.HH) b0 h mh ch → Got ρ (4 * s.HH + 32) b1 g2 m2 c2 → (C0).D (s.c2T h g2) = 0 → let P := P0 π s dU d0; let ζ := (C0).D (co h 0)
  ∑ a ∈ range (s.HH + 7), ι (dF m2 (15 + 16 * a)) * (P.BK a).eval ζ = (cmb P.BK s.HH (dK mh)).eval ζ
/-- the last check; dU, d0 are the decoders under the key K -/
def H3 (K : List Q) : Prop := ∀ (z : FT) (W : List LV) (sd : Fin (s.r1 + 1) → Sd × Sd) gm (c0 : Cell0 π) m2 (c : Cell0 π) v l oL oU v' oA o (cs : Fin s.t → List TowerField.K) b0 b1, z.hd.length = 4 + s.CK → K = (C0).dl (z.hd.drop 4) →
  Got ρ (16 * s.HH + s.r1) b0 z.gl gm c0 → Ln ((C0).dl z.gl.1) → (∀ j, (C0).D (g z.sw (2 * j.1)) = KeccakPrograms.e (.ofFin (sd j).1) ∧ (C0).D (g z.sw (2 * j.1 + 1)) = KeccakPrograms.e (.ofFin (sd j).2)) →
  (C0).RRs [5, 4, 4, 4] v l z.L oL → (C0).RRs s.MU oL.2.1 oL.2.2 z.U oU → (C0).RRs [4, 4] v' [] [z.A, z.B] oA → (C0).D z.ze ∉ fix Q 64 → Got ρ (4 * s.HH + 32) b1 z.g2 m2 c → (C0).RRs [4, 4, 4, 4, 4] 0 [] (z.M :: z.N) o →
  W.length = s.t → (∀ i : Fin s.t, (W.getD i []).length = s.nw ∧ (C0).dl (W.getD i []) = ((cs i).take s.nw).map KeccakPrograms.e) → (∀ i < s.t, (C0).D (s.qT z (W.getD i []) i).1 = 0) →
  (C0).D (sm (ipk (W.zipIdx.map fun x => (s.qT z x.1 x.2).2) (s.gaT z.g2) :: z.M.v :: z.N.map (·.v))) = 0 →
  let P := P0 π s dU d0; let w := (cA π).wd ((cA π).cw c); let x := fun j => P.pt (P.ps (fun i => w (1 + i)) j)
  o.2.1 = ∑ j : Fin P.t, w 0 ^ (j.1 + 1) * (P.d0 (cs j) + P.χ * ι (P.es oA.1 ((N0 π s pm inst).co oL.1 oU.1 ((C0).D z.b)) ((C0).D z.ze) (x j) (cs j))) + ∑ k ∈ univ ×ˢ univ ×ˢ range P.nh,
    TowerProofs.dot 1024 (wt P.R.P o.1) (P.pu sd (w 0) x k) * TowerProofs.dot 1024 (wt P.R.L o.1) (P.wi gm m2 cs k)
end GeneratorTree
end TowerProofs.ReferenceVerifier
