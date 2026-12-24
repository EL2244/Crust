import TowerProofs.BodyAgreement
import TowerProofs.CircuitPrograms
/-! The NL verifier (at most 1,024 pinned rows; seal with key in the cap, or none) as a generator; the checker agreeK. It reads the shape and the expanded circuit only. -/
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel
/-- variables, steps; events, checks -/
def GK (α : Type) := Nat × Nat → α × (Nat × Nat) × List KeccakPrograms.HI × List Ins
instance : Monad GK where
  pure a := fun n => (a, n, [], [])
  bind x f := fun n => let a := x n; let b := f a.1 a.2.1; (b.1, b.2.1, a.2.2.1 ++ b.2.2.1, a.2.2.2 ++ b.2.2.2)
def halve : LV → LV
  | a :: b :: l => (a + b) :: halve l
  | l => l
def sm (l : LV) : Tm := sum (Nat.repeat halve l.length.log2 l)
def ipk (a b : LV) : Tm := sm (List.zipWith (· * ·) a b)
def tn (a b : LV) : LV := a.flatMap fun x => b.map (x * ·)
/-- tensor of 2-vectors, low bit first -/
def btF : Nat → List LV → Nat → Nat → LV
  | 0, _, _, _ => [1]
  | n + 1, f, a, b => if b ≤ a then [1] else if b = a + 1 then f.getD a [] else tn (btF n f ((a + b) / 2) b) (btF n f a ((a + b) / 2))
def bt := btF 8
def pk (a b : Tm) : Tm := a + .sc (Q.of (2 ^ 64)) b
def prs2 (l : LV) (i : Nat) : Tm := pk (g l (2 * i)) (g l (2 * i + 1))
/-- a glue entry list: kind, slot, rep, instance; entries (block, word, shifted, three coefficients) -/
structure GRow where
  (kind slot : Nat) (rep : Bool) (I : Nat)
  e : List (Nat × Nat × Nat × List Nat)
/-- dg l k p = 1 + node of list k at position p (0: none; k = 5: 2 at check positions); nd l = children + 1 of the nodes; ci = the inverse of the cell map -/
structure NL where
  (t dd cf rho gq id md NB NI nwd kb : Nat)
  (CB : Nat → Q) (ci : Array Q)
  rows : List GRow
  dg : Nat → Nat → Nat → Nat
  nd : Nat → Array (List Nat)
  cb : Nat
  /-- public words after the first four -/
  xq : Nat
  /-- the ground margin; below 4 reads as 4, above 12 as 12 -/
  X : Nat
namespace NL
variable (s : NL)
def R := List.range
def ML := if s.md % 2 = 1 then 16 else 20
def CS := s.md / 2 % 2 * 8 + s.md / 8 * 2
def CLB := 22 + s.nwd / 2
def CX := s.CLB * 2 ^ s.cb
def MU := if s.cb = 0 then [] else [2 ^ s.cb]
def CK := if s.md / 4 % 2 = 1 then (2 * (s.CX + 3) + s.CS + 1) / 4 * 4 else 0
def RD := [5, if 8 * s.CLB + 4 > 320 then 5 else 4, 4, 4]
def ZN := if s.t > 30 then 48 else 32
def kd := (max (s.ZN + (s.NB + 2 ^ s.cb - 1) / 2 ^ s.cb) (s.ZN + 3 + 4 * (8 * (s.NI / 2) + 2 * (s.NI % 2) + 55) + 4 * (s.RD.sum - 4) + 2 * (2 ^ s.cb - 1)) + 15) / 16 * 16
def qs (l : List Q) : Q := l.foldl (· + ·) 0
def qp (l : List Q) : Q := l.foldl (· * ·) 1
def om (a : Nat) : Q := qs ((R 16).map fun i => if a.testBit i then s.CB i else 0)
def TH : Array Q := (R 63).foldl (fun t _ => t.push (t.back?.getD 0 * Q.of 0xda7b3ea2b391b4698187d87b4f75eff8)) #[1]
def ek (w : Nat) : Q := qs ((R 64).map fun i => if w.testBit i then TH.getD i 0 else 0)
def me (n : Nat) : Array Q := mat fun i => sq n (TH.getD i 0)
def gb (a : Nat) : Nat := 4 + if a ≤ 1 then 0 else (a - 1).log2 + 1
def mx : Nat := min (s.X - 4) 8
def gx (a : Nat) : Nat := gb a + s.mx
def nblk (l : Nat) : Nat := max 1 ((l + s.ML - 1) / s.ML)
def lanes (kind j n : Nat) (free : Bool) : List (Option Q) := (R 21).map fun i => if i < n ∨ i = s.ML ∧ free then none else some (Q.of (if i = s.ML then kind * 2 ^ 32 + j * 2 ^ 40 + s.md % 2 * 0x9f * 2 ^ 56 else 0))
def ev1 (h : Nat → KeccakPrograms.HI) (n st : Nat) : GK LV := fun v => (vars v.1 n, (v.1 + n, v.2 + st), [h v.2], [])
def ask (i : Ins) : GK Unit := fun v => ((), v, [], [i])
/-- a message of L lanes; gives the lanes and the answer of the last call -/
def step (L b : Nat) (lag := 0) : GK (LV × LV) := do
  let k := s.nblk L + lag; let o ← (R k).mapM fun j => let n := min s.ML (L - s.ML * j); let e := decide (j + 1 = k); (fun o => (o.take n, o.drop (n + e.toNat))) <$> ev1 (fun z => .step (s.lanes 1 z n e) none) (n + e.toNat + 25) 1
  let y := (o.getLastD ([], [])).2; ask (.chk (.view (mat fun i => if i < b then Q.of (2 ^ i) else 0) (g y (s.ML + 4)))); pure (o.flatMap (·.1), y)
def co (y : LV × LV) (i : Nat) : Tm := prs2 y.2 (i + 2)
def ms (y : LV × LV) (i : Nat) : Tm := prs2 y.1 i
def ad (m d : Nat) : Q := if m % 2 = 1 ∨ d + 2 < m then 1 else s.om (4 + d - m)
/-- coefficients of the Lagrange polynomial of om d on om 0 .. om (m - 1) -/
def lag (m d : Nat) : List Q := (R m).foldl (fun c e => if e = d then c else let u := (s.om (e ^^^ d))⁻¹; List.zipWith (fun a b => (a + b * s.om e) * u) (0 :: c) (c ++ [0])) [1]
structure Rd where
  v : Tm
  (w L P : LV)
def rnd (m e : Nat) : GK Rd := do
  let n := e * (m - 1); let y ← s.step (2 * n) (s.gx n)
  let x := (List.range' 2 (n - 1)).foldl (fun x i => let t := 2 ^ i.log2; x ++ [if i = t then fr (g x 1) i.log2 else if i = 6 then fr (g x 3) 1 else g x t * g x (i - t)]) [1, co y 0]
  let w := (R n).map fun i => g x (i + 1) + .con (qs ((R m).map fun d => s.ad m d * qp (List.replicate (i + 1) (s.om d)))); let L := (R m).map fun d => sm (List.zipWith .sc (s.lag m d) x)
  pure ⟨ipk w ((R n).map (ms y)), w, L, L.zipIdx.map fun (a, d) => .sc (s.ad m d)⁻¹ a⟩
def t4 (a : List LV) : LV := tn (tn (a.getD 0 []) (a.getD 1 [])) (tn (a.getD 2 []) (a.getD 3 []))
def t3 (a : List LV) : LV := tn (tn (a.getD 0 []) (a.getD 1 [])) (a.getD 2 [])
/-- terms of v, pad weights, point, points after the rounds of each layer, weights, hi, lo, glue and public weights -/
structure St where
  (v pw r : LV) (rs : List LV) (w : Array Tm) (hi : LV) (lo : List LV) (cs pb : LV)
def layer (c x : LV) (a : St) (l : Nat) : GK St := do
  let a ← (R ((s.NI + 1) / 2)).foldlM (fun a b => do
    let b := 2 * b; let ne := if b + 1 < s.NI then 9 else 3; let y ← s.step (2 * ne - 2) (s.gx (if ne = 9 then 4 else 2)); let (p, q) := (co y 0, co y 1); let xp := [1, p, fr p 1]; let yp := [1, q, fr q 1]; let rr := g a.r b * g a.r (b + 1)
    let u := (List.range' 1 (ne - 1)).map fun i => g xp (i % 3) * g yp (i / 3) + if i < 3 then g a.r b else if i % 3 > 0 then rr else g a.r (b + 1)
    pure { a with v := ipk u ((R (ne - 1)).map (ms y)) :: a.v, pw := a.pw ++ u, r := (a.r.set b p).set (b + 1) q }) a
  let L ← (R 6).mapM fun _ => s.rnd 4 3; let hp := t3 (L.map (·.P)); let lp := t3 ((L.drop 3).map (·.P)); let kap := bt ((R 6).map fun i => [1, g c (s.NI + i)]) 0 6
  let ky := (R 62).map fun h => let m := fun l k z => (R 64).filter fun i => z < s.dg l k (64 * h + i); if m l 5 1 ≠ [] then (4, m l 5 1) else (3, m (l + 1) 3 0)
  let u := if l = 3 then ipk (kap.take 62) hp * sm (lp.zipIdx.map fun (y, i) => .sc (Q.of (2 ^ i)) y) + ipk ((R 16).map fun j => sm (if j < 4 then sl lp (8 * j) 8 else [g lp (28 + j)])) kap * (g hp 62 * g c (s.NI + 6))
    else sm ((R 56).map fun h => ipk lp (a.w.extract (64 * h) (64 * h + 64)).toList * g hp h) +
      sm ((ky.eraseDups.filter (·.2 ≠ [])).map fun k => sm (k.2.map fun i => g (a.lo.getD k.1 []) i * g lp i) * sm (ky.zipIdx.filterMap fun (z, h) => if z = k then some (g a.hi h * g hp h) else none))
  let y ← s.step 2 (s.gx 4); let ua := u * ms y 0; let hi := t3 (L.map (·.L)); let f := fun i => (L.map (·.L)).getD i []; let t := tn (f 3) (f 4); let lo := [co y 0, ua, u, co y 0 + ua + u, co y 1].map fun z => tn t (tn (f 5) [z])
  let pr := (lo.take 4).toArray.map fun z => (tn hi z).toArray; let nd := s.nd l; let w0 : Array LV := Array.replicate 4096 [] ++ (a.w.extract 4096 10496).map ([·]) ++ nd.map fun _ => []
  let w := (R 5).foldl (fun w k => (R 4096).foldl (fun w p => if 0 < s.dg l k p ∧ (k ≠ 3 ∨ l = 0) then w.modify (s.dg l k p - 1) ((pr.getD (if k < 4 then k else 2) #[]).getD p 0 :: ·) else w) w) w0
  let w := (R nd.size).foldr (fun i w => let z := sm (w.getD (10496 + i) []); (nd.getD i []).foldl (fun w c => if 0 < c then w.modify (c - 1) (z :: ·) else w) w) w
  let y8 := bt ((R 3).map fun i => [1, co y (3 + i)]) 0 3; let pb := tn y8 [co y 2] ++ tn (y8.take s.xq) [co y 6]
  pure ⟨(if l = 3 then [ipk pb (1 :: x.take 4 ++ [.con (ek s.id)]), ipk (pb.drop 8) (x.drop 4)] else []) ++ co y 0 * ms y 0 :: L.map (·.v) ++ a.v, a.pw ++ L.flatMap (·.w) ++ [g hi 63 * g (lo.getD 0 []) 63], a.r, a.rs ++ [a.r], (w.extract 0 10496).map sm, hi, lo,
    if l = 3 then (lo.take 3).flatMap fun z => (z.take 44).map (· * g hi 62) else a.cs, if l = 3 then pb else a.pb⟩
def glue (a : St) (et : Tm) (o0 : LV) : Tm := let kb := s.kb; let r3 := a.rs.getD 0 []; let e3 := r3.map fun y => [y + 1, y]
  let tf := List.zipWith (fun y z => let q := Tm.div 1 (z * (z + 1)); [(y + 1) * (q * z), y * (q * (z + 1))]) (a.rs.getD 1 []) r3; let el := bt e3 0 kb; let tl := bt tf 0 kb; let ka := ipk el tl
  let lz := fun f => tn (bt f ((kb + s.NI) / 2) s.NI) (bt f kb ((kb + s.NI) / 2)); let (eh, th) := (lz e3, lz tf); let (ef, tt) := ((tn eh el).toArray, (tn th tl).toArray); let (eh, th) := (eh.toArray, th.toArray)
  let e2 := fr et 1; let o := #[1, ka, et, ka * et, e2, ka * e2].map fun z => (o0.map (· * z)).toArray; let oi := fun (k : Nat) => (o.getD (k / 64 % 8) #[]).getD (k % 64) 0
  let en := fun (q : GRow) => q.e.flatMap fun e => e.2.2.2.zipIdx.filterMap fun (c, j) => if c = 0 then none else some (ek c, if e.2.2.1 = 1 then th.getD (e.1 / 2 ^ kb) 0 else tt.getD e.1 0, 64 * (2 * j + e.2.2.1) + e.2.1 - 44)
  let z := s.rows.foldl (fun (z : Array LV × Array LV) q => let eq := if q.rep then eh.getD (q.I / 2 ^ kb) 0 else ef.getD q.I 0
    if q.slot < 36 then (z.1.modify (44 * q.kind + q.slot) (sm ((en q).map fun e => .sc e.1 (e.2.1 * oi e.2.2)) * eq :: ·), z.2)
    else (z.1, (en q).foldl (fun y e => y.modify (512 * (q.slot - 36) + e.2.2) (.sc e.1 (e.2.1 * eq) :: ·)) z.2)) (Array.replicate 132 [], Array.replicate 4096 [])
  sm ((a.cs.zip z.1.toList).zipIdx.filterMap fun (y, i) => let l := if i < 124 then y.2 else (R 512).filterMap fun k => let u := z.2.getD (512 * (i - 124) + k) []; if u.isEmpty then none else some (sm u * oi k)
    if l.isEmpty then none else some (y.1 * sm l)) + ipk a.pb (o0.drop 2) * tt.getD 0 0
def dgt (p : LV) (x y : Tm) (n := 4) : Tm := g p 0 + g p 1 * x + if 2 < n then (if 3 < n then g p 2 + g p 3 * x else g p 2) * y else 0
def tw (a b : LV) (j : Nat) : Tm := ipk a (b.map (fr · j))
def cd (a : Q) (j : Nat) : Q := let z := BitVec.toNat (Q.apl (s.ci.getD · 0) a 128); s.om (z / 2 ^ (8 * j) % 256 + 256 * (z / 2 ^ (64 + 8 * j) % 256))
def crf (cr : LV) (U : List Rd) (v : LV) : Tm := match U with
  | [r] => ipk ((R (2 ^ s.cb)).map fun u => ipk cr ((R (8 * s.CLB)).map (fun k => g v (8 * s.CLB * u + k)) ++ if u = 0 then v.drop (8 * s.CX) else [])) r.L
  | _ => ipk cr v
def run : GK Unit := do
  let (NI, CLB, kd, CS) := (s.NI, s.CLB, s.kd, s.CS); let HH := kd / 16; let CX := s.CX; let NKR := 8 * CX + 20; let K1 := kd + s.rho - 1; let nc := 4 + s.CK + s.xq + 4 * s.t * 2 ^ s.cf; let nb := s.dd + s.cf; let me := (Array.range 10).map me; let vm := fun n => Tm.view (me.getD n #[])
  for j in R (s.nblk nc) do discard <| ev1 (fun z => .cap (s.lanes 1 z (min s.ML (nc - s.ML * j)) false)) 0 1
  let hd ← ev1 (fun _ => .stm (4 + s.CK + s.xq)) (4 + s.CK + s.xq) 0; let gl ← s.step K1 (s.gx 10) 4; let sw ← (R ((2 * s.rho + s.ML + 3) / (s.ML + 4))).mapM fun j => (·.take (s.ML + 4)) <$> ev1 (fun _ => .seed ((s.lanes 4 j 0 false).map (·.getD 0))) 25 0
  let c ← (R ((NI + 6) / (s.ML / 2))).mapM fun _ => s.step 0 (s.gx 10); let c := (gl :: c).flatMap fun y => (R (s.ML / 2)).map (co y); let y ← s.step 4 (s.gx 4); let et := co y 0; let m := fr et 1 * et + et + 1
  let a ← [3, 2, 1, 0].foldlM (s.layer c ((hd.take (4 + s.xq)).map (vm 0))) ⟨[m * ms y 0 + m * et * ms y 1], [m, m * et], c.take NI, [], Array.replicate 10496 0, [], [], [], []⟩
  let L0 ← s.RD.mapM (s.rnd · 2); let y ← s.step 32 (s.gx 2); let S := (R 16).map (ms y); let cy := (R 8).map (co y); let sg := (R 16).map fun j => g cy (j % 4) * g cy (4 + j / 4); let Rp := (t4 (L0.map (·.P))).take (8 * CLB)
  for z in a.rs.getD 0 [] do ask (.nz (z * (z + 1)))
  let v := sm (ipk ((R (8 * CLB)).map fun i => ipk ((R 16).map fun j => a.w.getD (4096 + 64 * (2 * (i / 8) + j / 8) + 8 * (i % 8) + j % 8) 0) S) Rp :: ipk ((R 16).map fun j => sm (S.zipIdx.map fun (x, i) => .sc (s.CB i) (fr x j))) sg ::
    s.glue a et ((R s.nwd).map fun j => sm ((R 8).map fun i => .sc (TH.getD (8 * i) 0) (g Rp ((44 + j) / 2 * 8 + i))) * sm ((R 8).map fun i => .sc (TH.getD i 0) (g S (j % 2 * 8 + i)))) :: L0.map (·.v) ++ a.v)
  let L ← s.RD.mapM (s.rnd · 2); let U ← s.MU.mapM (s.rnd · 2); let e0 := a.r.map fun y => [y + 1, y]; let cr := (t4 (L.map (·.L))).take (8 * CLB + 4); let sg := sg.zipIdx.map fun (x, j) => let f := List.zipWith (fun p q => tw p.P q.L j) L L0; U.foldl (fun z r => z * tw r.P (bt e0 0 s.cb) j) (x * g f 0 * (g f 1 * g f 2) * g f 3)
  let y ← s.step 6 (s.gx 3); let b := co y 0; let b2 := fr b 1; let A ← s.rnd 4 2; let B ← s.rnd 4 2; let h ← s.step (2 * HH) (s.gx (s.rho - 1 + HH)); let H := (R HH).map (ms h); let pw := a.pw ++ (L0 ++ L ++ U).flatMap (·.w)
  let lv := List.replicate (s.ZN - 1) 0 ++ g pw 0 :: 0 :: pw.tail; let l16 := tn A.P B.P; let q2 := bt e0 (s.cb + 4) (min NI (s.cb + 7)); let q3 := bt e0 (min NI (s.cb + 7)) NI; let (q0, q1) := (bt e0 (s.cb + 0) (s.cb + 2), bt e0 (s.cb + 2) (s.cb + 4))
  ask (.chk (ms y 0 + b * sm (v :: (L ++ U).map (·.v)) + b2 * ms y 1 + b2 * b * ms y 2 + A.v + B.v + ipk ((R HH).map fun i => ipk l16 (lv.drop (16 * i))) H +
    b * sm (sg.zipIdx.map fun (x, j) => let p := q2.map (fr · j); sm (q3.zipIdx.map fun (z, i) => ipk p (H.drop (i * q2.length + s.ZN / 16)) * fr z j) * (x * tw B.P q0 j * tw A.P q1 j))))
  let ze := co h 0; ask (.nz (fr ze 64 + ze)); let zp := (List.range' 2 6).foldl (fun z i => z ++ [if i % 2 = 1 then g z (i - 1) * ze else fr (g z (i / 2)) 1]) [1, ze]
  let S4 := (Array.range 4).map fun q => mat fun i => if i / 16 = q then s.CB (i % 16) else 0; let s4 := fun q => Tm.view (S4.getD q #[]); let zf := (R 8).map fun k => [1, .view (mat fun i => Nat.repeat (fun y => y * y + y) k (Q.of (2 ^ i))) ze]
  let g2 ← s.step ((kd + 130) / 4) s.gq; let G2 := g2.1.toArray; let zl := bt zf 0 4; let z := (R (HH + 7)).map fun i => s4 3 (G2.getD (4 * i + 3) 0) + g H i
  ask (.chk (ipk ((R ((HH + 22) / 16)).map fun i => ipk (sl z (16 * i) 16) zl) (bt zf 4 8))); let ga := (R (s.t - 1)).scanl (fun x _ => x * co g2 0) (co g2 0)
  let M ← s.rnd 4 2; let N ← (R 4).mapM fun _ => s.rnd 4 2; let t := t4 (N.map (·.L)); let fold := fun (z : LV) => ipk ((R 4).map fun i => ipk t (z.drop (256 * i))) M.L; let P := fun i => (N.map (·.P)).getD i []
  let z := (R (max K1 (kd + 127))).map fun i => (if i < K1 then vm 0 (g gl.1 i) else 0) + if i < kd + 127 then .sc (Q.of 2) (s4 (i % 4) (G2.getD (i / 4) 0)) else 0; let gg := [fold z, fold (z.drop 1024)]
  let KA := ((R (s.CK / 2)).map (prs2 ((hd.drop s.xq).drop 4))).toArray; let am := (Array.range 64).map fun j => mat fun i => s.cd (Q.of (2 ^ i) * Q.of (2 ^ (j / 8))) (j % 8); let kro := fun k => if k < 8 * CX + 4 then k else k + 4
  let ka := (R (4 * CS)).map fun m => (R NKR).map fun k => let o := kro k; Tm.view (am.getD (m % 8 * 8 + o % 8) #[]) (KA.getD (o / 8 + m / 8) 0); let cy := ka.map (s.crf cr U); let ct := ka.map fold; let sw := sw.flatten
  let yp := (R s.rho).map fun j => let x := fun n => vm n (g sw (2 * j + 1)); let q := fun i => dgt (P i) (x (6 - 2 * i)) (x (7 - 2 * i)); dgt M.P (x 8) (x 9) ((NKR + 255) / 256) * vm 0 (g sw (2 * j)) * (q 0 * q 1) * (q 2 * q 3)
  let pl := fun i => g g2.2 (6 + i / 4); let W ← (R s.t).mapM fun i => ev1 (fun _ => .qry (i, 16 * (i % 4), nb) (match pl i with | .var n => n | _ => 0) (2 * CX + 6 + CS) (0, 0) [] 0 none) (2 * CX + 6 + CS) 0
  let hn ← (fun v => (vars v.1 (2 * s.t), v, [], []) : GK LV); let S8 := (Array.range 8).map fun j => mat fun i => if i % 64 / 8 = j then s.CB (i / 64 * 8 + i % 8) else 0; let uh := fun (u : LV) => [sm u, g u 0 + g u 2, g u 0 + g u 1, g u 0]
  let mc := mat fun i => Q.of (2 ^ (i % 64 / 8)) * s.CB (i / 64 * 8 + i % 8); let mh := mat fun i => if i % 64 / 8 < 4 then 0 else TH.getD (i % 64 / 8 - 4) 0 * s.CB (i / 64 * 8 + i % 8); let um := mat fun i => qs ((R 4).map fun j => TH.getD j 0 * s.cd (Q.of (2 ^ i)) (4 + j))
  let (u0, u1) := (uh B.L, uh A.L); let px := (Array.range 48).map fun k => mat fun i => if i / 16 = k / 12 ∧ i % 16 < nb then s.om (2 ^ (i % 16) / 2 ^ (k % 12)) else 0
  let ck ← W.zipIdx.mapM fun (w, i) => do
    let sa := (R (CS / 2)).map (prs2 w); let ce := ((R (CX + 3)).map (prs2 (w.drop CS))).toArray; let sq := sa.flatMap fun x => (R 8).map fun j => Tm.view (am.getD j #[]) x; let kp := fun u => ipk sa (KA.toList.drop (CX + u))
    let sy := (R NKR).map fun k => Tm.view (S8.getD (kro k % 8) #[]) (ce.getD (kro k / 8) 0); let x := (R 12).map fun k => Tm.view (px.getD (12 * (i % 4) + k) #[]) (pl i) + .con (s.om (i * 2 ^ nb / 2 ^ k)); let xf := x.map ([1, ·]); let x := g x
    let ca := (R 8).map fun j => s4 (j % 4) (g hn (2 * i + j / 4)); let xl := bt xf 0 4
    ask (.chk ((b * (.view mc (ce.getD (CX + 1) 0) + kp 1) + b2 * (.view mc (ce.getD (CX + 2) 0) + kp 2) + ipk sq cy + s.crf cr U sy) * (dgt u0 (x 0) (x 1) * dgt u1 (x 2) (x 3)) + ipk ca zp))
    pure (.view mh (ce.getD CX 0) + .sc (Q.of 2) (ipk ca (bt [[1, x 4], [1, x 4 + x 5], [1, x 4 + x 6]] 0 3)) + .view um (kp 0) +
      dgt (P 0) (x 6) (x 7) * dgt (P 1) (x 4) (x 5) * (dgt (P 2) (x 2) (x 3) * dgt (P 3) (x 0) (x 1)) * (dgt M.P (x 8) (x 9) * ipk gg [1, x 10]) +
      ipk ((R ((s.rho + 15) / 16)).map fun j => ipk xl (yp.drop (16 * j))) (bt xf 4 8) * (fold sy + ipk sq ct))
  ask (.chk (sm (ipk ck ga :: M.v :: N.map (·.v))))
def evs : List KeccakPrograms.HI := (s.run (0, 0)).2.2.1
def cks : List Ins := (s.run (0, 0)).2.2.2
end NL
/-! agreeK: VB = the views of the body, VT = those of the atoms -/
variable (VB VT : Array (Array Q)) (vid : Array Q → Nat × Q)
def formK (c : Q) : List (Q × Nat × Fm) → Option Fm
  | [] => some [(0, c)]
  | t :: l => do some (scale t.1 (← (if t.2.1 = 0 then some t.2.2 else each (vterm VT vid (VB.getD t.2.1 #[])) t.2.2)) ++ (← formK c l))
def walkK : List KeccakPrograms.HI → Array Fm → List Fm → KB → List Fm × KB
  | .ar .inp :: p, X, h, k => let r := X.size; walkK p (X ++ [lane r]) (h ++ [lane r]) k
  | .ar (.mux x _ _) :: p, X, h, k => let r := X.size; let k := k.put (.spl (X.getD x [])) r; walkK p (X ++ [lane r, lane (r + 1)]) h k
  | .ar (.form ts c) :: p, X, h, k => let y := ((formK VB VT vid c (ts.map fun t => (t.1, t.2.1, X.getD t.2.2 []))).map nf).getD (pl X.size); walkK p (X ++ [y]) h k
  | .ar i :: p, X, h, k => let y := ar VT vid 999999999 k X.size (i.map (X.getD · [])); walkK p (X ++ y.1) h y.2
  | _, _, h, k => (h, k)
/-- the body starts with the events; gives the rest and the number of registers -/
def strip : List KeccakPrograms.HI → List KeccakPrograms.HI → Nat → Option (List KeccakPrograms.HI × Nat)
  | [], p, n => some (p, n)
  | .cap a :: l, .cap b :: p, n => if a = b then strip l p n else none
  | .stm a :: l, .stm b :: p, n => if a = b then strip l p (n + a) else none
  | .step a _ :: l, .step b _ :: p, n => if a = b then strip l p (n + a.countP (· = none) + 25) else none
  | .seed _ :: l, .seed _ :: p, n => strip l p (n + 25)
  | .qry x r w _ _ _ _ :: l, .qry y u v _ _ _ _ :: p, n => if x = y ∧ r = u ∧ w = v then strip l p (n + w) else none
  | _, _, _ => none
def agreeK (ptr : Tm → Nat) (body evs : List KeccakPrograms.HI) (nh : Nat) (cks : List Ins) : Bool := match strip evs body 0 with
  | some (p, n) => let X := (List.range n).map lane; let y := walkK VB VT vid p X.toArray [] {}
    frOk VT && (List.range 128).all (fun i => im VT 128 i = if i < 64 then Q.of (2 ^ i) else 0) && KeccakPrograms.allAr p && y.1.length = nh && (cks.all fun | .chk _ | .nz _ => true | _ => false) && al VT vid ptr y.2 (X ++ y.1).toArray cks [] {}
  | none => false
end TowerProofs.ReferenceVerifier
