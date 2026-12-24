import SignerRows.MeaningfulWords
/-! THE ROW TEXT: g relaxed verifiers of the AES proof signature (plain key) with one shared appendix. Values V are words of K, E pairs (elements of L). -/
namespace VerifierRows
open TowerField CompiledCircuits List
structure Par where
  (IO CB DUAL D1 D2 net : List K)
  (x lin : List (List (Nat × Nat)))
  (id ng nw npub fmt N hh k l eta g1 gq cap nz : Nat)
variable [Hc] (P : Par)
def lg (v : Nat) : Nat := if v < 2 then 0 else (v - 1).log2 + 1
namespace Par
def hb := lg P.N
def nc := P.N / 2 ^ P.hh
def kap := lg P.k
def d := P.k + P.l - 1
def T := (P.ng + 4 * 2 ^ P.nz - 1) / (4 * 2 ^ P.nz)
def nt := lg P.T
def n := P.nz + P.nt
def gt := lg P.n
def ww := P.nw / 8
def kr := (P.ww + P.k - 1) / P.k
def npad := P.T + 9 + 2 * P.nz
def hz := (P.kr * P.k - P.ww) / 2
def lr := max 2 ((P.npad - P.hz + 2 + P.k - 1) / P.k)
def rows := P.kr + 2 * P.lr + 2
def nr := P.rows + 2 + P.eta
/-- pad q sits in cells c and c + s -/
def pads : List (Nat × Nat) := ((range P.lr).flatMap (fun r => ((range P.k).drop (if r < 2 then 1 else 0)).map (2 * r * P.k + ·, P.k)) ++ (range P.hz).map ((2 * P.lr + 2) * P.k + P.ww + 2 * ·, 1)).take P.npad
def pw := P.npub / 8 + 1
def pr := (P.pw + P.k - 1) / P.k
def nh := P.kr + P.pr
def nl := P.lin.length / 16
def sym (s : Nat) : Nat × Nat := if s < P.ww then (s / P.k, s % P.k) else (P.kr + (s - P.ww) / P.k, (s - P.ww) % P.k)
/-- the byte a in K; dual basis word i to the power 2^J -/
def io (a : Nat) : K := ((range 8).filter a.testBit).foldl (· ^^^ P.IO[·]!) 0
def dj (J i : Nat) : K := fro J P.DUAL[i]!
def pt (p : Nat) : K := ((range 16).filter p.testBit).foldl (· ^^^ P.CB[·]!) 0
/-- whole plain BLAKE3 on tag | head | v -/
def H (role : String) (v : List V) (hd : List V := replicate 4 Z) : Xof := hw s!"LS-AES P {P.fmt} {role}" hd v
def gid : List V := (ds ((P.H "gid" ((P.net ++ [6, P.id, P.N + P.k * 2 ^ 16 + P.l * 2 ^ 32 + P.eta * 2 ^ 48, P.g1 + P.gq * 2 ^ 16 + P.cap * 2 ^ 32 + P.nz * 2 ^ 48, P.hh, 0].map n64).map C)).out Z false) 0).map C
end Par
def es : List α → List (α × α) | a :: b :: l => (a, b) :: es l | _ => []
def fl (l : List (α × α)) : List α := l.flatMap fun x => [x.1, x.2]
def rdE (n : Nat) : M (List E) := es <$> rd (2 * n)
def eqt (r T : List E) : List E := r.foldl (fun T y => let p := T.map (mu y); (T.zipWith (ad [·, ·]) p) ++ p) T
/-- sum over v < n of eq(a, v) eq(b, v), and the full product; highest variable first -/
def msk : List (E × E) → Nat → E × E
  | [], _ => (E1, E1)
  | (a, b) :: r, n => let h := 2 ^ r.length; let (m, f) := msk r (if n ≤ h then n else if n < 2 * h then n - h else h); let t := ad [a, b, E1]; let F := mu f t
    if 2 * h ≤ n then (F, F) else let ab := mu a b; (if n ≤ h then mu (ad [t, ab]) m else dot [(ab, ad [f, m])] F, F)
/-- new state and nc coin words from the blocks x + hi + 2^s f; gr low bits of word 3 are 0 -/
def coins (H : Xof) (x : V) (hi gr nc s : Nat) : M (List V × List V) := do
  let o := H.out (X [x, C (n64 hi)]) (2 < nc); if gr ≠ 0 then low o[3]! gr
  pure (o.take 4, ([1, 2, 3].foldl (fun r f => if r.length < nc then r ++ H.out (X [x, C (n64 (hi + f * 2 ^ s))]) (4 < nc - r.length) else r) (o.take 2 ++ o.drop 4)).take nc)
abbrev Tr := StateT (List V × Nat) (M)
/-- a round of the signature on the message v -/
def round (v : List V) (gr nc nb : Nat) : Tr (List V) := fun (st, e) => do
  let x ← if gr = 0 then pure Z else nonce (8 * nb)
  let q := if 116 < v.length then 116 else 0; let st := if q = 0 then st else (P.H "abs" (st ++ v.take q)).out (C (n64 e)) false
  let (st, o) ← coins (P.H "round" (st ++ v.drop q)) (S 4 x) (e * 2 ^ 26) gr nc 0; pure (o, st, e + 1)
/-- n elements in, nc out -/
def rn (n gr nc : Nat) (nb := 1) : Tr (List E × List E) := do let v ← rd (2 * n); pure (es v, es (← round P v gr (2 * nc) nb))
structure Rec where
  (sid cap st G R J : List V)
  (z de rho Vv Lh lw h at' ka : List E)
/-- one record up to its columns -/
def front (m pk : List V) : M Rec := do
  let gd := P.gid; let T := P.T; let k := P.k; let sid := (P.H "sid" (pk ++ m) gd).out Z false; let cap ← rd (4 * P.nc)
  StateT.run' (s := ((P.H "root" cap sid).out Z false, 0)) do
  let G ← round P (gd ++ pk ++ m) P.g1 (P.rows + 1 + P.eta) 3
  let R ← rd (P.eta * (P.d + 1)); let ta := es (← round P R P.gt (2 * P.n) 2)
  let (m0, r) ← rn P 3 3 1 2; let r := r[0]!; let Rz ← (range P.nz).mapM fun _ => rn P 2 1 1; let z := Rz.flatMap (·.2); let (cp, chi) ← rn P 1 0 1; let chi := chi[0]!
  let (e0, d0) ← rn P (T + 1) 0 1; let (o1, d1) ← rn P 1 0 1; let (o2, co) ← rn P 1 0 (1 + T + P.nl); let Rd ← (range 3).mapM fun _ => rn P 1 0 1
  let eps := e0.take T; let o := e0.drop T ++ o1 ++ o2 ++ Rd.flatMap (·.1); let de := d0 ++ d1 ++ co.take 1 ++ Rd.flatMap (·.2)
  let Rc ← (range P.kap).mapM fun _ => rn P 2 1 1; let rho := Rc.flatMap (·.2); let v ← rd (2 * P.d); let J ← round P v P.gq ((P.l + 64 / P.hb - 1) / (64 / P.hb)) 3; let Vv := es v ++ (← rdE 1)
  let f := chains ((r, 2) :: (z ++ rho).map (·, 1) ++ o.zipIdx.map fun x => (x.1, 2 ^ x.2)); let p0 := ad [f 0 2, r]
  let zw := [p0, mu r p0, mu (f 0 1) p0] ++ (range P.nz).flatMap fun i => [ad [ta[i]!, z[i]!], ad [ta[i]!, f (1 + i) 1]]
  let Lh := (range 4).map fun i => ad [mu r (f 0 1), ck (P.pt i) (f 0 1), ck (fro 1 (P.pt i)) r, if i = 0 then E1 else E0]
  let th := (co.drop 1).take T; let ce := (eqt (ta.drop P.nz) [chi]).take T
  let y := dot ((chi, dot (zw.zip (m0 ++ Rz.flatMap (·.1)))) :: de.zip o ++ th.zip eps) (ad (cp ++ (range 6).map fun s => f (1 + P.nz + P.kap + s) (2 ^ s)))
  let y := (range P.kap).foldl (fun y s => dot [(rho[s]!, y), (ad [rho[s]!, f (1 + P.nz + s) 1], Rc[s]!.1[1]!)] Rc[s]!.1[0]!) y
  let Eq := eqm rho; let h ← rdE P.nh; unit Eq.getLast!; let pv := (pk ++ [O]).map (·, Z)
  zero (dot (Eq.zip (Vv.drop P.l) ++ (range P.pr).map fun i => (h[P.kr + i]!, dot (((pv.drop (k * i)).take k).zip Eq))) y)
  let pad := P.pads.zipIdx.map fun ((c, s), q) => let b := c % k; ((c / k, s), q, (th ++ de ++ zw)[q]!, if 1 < s then Eq[b]! else ad [Eq[b]!, ez Eq[b + 1]!])
  let w := (pad.map (·.1)).eraseDups.foldl (fun w (a, s) => let (u, v) := (pad.filter (·.1 = (a, s))).partition (·.2.1 < T + 6); let y := dot (u.map (·.2.2) ++ [(chi, dot (v.map (·.2.2)))])
    let w := w.set a (ad [w[a]!, y]); if 1 < s then w.set (a + 1) (ez y) else w) (replicate (P.rows - P.kr) E0 ++ h.take P.kr)
  let u := ad (P.CB.zipWith ck rho)
  pure ⟨sid, cap, (← get).1, G, R, J, z, de, rho, Vv, Lh, co.drop (1 + T), h, (w.set (P.rows - P.kr - 2) u).set (P.rows - P.kr - 1) (ez u), (range T).flatMap fun t => [eps[t]!, ce[t]!, mu th[t]! ce[t]!]⟩
def te (v : List E) (n : Nat) : List E := v.foldl (fun T a => T ++ (T.take (n - T.length)).map (mu a)) [E1]
/-- the opened columns: index bits, leaf, path, top, the merged column equation; indices differ -/
def columns (psi : List E) (w : Rec) : M Unit := do
  let U := (range (P.d + 1)).map fun i => dot (psi.zipIdx.map fun (p, e) => ((w.R[e * (P.d + 1) + i]!, Z), p)) w.Vv[i]!
  let rw := (w.at' ++ [E1, (Z, O)]).zipIdx.map (fun (a, r) => dot (psi.zipIdx.map fun ((p, e) : E × Nat) => ((w.G[e + r]!, Z), p)) a) ++ psi; let f := 64 / P.hb
  let B ← w.J.zipIdx.mapM fun (j, i) => bits j (P.hb * min f (P.l - f * i))
  let xs ← (range P.l).mapM fun i => do
    let b := (B[i / f]!.drop (P.hb * (i % f))).take P.hb; let cl ← rd P.nr; let sb ← rd (4 * P.hh)
    let kk := (range P.hh).foldl (fun kk v => node (X [addr P.hh b (v + 1), C (n64 ((v + 1) * 2 ^ 24))]) (P.H "node" [Z] w.sid).cv b[v]! kk ((sb.drop (4 * v)).take 4)) ((P.H "leaf" cl w.sid).out (addr P.hh b 0) false)
    top P.nc w.cap (b.drop P.hh) kk
    let xf := (range (lg (P.d + 1))).map fun q => fx (X (P.CB.zipWith (S · ·.1) (b.drop q)), Z); let xl := te (xf.take 3) 8; let xh := te (xf.drop 3) (P.d / 8 + 1)
    zero (dot (xl.zip U ++ xh.zipIdx.tail.map (fun (x, a) => (x, dot (xl.zip (U.drop (8 * a))))) ++ (cl.map (·, Z)).zip rw))
    pure xf[0]!
  differ xs
/-- a round of the appendix -/
def ar (g : Nat) (v : List E) (gr nc : Nat) : Tr (List E) := fun (st, e) => do
  let v := fl v; let q := (v.length - 1) / 116; let st := (range q).foldl (fun st i => (P.H s!"appabs {g}" (st ++ (v.drop (116 * i)).take 116)).out (C (n64 (e * 2 ^ 26 + i))) false) st
  let x ← if gr = 0 then pure Z else nonce 24
  let (st, o) ← coins (P.H s!"app {g}" (st ++ v.drop (116 * q))) x (e * 2 ^ 26) gr (2 * nc) 24; pure (es o, st, e + 1)
def grp [BEq α] (l : List (α × β)) : List (α × List β) := (l.map (·.1)).eraseDups.map fun a => (a, (l.filter (·.1 == a)).map (·.2))
/-- the table f at the point xi, on the shared coins (fq i J = coin i to the power 2^J; fs the same for the descent); ls = weights of the linear claims -/
def table (fq fs : Nat → Nat → E) (xi ek lo hi ls : List E) : E :=
  let n := P.n; let nr := n - 1 - P.kap; let l8 := eqm (xi.take 3)
  let pa := grp (P.x.zipIdx.flatMap fun (f, u) => f.map fun (v, a) => ((v / 16, u / 16), v % 16, u % 16, a)); let fz := pa.map (·.2); let cm := fz.foldl (fun m f => if fz.count m < fz.count f then f else m) []
  let (pt, rest) := pa.partition fun x => x.2 == cm && x.1.1 < P.ng / 16; let rest := rest.mergeSort (·.1.1 ≤ ·.1.1)
  let cs := grp (hi.zipIdx.map fun (h, u) => ((rest.filter (·.1.2 = u)).flatMap fun x => x.2.map fun y => (16 * x.1.1 + y.1, y.2), h))
  let la := cs.flatMap fun (f, h) => let h := if h.length < 3 then ad h else fx (ad h); let t := (range 16).map fun j => mu h lo[j]!; f.map fun (v, j, a) => (v, a, t[j]!)
  let G := [0, 7].map fun j => (range (8 * (P.ww + P.pw))).toArray.map fun v => let q := la.filter (·.1 = v); let y := ad (q.map fun x => ck (fro j (P.io x.2.1)) x.2.2); if 3 < q.length then fx y else y
  let Hs := (range (2 ^ (n - 2))).map fun v => ad ((pt.filter (·.1.1 = v)).map fun x => hi[x.1.2]!); let el := (ek.take 2).map fun e => l8.map (mu e)
  let F := (range 64).map fun J => let j := J % 8; let t := pr (n - 2) ((range (n - 1)).map (fun i => ad [fq i J, xi[3 + i]!, E1]) ++ [ad ((range 2).flatMap fun e => (range 8).map fun i => ck (kmul (P.dj J i) ([P.D2, P.D1][e]!)[j]!) (el[e]!)[i]!)])
    (t[0]!, t[1]!) :: if j ≠ 0 ∧ j ≠ 7 then [] else
    let ec := (eqm ((range P.kap).map (fq · J))).map fx; let er := (eqm ((range' P.kap nr).map (fq · J))).take P.kr ++ (range' (n - 1) P.pr).map (fq · J)
    let a := eqm ((range' 1 3).map (fq · J)); let a := if 7 < n then a.map fx else a; let b := eqm ((range' 4 (n - 5)).map (fq · J))
    let f := [0, 1].map fun t => ad ((cm.filter (·.1 / 8 = t)).map fun (i, u, a) => ck (kmul (P.dj J (i % 8)) (fro j (P.io a))) lo[u]!)
    let z := (range (P.ww + P.pw)).map fun s => ((P.sym s).1, ec[(P.sym s).2]!, ad ((range 8).map fun i => ck (P.dj J i) (G[j / 7]!)[8 * s + i]!))
    (ek[2 - j / 7]!, dot (er.zipIdx.map (fun (e, r) => (e, dot ((z.filter (·.1 = r)).map (·.2)))) ++ [(dot (b.zipIdx.map fun (y, r) => (y, dot (a.zip (Hs.drop (8 * r))))), dot [(fq 0 J, ad f)] f[0]!)])) ::
    if j = 7 then [] else ls.zipIdx.map fun (w, q) =>
      let z := (range 16).flatMap fun i => P.lin[16 * q + i]!.map fun (v, a) => let y := ck (kmul (kmul (P.dj J (v % 8)) (P.io a)) (n64 (2 ^ (i % 8)))) ec[(P.sym (v / 8)).2]!; ((P.sym (v / 8)).1, if 8 ≤ i then ez y else y)
      (w, dot (er.zipIdx.map fun (e, r) => (e, ad ((z.filter (·.1 = r)).map (·.2)))))
  ([4, 3, 2, 1, 0].foldl (fun F s => (range (2 ^ s)).map fun j => dot [(fs s j, F[j + 2 ^ s]!)] F[j]!) ((range 32).map fun j => dot (F[j]! ++ [(fs 5 j, dot F[j + 32]!)])))[0]!
/-- g records and the appendix; gives key and message of each seat -/
def rows (g : Nat) : M (List V) := do
  let n := P.n; let nr := n - 1 - P.kap; let T := P.T; let io ← (range g).mapM fun _ => rd 8; let W ← io.mapM fun x => front P (x.take 4) (x.drop 4)
  StateT.run' (s := (P.gid, 0)) do
  let co ← ar P g (W.flatMap fun w => es w.st ++ w.h) (lg nr) (P.eta + nr + P.pr); let p := co.drop P.eta
  W.forM fun w => columns P (co.take P.eta) w
  let Er := (eqm (p.take nr)).take P.kr ++ p.drop nr
  let A ← (range P.kap).mapM fun _ => do let x ← rdE g; pure (x, (← ar P g x 0 1)[0]!)
  let fq := chains ((A.map (·.2) ++ p).map (·, 63))
  let D ← [5, 4, 3, 2, 1, 0].mapM fun s => do let x ← rdE g; pure (x, ← ar P g x (if s = 0 then lg g else 0) (if s = 0 ∧ 1 < g then 2 else 1))
  let D := D.reverse; let ga := D[0]!.2.getLast!; let sg := D.map (·.2[0]!); let fs := chains (sg.zipIdx.map fun x => (x.1, 2 ^ x.2 - 1))
  let t := W.zipIdx.foldl (fun t (w, i) => let u := D.map (·.1[i]!); let f := chains (u.zipIdx.map fun x => (x.1, 2 ^ x.2))
    dot (w.de.zip u ++ sg.zipIdx.map (fun (y, s) => (y, f s (2 ^ s))) ++ [(ga, t)]) ((A.zip w.rho).foldl (fun t (a, r) => dot [(ad [a.2, r], a.1[i]!)] t) (dot (Er.zip w.h)))) E0
  let Q ← (range (n + 4)).mapM fun _ => do let m ← rdE 2; pure (m, (← ar P g m 1 1)[0]!)
  let xi := Q.map (·.2); let f := chains (xi.map (·, 1)); let t := Q.zipIdx.foldl (fun t ((m, x), s) => dot [(x, t), (ad [x, f s 1], m[1]!)] m[0]!) t
  let eh := eqm (xi.take 2); let ek := eqm (xi.drop (2 + n)); let etk := ((eqm ((xi.drop (2 + P.nz)).take P.nt)).take T).flatMap fun a => (ek.take 3).map (mu a)
  let lo := (eqm (xi.take 4)).map fx; let a := (eqm ((xi.drop 4).take 3)).map fx; let b := eqm ((xi.take (2 + n)).drop 7); let hi := (range (P.ng / 16)).map fun i => mu b[i / 8]! a[i % 8]!
  let ls := (lo.take P.nl).map fun y => mu ek[3]! (mu hi[0]! y)
  let r := W.foldl (fun r w => let (a, b) := msk ((xi.drop 2).zip w.z).reverse ((P.ng - (T - 1) * 4 * 2 ^ P.nz) / 4); let y := etk.zip w.ka
    dot ((ga, r) :: ls.zip w.lw ++ [(dot (eh.zip w.Lh), dot [(b, dot (y.take (3 * T - 3))), (a, dot (y.drop (3 * T - 3)))])])) E0
  zero (dot [(r, table P fq fs xi ek lo hi ls)] t)
  pure (io.flatMap fun x => x.drop 4 ++ x.take 4)
omit [Hc] in
def stm (c : Cf) (g : Nat) : Stm := let _ := Hc.mk c; toStm (rows P g)
end VerifierRows
