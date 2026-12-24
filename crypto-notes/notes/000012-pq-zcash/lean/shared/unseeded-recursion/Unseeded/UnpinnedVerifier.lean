import WideChildText.WideVerifierText
/-! The verifier's text with an UNPINNED last level, narrow and wide, over any hash layer. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
/-- all later coins, the last message and its coins, the points of the levels, the claim -/
structure Uo where
  (rp fin ra : List E)
  lw : Lw
  c : E
variable (H : Hl) (q gf : Nat)
/-- ground fold rounds: a nonce is sent, the low gf bits of the state vanish, the coin is words 1..3 -/
def srG : Nat → H.Ts → E → M (List E × E × Pd × H.Ts)
  | 0, t, c => pure ([], c, [], t)
  | n + 1, t, c => do
    let m ← H.rd t 7 false; let _ ← bits (H.st m.2).a gf; let r := el (H.st m.2).l 1; let u ← mad r (el m.1 3) (c + el m.1 3); let c ← mad r u (el m.1 0); let o ← srG n m.2 c; pure (r :: o.1, o.2.1, (false, Z) :: (false, Z) :: o.2.2.1, o.2.2.2)
def srF (pd : Bool) (n : Nat) (t : H.Ts) (c : E) := if gf = 0 then sr H pd (ZS n) t c else srG H gf n t c
/-- after the row rounds of table l, of W words a column; f folds a column; the last message has q elements -/
def opU : List Lq → Lq → Nat → Nat → (List Tm → M E) → D Tm → H.Ts → E → M (Uo × H.Ts)
  | [], L, l, W, f, root, t, c => do
    let h ← H.rd t (3 * q + 1) false; let A ← H.opn h.2 l L.d L.t L.g W L.m root fun x p => do let y ← f x; pure (y, p.map k)
    let gm ← pows A.2 L.t; let c ← dot ((A.1.map (·.1)).zip gm.tail) c; let r ← sr H false (ZS L.m) h.2 c; pure (⟨r.1, els h.1 q, r.1, [((A.1.map (·.2)).zip gm.tail, L.m)], r.2.1⟩, r.2.2.2)
  | U :: ls, L, l, W, f, root, t, c => do
    need (0 < L.m); let rt ← H.rd t 4 true; let p ← iter (fun p => mad p p p) (L.m - 1) (H.ch rt.2); let v ← H.rd rt.2 4 false
    let A ← H.opn v.2 l L.d L.t L.g W L.m root fun x p => do let y ← f x; pure (y, p.map k)
    let gm ← pows A.2 (L.t + 1); let c ← dot ((el v.1 0 :: A.1.map (·.1)).zip gm.tail) c; let r ← srF H gf false U.R v.2 c; let e ← eqM r.1 (2 ^ U.R)
    let o ← opU ls U (l + 1) (3 * 2 ^ U.R) (fun x => dot (e.zip (els x (2 ^ U.R)))) (q4 rt.1 0) r.2.2.2 r.2.1
    pure ({ o.1 with rp := r.1 ++ o.1.rp, lw := ((p :: A.1.map (·.2)).zip gm.tail, U.R) :: o.1.lw }, o.2)
def cloU (o : Uo) (a : E) : M Unit := do let kq ← kap o.rp; let b ← lvW o.lw kq o.rp Z; let y ← mlM o.fin o.ra; is [(y, a + b)] o.c
variable (s : Sp) (L : Lq) (ls : List Lq)
/-- narrow: the row rounds; gives the weights of a column -/
def rowsU (m : List Tm) (t : H.Ts) (c : E) : M (Op × List E × H.Ts) := do
  let r ← srF H gf true s.k0 t c; let c0 ← eqM r.1 s.R; let y ← zr H s 6 r.2.2.2; let l3 := if s.zk then H.ch y.2 else O; let c ← mad l3 (el y.1 3) r.2.1; let c ← mad l3 c (el y.1 0)
  let us ← mp (fun i => dot ((c0 ++ [l3, l3.y, l3.y.y]).zip ((m.drop (4 + i)).map k))) (range s.ns); pure (⟨l3, c, r.1, c0, [], [], [], [], [], [], [], [], [], [], [], r.2.2.1⟩, us ++ c0 ++ [l3], y.2)
def colU (e : List E) (x : List Tm) : M E := dot (e.zip (R (s.ns + s.R) (fun i => k (gk x i)) ++ [el x (s.ns + s.R)]))
variable (xs : List Tm)
def tailU (m : List Tm × H.Ts) : M (Fo × List E × E × H.Ts) := do
  let f ← front H s xs m.2; let o ← rowsU H gf s m.1 f.2 f.1.c; let u ← opU H q gf ls L 0 s.w0 (colU s o.2.1) (q4 m.1 0) o.2.2 o.1.c
  let rp := u.1.rp; let rw := rp.take (8 - s.k0) ++ o.1.rr ++ rp.drop (8 - s.k0); let v2 ← elem (hint 5 3 ((f.1.xz.drop 6 ++ rw ++ f.1.cf).flatMap E.l)); let a ← weight s f.1 o.1 rp rw v2; cloU u.1 a; pure (f.1, rw, v2, u.2)
def tailWU (m : List Tm × H.Ts) : M (Fv × List E × E × H.Ts) := do
  let f ← frontW H (s.nb - 11) xs m.2; let r ← srF H gf false L.R f.2 f.1.c; let e ← eqM r.1 s.R; let u ← opU H q gf ls L 0 s.R (fun x => dot (e.zip (x.map k))) (q4 m.1 0) r.2.2.2 r.2.1
  let rp := u.1.rp; let rw := rp.take (8 - L.R) ++ r.1 ++ rp.drop (8 - L.R); let v2 ← elem (hint 5 3 ((f.1.xz.drop 6 ++ rw ++ f.1.cf).flatMap E.l)); let a ← weightW (s.nb - 11) f.1 rw v2; cloU u.1 a; pure (f.1, rw, v2, u.2)
/-- statement and first root, with n more words -/
def headU (n : Nat) (ky : D Tm) : M (List Tm × H.Ts) := do let t ← H.start ky; need (xs.length = 8); let t ← H.ab t xs false; H.rd t (4 + n) true
/-- L = level 0, ls = the others -/
def verU (ky : D Tm) (xs : List Tm) : M (Fo × List E × E × H.Ts) := do let m ← headU H xs s.nk ky; tailU H.mid q gf s L ls xs m
def verWU (ky : D Tm) (xs : List Tm) : M (Fv × List E × E × H.Ts) := do let m ← headU H xs 0 ky; tailWU H.mid q gf s L ls xs m
end RecursiveVerifier.NodeText.WideChildren
