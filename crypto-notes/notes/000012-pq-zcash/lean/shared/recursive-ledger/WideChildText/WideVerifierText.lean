import WideChildText.WideCallFreeParts
import RecursiveVerifier.LayerVerifierText
/-! The verifier's text for wide children (plain, any number of list levels), over any hash layer. The pinned level is the opening of the plain text. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
open CompiledCircuits.FrameRows (xr)
variable (H : Hl)
/-- cubic rounds -/
def cr : Nat → H.Ts → E → M (List E × E × H.Ts)
  | 0, t, c => pure ([], c, t)
  | n + 1, t, c => do
    let m ← H.rd t 9 false; let x := H.ch m.2; let u ← mad x (el m.1 6) (el m.1 3); let u ← mad x u (c + (el m.1 3 + el m.1 6)); let c ← mad x u (el m.1 0); let o ← cr n m.2 c; pure (x :: o.1, o.2)
/-- gamma, z, the Lagrange values, coins, claim -/
def coreW (n : Nat) (t : H.Ts) : M (E × E × List E × List E × E × H.Ts) := do
  let m ← H.rd t 21 false; let y := els m.1 7; let y7 ← fl (fun s e => mad (s + e) (s + e)) Z y; let gm ← pows (H.ch m.2) 7; let h0 ← dot ((y.tail ++ [y7]).zip gm.tail) (g y 0)
  let h ← H.rd m.2 2295 false; let s ← iter (fun p => mad p p p) 9 (H.ch h.2); let _ ← div O (g s 8); let c ← hfold s ((els h.1 765).take 255 ++ h0 :: (els h.1 765).drop 255)
  let lag ← mp (fun d => div (g s 8) (g s 0 + k (cs (omK d)))) (range 256); let r ← cr H n h.2 c; pure (H.ch m.2, H.ch h.2, lag, r)
def frontW (lt : Nat) (xs : List Tm) (t : H.Ts) : M (Fv × H.Ts) := do
  let th ← iter (fun p => mad p p) 19 (H.ch t); let u0 ← H.sq t 3 false; let ps ← iter (fun p => mad p p) (lt + 13) (el u0 4); let mu ← pows (g ps (lt + 13)) 2
  let x ← er H (R 3 (fun b => k (cs (frK (3 + b)))) ++ ps.take (lt + 13)) t Z; let r ← coreW H (lt + 15) x.2.2.2; let o ← omW lt th r.2.2.1 r.2.2.2.1 (u0.drop 8) r.1
  let v ← H.rd r.2.2.2.2.2 21 false; let e := fun i => el v.1 (3 * i); let u ← mad (e 0) (e 1) (e 2); is [(o, u)] r.2.2.2.2.1
  let ap ← pows (H.ch v.2) 9; let m1 ← mad (g mu 1) (g ap 9); let m2 ← mad (g mu 2) (g ap 9); let c ← dot [(e 0, g ap 1), (e 1, g ap 2), (x.2.1, g ap 9)] (e 2)
  let u ← mad m1 (e 4) (g ap 3); let c ← dot [(e 3, u), (e 4, g ap 4)] c; let u ← mad m2 (e 6) (g ap 6); let c ← dot [(e 5, u), (e 6, g ap 7)] c
  let u ← foM (xs.map k) (x.1.take 3); let c ← mad u (g ap 8) c
  let e ← eqM (x.1.take 3) 8; let dc ← mad m2 (g e 0); let d ← mp (fun i => do let a ← mad (g ap 6) (g e i); let b ← mad (g ap 7) (g e i); pure (a.sc (dwK i), b)) (range 8)
  let w ← sr H false (ZS 8) v.2 c; let s0 ← prod w.1
  let m ← H.rd w.2.2.2 192 false; let y := els m.1 64; let u ← H.sq m.2 1 false; let sel := [Z, Z, Z, g ap 1, g ap 2, O]; let v1 ← elem (hint 10 3 ((g ap 1 :: r.2.2.2.1.drop (lt + 1) ++ w.1 ++ y).flatMap E.l))
  let a ← fl (fun a j => let f := fun (h : E → Tm) => lin 0 (R 64 fun i => ((dual.getD j #[]).getD i 0, h (g y i))); dot [(el u (4 * (j / 32)), ⟨f E.a, f E.b, f E.c⟩), (a, a)]) Z (range 64).reverse
  pure (⟨g mu 1, r.2.1, g ap 1, g ap 8, s0, v1, el u 0, el u 4, w.2.1 + v1 + a, x.1.take 3 ++ x.1, [g ap 3, g ap 4, m1, g ap 5, Z, Z, Z, Z, dc.sc (dwK 0)] ++ ZS 7 ++ d.map (·.1) ++ d.map (·.2), w.1, y, sel, r.2.2.2.1, r.2.2.1⟩, m.2)
/-- a list level: row bits, depth, strata, grinding, position bits -/
structure Lq where (R d t g m : Nat)
variable (s : Sp)
/-- from the pinned root on; table l, of W words a column, is the last list level; f folds a column -/
def pin (l : Nat) (L : Lq) (W : Nat) (root : D Tm) (f : List Tm → M E) (t : H.Ts) (c : E) : M (Op × List (List E × E) × H.Ts) := do
  let rt ← H.rd t 4 true; let sd ← H.sq rt.2 ((2 * s.r + 5) / 8) true; let gg ← H.rd rt.2 (s.k1 + 1) false
  let A ← H.opn gg.2 l L.d L.t L.g W L.m root fun x p => do let y ← f x; pure (y, p.map k)
  let g0 ← pows A.2 L.t; let c ← dot ((A.1.map (·.1)).zip g0.tail) c; let r1 ← sr H false (ZS s.kk) gg.2 c; let c1 ← eqM r1.1 (2 ^ s.kk)
  let rb ← sr H false (ZS s.mm) r1.2.2.2 r1.2.1; let h ← H.rd rb.2.2.2 (3 * s.H) false; let z0 := H.ch h.2; let u ← vars true (hint 1 1 (O.l ++ (k z0.c).l)); is [(k z0.c, k (gk u 0))] O
  let ze ← iter (fun p => mad p p p) (s.mq - 1) z0; let g2 ← H.rd h.2 (s.k2 + 1) false; let fin := els h.1 s.H; need (2 ≤ s.mq ∧ s.H + 2 ≤ 2 ^ s.mq)
  let tb ← tens (mad · ·) ze; let a ← tfold (R (s.H + 2) fun a => k (gk g2.1 (2 ^ s.mm * a + 2 ^ s.mm - 1))) tb; let b ← tfold fin tb; let u ← prod (rb.1.map (· + O)); is [(a, u)] b
  let io ← mp (fun x => div O (x + O)) rb.1; let z1 := g ze 1 + z0
  let D ← H.opn g2.2 (l + 1) s.d1 s.t1 s.g1 (3 * 2 ^ s.kk) (s.mm + s.mq) (q4 rt.1 0) fun x p => do
    let v ← dot (c1.zip (els x (2 ^ s.kk))); let u ← prod (zipWith (· + k ·) io p); let e ← elem (hint 3 3 ([u, v, z0, z1].flatMap E.l)); is [(u, v), (k e.b, z0), (k e.c, z1)] (k e.a)
    let y ← mulk (gk p s.mm) e.c; let y ← mulk (gk p s.mm) (xr y e.b); pure ((⟨cs 0, xr y e.a, cs 0⟩ : E), x, p)
  let g1 ← pows D.2 s.t1; let c ← dot ((D.1.map (·.1)).zip g1.tail) rb.2.1; let ri ← sr H false (ZS s.li) g2.2 c; let ra ← sr H false (ZS s.mq) ri.2.2.2 ri.2.1
  pure (⟨O, ra.2.1, [], [], r1.1 ++ rb.1, fin, ri.1, ra.1, [], g1.tail, sd, gg.1.take s.k1, g2.1.take s.k2, [], D.1, []⟩, (A.1.map (·.2)).zip g0.tail, ra.2.2.2)
/-- table l has n rows dc; gives the coins of its rows, all later coins, the points of the levels -/
def opL : List Lq → Lq → Nat → Nat → Nat → (List Tm → List E) → D Tm → H.Ts → E → M (List E × List E × Lw × Op × H.Ts)
  | [], L, l, n, W, dc, root, t, c => do
    let r ← sr H false (ZS L.R) t c; let e ← eqM r.1 n; let o ← pin H s l L W root (fun x => dot (e.zip (dc x))) r.2.2.2 r.2.1; pure (r.1, o.1.r1 ++ o.1.ra.take s.mh, [(o.2.1, L.m)], o.1, o.2.2)
  | U :: ls, L, l, n, W, dc, root, t, c => do
    let r ← sr H false (ZS L.R) t c; let e ← eqM r.1 n; need (0 < L.m); let rt ← H.rd r.2.2.2 4 true; let p ← iter (fun p => mad p p p) (L.m - 1) (H.ch rt.2); let v ← H.rd rt.2 4 false
    let A ← H.opn v.2 l L.d L.t L.g W L.m root fun x p => do let y ← dot (e.zip (dc x)); pure (y, p.map k)
    let gm ← pows A.2 (L.t + 1); let c ← dot ((el v.1 0 :: A.1.map (·.1)).zip gm.tail) r.2.1; let o ← opL ls U (l + 1) (2 ^ U.R) (3 * 2 ^ U.R) (els · (2 ^ U.R)) (q4 rt.1 0) v.2 c
    pure (r.1, o.1 ++ o.2.1, ((p :: A.1.map (·.2)).zip gm.tail, U.R) :: o.2.2.1, o.2.2.2)
/-- all after the first root m -/
def tailW (L : Lq) (ls : List Lq) (xs : List Tm) (m : List Tm × H.Ts) : M (Fv × List E × E × H.Ts) := do
  let f ← frontW H (s.nb - 11) xs m.2; let o ← opL H s ls L 0 s.R s.R (·.map k) (q4 m.1 0) f.2 f.1.c
  let rp := o.2.1; let rw := rp.take (8 - L.R) ++ o.1 ++ rp.drop (8 - L.R); let v2 ← elem (hint 5 3 ((f.1.xz.drop 6 ++ rw ++ f.1.cf).flatMap E.l))
  let a ← weightW (s.nb - 11) f.1 rw v2; let kq ← kap rp; let b ← lvW o.2.2.1 kq rp Z; closing s o.2.2.2.1 [] (a + b); pure (f.1, rw, v2, o.2.2.2.2)
/-- the layer once started -/
@[reducible] def Hl.mid : Hl := { H with start := fun ky => do need false; H.start ky }
/-- the verifier at a wide shape: s = nb, rows, pinned level; leaves the front's data, the end point, v2 and the last state -/
def verW (L : Lq) (ls : List Lq) (ky : D Tm) (xs : List Tm) : M (Fv × List E × E × H.Ts) := do
  let t ← H.start ky; need (xs.length = 8); let t ← H.ab t xs false; let m ← H.rd t 4 true; tailW H.mid s L ls xs m
end RecursiveVerifier.NodeText.WideChildren
