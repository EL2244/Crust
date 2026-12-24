import Unseeded.UnpinnedVerifier
/-! The verifier's text for a plain narrow child with a region in 2^(nb-s) copies, over any hash layer. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
/-- region bits, the region's blocks b0 .. b1 - 1 -/
structure Rq where (s b0 b1 : Nat)
structure Fq where
  (mu z s6 al a8 s0 v1 g0 g1 c v3 p : E)
  (xz cf rl s sel rs : List E)
variable (H : Hl)
variable (q : Rq)
/-- from bit b on: v3 scaled, the sums of eq eq below b0, below b1, over all blocks -/
def blks : List (E × E) → Nat → E × E × E × E → M (E × E × E × E)
  | [], _, y => pure y
  | x :: l, b, y => do
    let p1 ← mad x.1 x.2; let e := x.1 + x.2 + O; let p0 := e + p1; let v ← (if q.s ≤ b then mad y.1 p0 else pure y.1); let f := fun (n : Nat) u => if n.testBit b then dot [(p0, y.2.2.2), (p1, u)] else mad p0 u
    let u ← f q.b0 y.2.1; let w ← f q.b1 y.2.2.1; let a ← mad y.2.2.2 e; blks l (b + 1) (v, u, w, a)
/-- the claim: the whole matrix term, v3; h = what the hint reads -/
def claim (v1 : E) (x rs h : List E) : M (E × E) := do
  let v3 ← elem (hint 11 3 (h.flatMap E.l)); let y ← blks q ((x.take q.s).zip (rs.take q.s)) 0 (v3, Z, Z, O); let u ← mad v1 (y.2.2.2 + y.2.1 + y.2.2.1) y.1
  let e ← prod (eqPad (x.drop q.s) (rs.drop q.s)); let u ← mad u e; pure (u, v3)
variable (nb : Nat)
/-- the front, up to the levels; t has absorbed the first root -/
def frontR (xs : List Tm) (t : H.Ts) : M (Fq × H.Ts) := do
  let ps ← iter (fun p => mad p p) (nb + 2) (H.ch t); let mu ← pows (g ps (nb + 2)) 2
  let m ← H.rd t 189 false; let z := H.ch m.2; let zp ← iter (fun p => mad p p) 6 z; let s6 := g zp 6 + g zp 4 + (g zp 2 + z); let _ ← div O s6; let c ← horner z (els m.1 63); let c ← mad c s6
  let x ← er H (R 6 (fun b => k (cs (frK b))) ++ ps.take (nb + 2)) m.2 c; let xz := x.1
  let v ← H.rd x.2.2.2 18 false; let ap ← pows (H.ch v.2) 8; let e := fun i => el v.1 (3 * i); let c := x.2.1
  let c ← dot [(e 0, e 1 + g ap 1), (e 1, g ap 2)] c; let u ← mad (g mu 1) (e 3) (g ap 3); let c ← dot [(e 2, u), (e 3, g ap 4)] c; let u ← mad (g mu 2) (e 5) (g ap 6); let c ← dot [(e 4, u), (e 5, g ap 7)] c
  let u ← foM (xs.map k) (xz.take 3); let c ← mad u (g ap 8) c
  let e ← eqM ((xz.drop 3).take 3) 8; let dc ← mad (g mu 2) (g e 0); let d ← mp (fun i => do let a ← mad (g ap 6) (g e i); let b ← mad (g ap 7) (g e i); pure (a.sc (dwK i), b)) (range 8)
  let r ← sr H false (ZS (nb + 8)) v.2 c; let rs := r.1.take nb; let rl := r.1.drop nb; let s0 ← prod (rl ++ rs)
  let m ← H.rd r.2.2.2 192 false; let w := els m.1 64; let u ← H.sq m.2 1 false; let sel := [g ap 1, g ap 2, O]; let v1 ← elem (hint 4 3 ((z :: sel ++ xz.take 8 ++ rl ++ w).flatMap E.l))
  let o ← claim q v1 (xz.drop 8) rs (z :: sel ++ xz ++ rl ++ rs ++ w)
  let a ← fl (fun a j => let f := fun (h : E → Tm) => lin 0 (R 64 fun i => ((dual.getD j #[]).getD i 0, h (g w i))); dot [(el u (4 * (j / 32)), ⟨f E.a, f E.b, f E.c⟩), (a, a)]) Z (range 64).reverse
  pure (⟨g mu 1, z, s6, g ap 1, g ap 8, s0, v1, el u 0, el u 4, r.2.1 + o.1 + a, o.2, H.ch t, xz, [g ap 3, g ap 4, g mu 1, g ap 5, Z, Z, Z, Z, dc.sc (dwK 0)] ++ ZS 7 ++ d.map (·.1) ++ d.map (·.2), rl, w, sel, rs⟩, m.2)
/-- conjugates j .. j + n - 1 of the ring weight; a, b = the two coins -/
def rgR (rw : List E) : Nat → Nat → List E → E → E → E → M E
  | 0, _, _, _, _, c => pure c
  | n + 1, j, cv, b, a, c => do
    let f := fun x => if j = 0 then pure x else mad x x; let cv ← mp f cv; let b ← f b; let a ← (if j < 32 then f a else pure a); let u ← prod (eqPad cv rw); let c ← mad u (if j < 32 then a else b) c; rgR rw n (j + 1) cv b a c
def weightR (f : Fq) (rw : List E) (v2 : E) : M E := do
  let u ← prod (eqPad (rw.take 3) (f.xz.take 3)); let y ← eqAt (rw.drop 3) 21; let u ← mad u y; let u ← mad u f.a8 v2; let a ← mad u f.s0; rgR rw 64 0 (f.rl ++ f.rs) f.g1 f.g0 a
variable (s : Sp) (L : Lq) (ls : List Lq) (xs : List Tm)
/-- seeded last level, as tailW -/
def tailR (m : List Tm × H.Ts) : M (Fq × List E × E × H.Ts) := do
  let f ← frontR H q s.nb xs m.2; let o ← opL H s ls L 0 s.R s.R (·.map k) (q4 m.1 0) f.2 f.1.c
  let rp := o.2.1; let rw := rp.take (8 - L.R) ++ o.1 ++ rp.drop (8 - L.R); let v2 ← elem (hint 5 3 ((f.1.xz.drop 6 ++ rw ++ f.1.cf).flatMap E.l))
  let a ← weightR f.1 rw v2; let kq ← kap rp; let b ← lvW o.2.2.1 kq rp Z; closing s o.2.2.2.1 [] (a + b); pure (f.1, rw, v2, o.2.2.2.2)
def verR (ky : D Tm) (xs : List Tm) : M (Fq × List E × E × H.Ts) := do let m ← headU H xs 0 ky; tailR H.mid q s L ls xs m
end RecursiveVerifier.NodeText.WideChildren
