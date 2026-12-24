import RecursiveVerifier.CappedNodeText
/-! Wide children: the parts of the verifier's text that make no call. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf List
def rvW (i : Nat) : K := [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da].getD i 0
def thW (i : Nat) : K := [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11].getD i 0
def xp (s j : Nat) : K := kp (.twoPow 64 s) j
/-- h in the basis ten at the point z; s = z, σ z, .. -/
def hfold (s h : List E) : M E := do let u ← fl (fun h x => do let tb ← tens (mad · ·) x; mp (tfold · tb) (cut (2 ^ x.length) h)) h (cut 3 s); pure (g u 0)
/-- the weight of the cubic rounds at their coins x; th = squares of theta, ks = the small coins -/
def omW (lt : Nat) (th lag x : List E) (ks : List Tm) (γ : E) : M E := do
  let gq := (x.drop (lt + 1)).reverse; let pt := (g gq 6 :: g x lt :: gq.drop 10 ++ x.take lt).map (· + O)
  let kq ← mp (fun a => iter (fun v => do let y ← mulk v.a v.a; pure (k y)) (lt + 12) (k (gk ks a))) (range 8); let ej ← eqM ((gq.drop 7).take 3) 6
  fl (fun o j => do
    let u ← eqM ((th.drop j).take 3) 8; let ta ← eqM ((th.drop (j + 3)).take 2) 4; let f ← mp (fun a => prod (zipWith (· + ·) pt ((kq.getD a []).drop j) ++ [g u a])) (range 8)
    let a ← dot (R 6 fun b => (g ej b, g f b + g f 6 + (g f 7).sc (xp (5 - b) j))); let b ← mlM lag ((th.drop (j + 5)).take 8); let v ← prod (a :: b :: R 6 fun i => (g gq i).sc (1 ^^^ xp (2 ^ i) j) + O)
    let τ := fun i => (g ta i).sc (thW i); dot [(v, τ 0 + τ 1 + τ 2 + τ 3), (o, γ)]) Z (range 8).reverse
/-- what the wide front hands on; x = coins of the cubic rounds -/
structure Fv where
  (mu z al a8 s0 v1 g0 g1 c : E)
  (xz cf rl s sel x lag : List E)
/-- conjugates below j of the ring weight; z = a 2^j-th root of rw -/
def rgW (lt : Nat) (f : Fv) (rw : List E) : Nat → List E → E → M E
  | 0, _, a => pure a
  | j + 1, z, a => do
    let z ← (if j = 0 then do let _ ← mp (fun i => is [(g z i, g z i)] (g rw i)) (range rw.length); pure rw else if j < 63 then mp (fun x => mad x x) z else pure z)
    let w := fun i => k (cs (rvW i)) + (g z 10).sc (rvW i ^^^ rvW (i + 1)); let u ← mad (g z 11) (w 0 + w 2) (w 0); let l ← mlM f.lag (g z 9 :: (z.drop 12).take 7)
    let y ← prod (eqPad (f.rl ++ g f.x lt :: f.x.take lt) (z.take 9 ++ z.drop 19) ++ [u, l]); let a ← dot [(y, if j < 32 then f.g0 else f.g1), (a, a)]; rgW lt f rw j z a
/-- the weight of the front at the end point -/
def weightW (lt : Nat) (f : Fv) (rw : List E) (v2 : E) : M E := do
  let u ← prod (eqPad (rw.take 3) (f.xz.take 3)); let y ← eqAt (rw.drop 3) 21; let u ← mad u y; let u ← mad u f.a8 v2; let a ← mad u f.s0
  let z ← mp (fun x => elem (hint 8 3 x.l)) rw; let b ← rgW lt f rw 64 z Z; pure (a + b)
/-- for each list level its points with their coefficients, and the row bits of the next level -/
abbrev Lw := List (List (List E × E) × Nat)
def lvW : Lw → List E → List E → E → M E
  | [], _, _, a => pure a
  | x :: l, kq, rp, a => do let e ← mp (fun q => do let y ← prod (zipWith (· + ·) q.1 kq); pure (y, q.2)) x.1; let u ← dot e a; let u ← prod (u :: rp.take x.2); lvW l (kq.drop x.2) (rp.drop x.2) u
end RecursiveVerifier.NodeText
