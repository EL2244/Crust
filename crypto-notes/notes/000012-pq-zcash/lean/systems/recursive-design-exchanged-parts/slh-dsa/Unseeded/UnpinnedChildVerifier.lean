import RecursiveGate.RunPoints
import Unseeded.UnpinnedVerifier
/-! Unpinned shapes: the child's verifier as the node calls it, with the history of the run. Wide iff k0 = 7. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
variable (q gf : Nat) (s : Sp) (L : Lq) (ls : List Lq)
def sgU : List (Nat × Bool) := let S := fun n => replicate n (6, false); let Z := fun n => replicate s.zk.toNat (n, false); let F := fun n => replicate n (6 + min gf 1, false)
  [(8, false), (4 + s.nk, true)] ++ (if s.k0 = 7 then S (s.nb + 5) ++ [(21, false), (2295, false)] ++ replicate (s.nb + 4) (9, false) ++ [(21, false)] else (189, false) :: S (s.nb + 8) ++ Z 6 ++ [(18, false)]) ++
    S 8 ++ Z 3 ++ [(192, false)] ++ F s.k0 ++ Z 6 ++ ls.flatMap (fun n => [(4, true), (4, false)] ++ F n.R) ++ (3 * q + 1, false) :: S (ls.getLastD L).m
variable {P : Hp} (t : Tw P)
/-- fold coins -/
def Tw.cf (a n : Nat) : M (List E) := do need (a + n ≤ t.hs.length); pure (R n fun i => el ((t.hs.map (·.2.1.l)).getD (a + i) []) (min gf 1))
def Tw.ru : List Lq → Lq → Nat → M (List E)
  | [], L, a => t.cs (a + 1) L.m
  | U :: l, _, a => do let u ← t.cf gf (a + 2) U.R; let v ← ru l U (a + 2 + U.R); pure (u ++ v)
/-- from alpha (segment a) on; n = steps -/
def Tw.end (n a : Nat) (y : Vo) : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  let z := s.zk.toNat; need (t.n = n); let u ← t.cs a 1; tie [y.al] u; let u ← t.cs (a + 1) 8; tie y.rl u; tie y.s (els (t.ms (a + 9 + z)) 64)
  let u ← t.cf gf (a + 10 + z) s.k0; let r ← t.ru gf ls L (a + 10 + z + s.k0 + z); tie y.rw (r.take (8 - s.k0) ++ u ++ r.drop (8 - s.k0)); pure (y, t.hs)
variable (P) (en cm : Nat → Bool) (z0 : List Tm → List Tm) (c : Nat) (ky : D Tm) (xs : List Tm)
def verUW : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  let y ← verWU (whole P en cm z0) q gf s L ls ky xs; let f := y.1; let t : Tw P := y.2.2.2; let a ← t.cs (s.nb + 9) (s.nb + 4); tie f.x a; let a ← t.cs 2 3; let b ← t.cs 2 (s.nb + 5); tie f.xz (a ++ b)
  t.end gf s L ls c (2 * s.nb + 13) ⟨t.st, f.v1, y.2.2.1, f.al, g f.sel 4, Z, f.x, f.xz, f.rl, y.2.1, f.s, f.cf, []⟩
def verUN : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  let y ← verU (whole P en cm z0) q gf s L ls ky xs; let f := y.1; let t : Tw P := y.2.2.2; let a ← t.cs 2 1; tie [f.z] a; let a ← t.cs 3 (s.nb + 8); tie f.xz a
  t.end gf s L ls c (s.nb + 11 + s.zk.toNat) ⟨t.st, f.v1, y.2.2.1, f.al, g f.sel 1, f.s6, [f.z], f.xz, f.rl, y.2.1, f.s, f.cf, []⟩
/-- over the layer (en, cm, z0) of c steps -/
def verUH := if s.k0 = 7 then verUW q gf s L ls P en cm z0 c ky xs else verUN q gf s L ls P en cm z0 c ky xs
def verUL (l : List (Bool × Bool)) (ky : D Tm) (xs : List Tm) := verUH q gf s L ls P (fun j => (l.getD j default).1) (fun j => (l.getD j default).2) (fun m => [FrameRows.xr (gk m 5) (gk xs 5)]) l.length ky xs
def verUT (P : List Tm → Hp) (ky : D Tm) (xs : List Tm) : M Vo := do let y ← verUL q gf s L ls (P xs) (stp (sgU q gf s L ls)) ky xs; pure y.1
end RecursiveGate
