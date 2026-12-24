import Region.RegionChildText
import RecursiveGate.WideChildText
/-! The region child's verifier as the node calls it, with the history of the run. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
variable (q : WideChildren.Rq) (s : Sp) (L : Lq) (ls : List Lq)
def sgR (s : Sp) (L : Lq) (ls : List Lq) : List (Nat × Bool) := let n := s.nb; let r := fun a (b : Nat) => replicate a (b, false)
  [(8, false), (4, true)] ++ r 1 189 ++ r (n + 8) 6 ++ r 1 18 ++ r n 6 ++ (sgW s L ls).drop (2 * n + 14)
def verRL (P : Hp) (l : List (Bool × Bool)) (ky : D Tm) (xs : List Tm) : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  need (0 < s.H ∧ 0 < s.R ∧ s.R ≤ 2 ^ L.R); let y ← verR (layer P l xs) q s L ls ky xs; let f := y.1; let t : Tw P := y.2.2.2; let n := s.nb; let a := 2; let b := n + 11; need (t.n = l.length)
  let u ← t.cs (a - 1) 1; tie [f.p] u; let u ← t.cs b 1; tie [f.al] u; let u ← t.cs a 1; tie [f.z] u; let u ← t.cs (b + 1) q.s; tie (f.rs.take q.s) u
  let u ← t.cs (a + 1) (n + 8); tie f.xz u; let u ← t.cs (b + 1 + n) 8; tie f.rl u
  let u ← t.cs (b + n + 10) 6; let r ← t.rp s (ls.map (·.R)) (b + n + 16); tie y.2.1 (r.take 2 ++ u ++ r.drop 2); tie f.s (els (t.ms (b + n + 9)) 64)
  pure (⟨t.st, f.v1, y.2.2.1, f.al, g f.sel 1, f.s6, f.z :: f.rs.take q.s, f.xz, f.rl, y.2.1, f.s, f.cf, [f.v3]⟩, t.hs)
def verRT (P : List Tm → Hp) (ky : D Tm) (xs : List Tm) : M Vo := do let y ← verRL q s L ls (P xs) (stp (sgR s L ls)) ky xs; pure y.1
end RecursiveGate
