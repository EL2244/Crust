import RecursiveGate.RunPoints
import WideChildText.WideVerifierText
/-! The text of a wide child's verifier, as the node calls it. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
variable (s : Sp) (L : Lq) (ls : List Lq)
def sgW : List (Nat × Bool) := let S := fun n => replicate n (6, false)
  [(8, false), (4, true)] ++ S (s.nb + 5) ++ [(21, false), (2295, false)] ++ replicate (s.nb + 4) (9, false) ++ [(21, false)] ++ S 8 ++ [(192, false)] ++ S L.R ++ ls.flatMap (fun n => [(4, true), (4, false)] ++ S n.R) ++
    [(4, true), (s.k1 + 1, false)] ++ S (s.kk + s.mm) ++ [(3 * s.H, false), (2 ^ s.mm * (s.H + 3), false)] ++ S (s.li + s.mq)
/-- with the history of the run -/
def verWL (P : Hp) (l : List (Bool × Bool)) (ky : D Tm) (xs : List Tm) : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  need (0 < s.H ∧ 0 < s.R ∧ s.R ≤ 2 ^ L.R); let y ← verW (layer P l xs) s L ls ky xs; let f := y.1; let t : Tw P := y.2.2.2; let n := s.nb; need (t.n = l.length)
  let a ← t.cs (2 * n + 13) 1; tie [f.al] a; let a ← t.cs (n + 9) (n + 4); tie f.x a; let a ← t.cs 2 3; let b ← t.cs 2 (n + 5); tie f.xz (a ++ b); let a ← t.cs (2 * n + 14) 8; tie f.rl a
  let a ← t.cs (2 * n + 23) L.R; let r ← t.rp s (ls.map (·.R)) (2 * n + 23 + L.R); tie y.2.1 (r.take (8 - L.R) ++ a ++ r.drop (8 - L.R)); tie f.s (els (t.ms (2 * n + 22)) 64)
  pure (⟨t.st, f.v1, y.2.2.1, f.al, g f.sel 4, Z, f.x, f.xz, f.rl, y.2.1, f.s, f.cf, []⟩, t.hs)
/-- P xs = the primitives, with the keys of the statement's rank -/
def verWT (P : List Tm → Hp) (ky : D Tm) (xs : List Tm) : M Vo := do let y ← verWL s L ls (P xs) (stp (sgW s L ls)) ky xs; pure y.1
end RecursiveGate
