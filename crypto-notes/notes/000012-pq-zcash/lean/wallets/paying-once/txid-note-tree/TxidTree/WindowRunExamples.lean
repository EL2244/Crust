import TxidTree.RuleTraces
import TxidTree.WindowRecord
/-! The base window runs on the chain ds (lag 0, E = 2). -/
namespace LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
open Safe
def b1 := body 0 [(n 20, n 7), (n 21, n 3)] 3
def b2 := body 1 [(n 9, n 62), (n 1, n 63), (n 5, n 64), (n 8, n 65)] 4
def ds : List (List (Mem Term)) := [[.mints [[n 10]], .stamp [bA]], [], [.mints [], .stamp [b1]], [.mints [[n 11]], .stamp [b2], .stamp [bD]], [], [.mints [[n 14]]]]
def vs : List (View Term) := ds.map fun b => ⟨pairsOf b, n 0⟩
def go : List (View Term) → Option (Win Term)
  | [] => some (hGap P false 0).init
  | v :: r => (go r).bind fun s => if r.length + 1 < 2 ^ P.dH ∧ v.pairs.length < 2 ^ P.dI ∧ ∀ g ∈ v.pairs, g.1 ≤ P.x r.length ∧ r.length ≤ P.exp false g.1
      then (Win.step o P false s r.length v).toOption else none
theorem go_run : ∀ l s, go l = some s → Run o P (hGap P false 0) l.reverse s
  | [], _, h => by cases h; exact .nil
  | v :: r, s, h => by
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 h; split at b
    · next c =>
      rw [List.reverse_cons]; refine .snoc (go_run r u a) (by rw [List.length_reverse]; exact c) ?_
      rw [List.length_reverse]; show Win.step o P false u r.length v = .ok s
      cases e : Win.step o P false u r.length v <;> rw [e] at b <;> cases b; rfl
    · cases b
def e1 := (ds.drop 2).take 2
-- a repeat among the filed words (window tests off) lets one word be added at an equal count: the count relies on the window tests
example : let z := [lf 0 10 15 99, N, N, N]; pass no B 0 z [10, 10] ∧ !gap z 15 := by decide +kernel
end LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
