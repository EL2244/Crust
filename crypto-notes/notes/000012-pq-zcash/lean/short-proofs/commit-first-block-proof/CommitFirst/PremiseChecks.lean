import CommitFirst.HeadLocalPremises
/-! How much the hypotheses of the theorems on chains carry. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier DerivationTables
/-- topF is blind to every field of the shape but J, m, lane -/
theorem top_blind (g r lane b ht) (l l' : List ℕ) (a : l[0]! = l'[0]!) (c : l[8]! = l'[8]!) (d : l[29]! = l'[29]!) : topF g r lane ⟨l, b⟩ ht = topF g r lane ⟨l', b⟩ ht := by
  show (_ && fitF (2 * 2 ^ l[8]! * l[0]!) _ _ _ _ _ _ && decide (_ ∧ l[29]! = lane)) = (_ && fitF (2 * 2 ^ l'[8]! * l'[0]!) _ _ _ _ _ _ && decide (_ ∧ l'[29]! = lane))
  rw [a, c]; exact congrArg _ (decide_eq_decide.2 (by rw [d]))
/-- the shape with no query at either level, no ground bit -/
theorem top_q0 (g r lane b ht) : topF g r lane ⟨[14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], b⟩ ht =
    topF g r lane ⟨[14,0,7495,19,1145,14116,0,1,7,3,1,0,0,0,4,4,3,0,4357,18,31,32,175,0,1,4,1,1,0,0,9], b⟩ ht := top_blind _ _ _ _ _ _ _ rfl rfl rfl
variable [Fact (cOk = true)] {g : Gt} {Ex : ℕ → Asg → Prop} {B : Log Wi ChildLayoutSteps.Cell} {m : Img} {i : TerminalVerifier.D4} {ht : LayoutChecks.Hint} {h : Hs} {r : Rgy} {o : LedgerRules.Ops LedgerRules.ChainCircuits.W4} {P : LedgerRules.ChainCircuits.Par} {p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4} {e : List UInt8}
/-- Given its side conditions, the hypothesis LocN follows from the conclusion ListsN -/
theorem lists_locN {l} (c : ¬ sig.Col B) (b : RootCheck.Has (xof realC) B (r.ka.l ++ (hdOf r o P p e).m) ∧ (∀ y ∈ h, y.2 = realB y.1) ∧ Sees m r o P p e realB h i)
    (t : (hdOf r o P p e).id = r.top) (x : ListsN g Ex B m i ht h r o P p e l) : LocN g Ex B m i ht h r o P p e :=
  have ⟨v, n, X, _, q, _, _, y⟩ := x; ⟨c, b, fun _ => ⟨v, X, (n v).2 rfl, t ▸ (y (_, _) (by rw [q]; exact .head _)).1.2.2.2.2⟩⟩
/-- no empty message log meets LocN -/
theorem no_empty : ¬ LocN g Ex (fun _ => False) m i ht h r o P p e := fun x => x.2.1.1
/-- the end fails on a head table without rows -/
theorem needs_rows {n v l} (x : ListsL g Ex B n v l) : g.Rows n.id v := have ⟨_, _, q, _, _, y⟩ := x; (y (_, _) (by rw [q]; exact .head _)).1.2.2.1
end CommitFirst
#print axioms CommitFirst.top_q0
#print axioms CommitFirst.lists_locN
#print axioms CommitFirst.needs_rows
