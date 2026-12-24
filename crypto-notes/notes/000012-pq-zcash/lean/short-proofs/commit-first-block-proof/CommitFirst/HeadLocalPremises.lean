import CommitFirst.ChainHeadTree
import CommitFirst.NamedFirstBytes

/-! The top theorem's premise and ends with the checker at the head: NamedF for Rg.Named, LocN for Gt.Loc. No chance is stated here. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier DerivationTables
variable [Fact (cOk = true)] (g : Gt) (Ex : ℕ → Asg → Prop) (B : Log Wi ChildLayoutSteps.Cell) (m : Img) (i : TerminalVerifier.D4) (ht : LayoutChecks.Hint) (h : Hs)
/-- the run of the wire w on the pairs h names the cells v, and they meet the rows: the two-stage extractor returns v from every passing set -/
def NamedF (w : ByteArray) (v : ℕ → K) : Prop := ∃ R ∈ (decW m.s i m.b w).run (Gh h), d4 (pad R.M[0]! 4) 0 = .rd w 0 ∧
  ∃ a ∈ chP (Gh h) m.s.lane (msgs m.s R) 0 i, m.Got (fun x u => u = v ∧ RelF m.b (parseF m.b) (LayoutChecks.cnOf m.l) u x) (trOf m.s (lgOf h []) R a)
variable (r : Rgy) (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (P : LedgerRules.ChainCircuits.Par) (p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4) (e : List UInt8)
/-- The hypothesis: the log B has no collision and holds the header; the log h is of real BLAKE3 and holds the check's calls; and an accepted run names cells whose tree of proofs below is finite and has no bad event -/
def LocN : Prop := ¬ sig.Col B ∧ (RootCheck.Has (xof realC) B (r.ka.l ++ (hdOf r o P p e).m) ∧ (∀ y ∈ h, y.2 = realB y.1) ∧ Sees m r o P p e realB h i) ∧
  ((chkW m.s i m.b (wireOf r o e P p)).run (Gh h) = 0 → ∃ v X, NamedF m i h (wireOf r o e P p) v ∧ g.R.Gd (g.rd Ex) B X r.top (tabI m ht v))
/-- The conclusion: Gt.Lists holds, headed by the table of the unique cells that the run names -/
def ListsN (l : List (ℕ × Asg)) : Prop := ∃ v, (∀ u, NamedF m i h (wireOf r o e P p) u ↔ u = v) ∧ ListsL g Ex B (hdOf r o P p e) (tabI m ht v) l
variable {g Ex B m i ht h r o P p e}
attribute [local irreducible] decW ByteVerifier.check chP parseF
theorem NamedF.eq {w v} (n : NamedF m i h w v) : v = m.cellsOf h i w := by
  obtain ⟨R, a, -, b, x, y⟩ := n
  rw [Img.cellsOf, a, Option.bind_some, x]; exact y.ext.1.symm
theorem NamedF.rel {v} (n : NamedF m i h (wireOf r o e P p) v) : RelAt m r o P p e v := by
  obtain ⟨R, -, q, b, -, y⟩ := n
  refine (y.ext.1 ▸ y.ext.2).stm fun j l => ?_
  rw [Img.stm, show (trOf _ _ R b).1.M[0]! = pad R.M[0]! (4 + 4 * m.s.mt) by simp [trOf, msgs, Sh.rounds],
    show (pad R.M[0]! _)[j]! = (pad R.M[0]! 4)[j]! by simp (disch := omega) [ByteVerifier.pad], pubs,
    ← wire_x _ (e.drop (8 * (r.n - 10))), ← show _ = TerminalVerifier.D4.rd (wire _ _) 0 from q]
  interval_cases j <;> rfl
theorem named_of {Adm img Nm w} (g : GoodN (img i).s.lane Adm img (WitF img) Nm h) (a : Adm i) (o : (chkW (img i).s i (img i).b w).On h)
    (r : (chkW (img i).s i (img i).b w).run (Gh h) = 0) : ∃ v, NamedF (img i) i h w v := by
  replace o := on_bind2 _ o
  rw [chkW, run_bind] at r
  rcases e : Option.filter _ _ with _ | R <;> rw [e] at o r; · cases r
  obtain ⟨p, q⟩ := Option.mem_filter_iff.1 e
  obtain ⟨b, x, y⟩ := g i R a o r
  exact ⟨_, R, p, of_decide_eq_true q, b, x, y⟩
attribute [local irreducible] chkW
theorem LocN.f {lane} (t : g.ok = true) (f : topF g r lane m ht = true) (k : nodeR o P r true e (VfF g.R (chkG realB m i)) p = true)
    (u : LocN g Ex B m i ht h r o P p e) : ∃ v, (∀ u, NamedF m i h (wireOf r o e P p) u ↔ u = v) ∧ RelAt m r o P p e v ∧
      LocF g Ex B r (hdOf r o P p e) (tabI m ht v) := by
  obtain ⟨cl, ⟨hb, re, se⟩, u⟩ := u
  obtain ⟨v, X, n, y⟩ := u ((on_of re _ fun z m => List.mem_map_of_mem (se z m)).2.trans (of_decide_eq_true
    (node_pre t (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 f).1).1 k).1))
  exact ⟨v, fun _ => ⟨fun x => x.eq.trans n.eq.symm, (· ▸ n)⟩, n.rel, cl, hb, X, y⟩
theorem nodeN {lane} (t : g.ok = true) (f : topF g r lane m ht = true) (k : nodeR o P r true e (VfF g.R (chkG realB m i)) p = true)
    (u : LocN g Ex B m i ht h r o P p e) : (hdOf r o P p e).id = r.top ∧ ∃ l, ListsN g Ex B m i ht h r o P p e l := by
  obtain ⟨v, n, R, cl, hb, X, y⟩ := u.f t f k
  simp only [topF, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨X, L, x⟩ := node_lists t f.1.1 k f.1.2 f.2.1 R hb cl y
  exact ⟨(node_pre t f.1.1 k).2.2.2.2.2.1, _, v, n, X, L, rfl, x⟩
theorem treeN [S : DerivationTables.Shp] {c z ct a key Cs G lane} (u : fitB = true) (t : (gtH c z ct a key).ok = true) (s : Same Cs G) :
    let g := gtH c z ct a key; r.top = 65 → topF g r lane m ht = true → nodeR o P r true e (VfF g.R (chkG realB m i)) p = true →
    LocN g (g.Blocks Cs) B m i ht h r o P p e → ∃ l, (Tree c z l G (digest o r true (anc o p) (opens o P p) e) ∧ TrH c z G l) ∧
      ListsN g (g.Blocks Cs) B m i ht h r o P p e l := fun q f k y =>
  have ⟨v, n, R, l⟩ := y.f t f k; (treeF u t s q f k R l).imp fun _ => .imp_right fun x => ⟨v, n, x⟩
end CommitFirst
#print axioms CommitFirst.nodeN
#print axioms CommitFirst.treeN
