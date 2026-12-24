import CommitFirst.NodeStepRandomOracle

/-! The checker at the head of the tree, for the chain end. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier DerivationTables
/-- the node's record fits its top id; the image's dump proves the file that r names -/
def topF (g : Gt) (r : Rgy) (lane : ℕ) (m : Img) (ht : LayoutChecks.Hint) : Bool := g.top r r.top &&
  fitF (LayoutChecks.cnOf m.l) 4 m.b (g.R.C r.top) r.top (r.rk + 2) ht && decide (g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2 ∧ m.s.lane = lane)
section
variable (m : Img) (r : Rgy) (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (P : LedgerRules.ChainCircuits.Par) (p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4) (e : List UInt8)
/-- header and digest that the node computes -/
def hdOf : Nm := ⟨RootCheck.head e o r 0 0 true (anc o p) (opens o P p), RecursiveGate.cD (digest o r true (anc o p) (opens o P p) e), [], [], []⟩
/-- the cells v meet the protocol's rows on that digest -/
def RelAt (v : ℕ → K) : Prop := RelF m.b (parseF m.b) (LayoutChecks.cnOf m.l) v (pubs (digest o r true (anc o p) (opens o P p) e))
def tabI (ht : LayoutChecks.Hint) (v : ℕ → K) : Asg := tabOf m.b (LayoutChecks.cnOf m.l) ht v
/-- h holds the calls of the check -/
def Sees (O : ByteVerifier.In → ByteVerifier.Out) (h : Hs) (i : TerminalVerifier.D4) : Prop := ∀ z ∈ (chkW m.s i m.b (wireOf r o e P p)).trace O, z ∈ h
end
variable (g : Gt) (Ex : ℕ → Asg → Prop) (B : Log Wi ChildLayoutSteps.Cell)
/-- Gt.Loc below the cut: no collision, the header, good at v and at the nodes below, which end -/
def LocF (r : Rgy) (n : Nm) (v : Asg) : Prop := ¬ sig.Col B ∧ RootCheck.Has (xof realC) B (r.ka.l ++ n.m) ∧ ∃ X, g.R.Gd (g.rd Ex) B X r.top v
/-- Gt.Lists with the checker's table v at the head -/
def ListsL (n : Nm) (v : Asg) (l : List (ℕ × Asg)) : Prop := ∃ X L, l = (n.id, v) :: L ∧
  (Rg.Shows n v ∧ (g.rd Ex).hd n.id v = n.m ∧ L.Nodup) ∧ (g.rd Ex).Lk l ∧ ∀ y ∈ l, g.R.In (g.rd Ex) B X (n.id, v) y ∧ g.Frame y.1 y.2
variable {B g}
attribute [local irreducible] chkW parseF
theorem rel_of [Fact (cOk = true)] {r o P p e lane Adm} {img : TerminalVerifier.D4 → Img} {i ht O h} (t : g.ok = true) (f : topF g r lane (img i) ht = true)
    (v : ∀ y ∈ h, y.2 = O y.1) (gf : GoodF lane Adm img (WitF img) h) (ad : Adm i) (hs : Sees (img i) r o P p e O h i)
    (k : nodeR o P r true e (VfF g.R (chkG O (img i) i)) p = true) : RelAt (img i) r o P p e ((img i).cellsOf h i (wireOf r o e P p)) := by
  simp only [topF, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨⟨f, -⟩, -, rfl⟩ := f
  obtain ⟨a1, b⟩ := on_of v _ fun z m => List.mem_map_of_mem (hs z m)
  obtain ⟨x, w, R⟩ := gf.wire ad a1 (b.trans (of_decide_eq_true (node_pre t f k).1))
  refine R.stm fun j l => ?_
  rw [w j l, pubs, ← wire_x _ (e.drop (8 * (r.n - 10)))]; unfold wireOf; generalize wire _ _ = w
  interval_cases j <;> rfl
variable [S : DerivationTables.Shp] {c z ct a key}
theorem treeF {r o P p e Cs G lane m ht chk v} (u : fitB = true) (t : (gtH c z ct a key).ok = true) (s : Same Cs G) :
    let g := gtH c z ct a key; let n := hdOf r o P p e
    r.top = 65 → topF g r lane m ht = true → nodeR o P r true e (VfF g.R chk) p = true → RelAt m r o P p e v →
    LocF g (g.Blocks Cs) B r n (tabI m ht v) → ∃ l, (Tree c z l G (digest o r true (anc o p) (opens o P p) e) ∧ TrH c z G l) ∧
      ListsL g (g.Blocks Cs) B n (tabI m ht v) l := by
  intro g n q f k R ⟨cl, hb, X, y⟩
  simp only [topF, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨⟨f, a'⟩, cp, -⟩ := f
  obtain ⟨X, L, x, p1, p2⟩ := node_lists t f k a' cp R hb cl y
  have j := (node_pre t f k).2.2.2.2.2.1.trans q
  have w := endH u t (fun _ _ e b => s.logs (e ▸ b)) p1 fun _ u => (p2 _ u).1
  refine ⟨_, ⟨?_, w⟩, X, L, rfl, x, p1, p2⟩
  rw [j] at w ⊢
  rw [show digest o r true (anc o p) (opens o P p) e = _ from (congrArg uD x.1.d).symm]
  exact w.tree
end CommitFirst
#print axioms CommitFirst.treeF
#print axioms CommitFirst.rel_of
