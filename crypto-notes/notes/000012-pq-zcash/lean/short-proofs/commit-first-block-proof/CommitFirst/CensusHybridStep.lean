import CommitFirst.NodeStepRandomOracle
import CommitFirst.TableCensus

/-! Extraction with a single compression function c, which is the random function G on the verifier's slice and BLAKE3 elsewhere. The check, the circuit's calls, the header and the messages all use c; the census keeps the circuit's calls off the slice. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier LedgerRules.ChainCircuits Classical
noncomputable def hyb (G : ByteVerifier.In → ByteVerifier.Out) : Cf := fun t f a p q =>
  if Tg (CipherLift.zi (t, f, a, p, q)) then let y := G (vIn (CipherLift.zi (t, f, a, p, q))); (encW (gW y.d), encW (gW y.e)) else realC t f a p q
theorem hyb_off (G) (t : K) (h : t.toNat / 2 ^ 54 ≠ 4) : hyb G t = realC t := by
  funext f a p q; exact if_neg fun z => h z.2.1
theorem hyb_on (G) {z : ByteVerifier.In} (h : slT z.t) : oc (hyb G) z = G z :=
  congrArg (fun y : Leaf.Dg × Leaf.Dg => (⟨wG (decW y.1), wG (decW y.2)⟩ : ByteVerifier.Out)) (if_pos (show Tg (eIn z) from ⟨rfl, h⟩))
theorem sl_run {β G} : ∀ {p : ByteVerifier.OP β} {n}, p.Sl n → p.run (oc (hyb G)) = p.run G ∧ p.trace (oc (hyb G)) = p.trace G
  | .ret _, _, _ => ⟨rfl, rfl⟩
  | .ask z k, _, h => by
    rw [ByteVerifier.OP.run, ByteVerifier.OP.trace, hyb_on G h.1.2, (sl_run (h.2 _)).1, (sl_run (h.2 _)).2]; exact ⟨rfl, rfl⟩
/-- CutAt under c: every block of w is a true call of c outside the slice; d, messages and the child's header are c's -/
def CutC (c : Cf) (g : Gt) (r : Rgy) (q : List ℕ) (m : List K) (d : Leaf.Dg) (w : Asg) : Prop :=
  let B := fun z => WB c (g.Calls r.top w) z ∨ z = (wi (r.ka.l ++ m), xh (xof c) (wi (r.ka.l ++ m)))
  ((∀ j < g.cap r.top, Leaf.BK (fun t f a p q x y => c t f a p q = (x, y)) (RowChecker.blk w j)) ∧ ∀ u, g.Calls r.top w u → ¬ Tg (CipherLift.zi u)) ∧
  (g.Rows r.top w ∧ Rg.Shows ⟨m, RecursiveGate.cD d, [], [], []⟩ w ∧ (xof c r.ka m 0).1 = d) ∧ (g.R.Bad B r.top (g.kd r.top w) m ∨ ∃ y, g.kd r.top w = [y] ∧
    (y.id ∈ q ∧ w4 y.1 6 = w4 m 6 ∧ (y.1.getD 1 0).toNat ≤ g.X.hi r.top) ∧
    (y.1.length = 10 + 3 * (g.R.np y.id + 1) ∧ RecursiveGate.cD (xof c g.X.ka y.1 0).1 = y.2) ∧ g.R.Acc B y ∧ g.R.Tru y ∧
    g.R.dec y.id y.1 = true)
variable [Fact (cOk = true)] {g : Gt} {r : Rgy} {Adm : TerminalVerifier.D4 → Prop} {img : TerminalVerifier.D4 → Img} {ht : TerminalVerifier.D4 → LayoutChecks.Hint} {lane lam Q : ℕ} {q l ix idle}
attribute [local irreducible] chkW parseF UniformProbability.Pr in
theorem node_hyb (t : g.ok = true) (f : g.top r r.top = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2)
    (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4)
    (H : ∀ i, Adm i → (img i).Ok ∧ (img i).s.lane = lane ∧ lam ≤ (img i).s.lam ∧
      fitF (LayoutChecks.cnOf (img i).l) 4 (img i).b (g.R.C r.top) r.top (r.rk + 2) (ht i) = true)
    (k : CounterCensusModel.cenOk (g.R.C r.top) (if g.wd r.top then 0 else g.cap r.top) (g.cap r.top) l ix idle = true)
    (z : ∀ i j, idle j = true → (ht i).D (256 * j + 167) = []) {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => let O := oc (hyb G); ∃ i o e P p, Adm i ∧ nodeR o P r true e (VfF g.R (chkG O (img i) i)) p = true ∧
      (∀ y ∈ (chkW (img i).s i (img i).b (wireOf r o e P p)).trace O, y ∈ W.trace G) ∧
      ¬ CutC (hyb G) g r q (RootCheck.head e o r 0 0 true (anc o p) (opens o P p)) (digest o r true (anc o p) (opens o P p) e)
        (tabOf (img i).b (LayoutChecks.cnOf (img i).l) (ht i) ((img i).cellsOf (W.trace G) i (wireOf r o e P p)))) ≤
      bnd lam Q := by
  refine (UniformProbability.Pr_mono fun G ⟨i, o, e, P, p, ad, a, hs, n⟩ => ⟨i, o, e, P, p, ad, ?_, (sl_run (chkW_sl ..)).2 ▸ hs,
    fun ⟨u, v⟩ => n ?_⟩).trans (node_step t f c s H W d)
  · rwa [show chkG G (img i) i = chkG (oc (hyb G)) (img i) i from funext₂ fun _ _ => by
      rw [chkG, chkG, (sl_run (chkW_sl ..)).1]]
  have x := fun a m j => CounterCensusModel.xof_any (j := j) (hyb_off G) a m
  have b := CounterCensusModel.census_any k u.1 (hyb_off G)
  rw [CounterCensusModel.sw_tab (z i)] at b
  rw [CutC, CounterCensusModel.WB_any (hyb_off G), show xh (xof (hyb G)) _ = xh (xof realC) _ from funext fun j => by rw [xh, x _ _ _ j.2, xh]]
  simp only [x _ _ 0 (by omega)]
  exact ⟨⟨b, CounterCensusModel.tab_off k (z i) u.1⟩, ⟨u.1, u.2, (node_pre t f a).2.2.1⟩, v⟩
end CommitFirst
#print axioms CommitFirst.node_hyb
