import CommitFirst.ByteLevelJoin
import CommitFirst.ShapeNamedFirst

/-! The checker's step and the cut in one world: the checker's oracle a random function G, all else real BLAKE3. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier
/-- the slot chk under G -/
def chkG (G : ByteVerifier.In → ByteVerifier.Out) (m : Img) (cid : TerminalVerifier.D4) (d : Leaf.Dg) (e : List UInt8) : Bool := (chkW m.s cid m.b (wire d e)).run G = 0
/-- w meets the top circuit and shows d; on the real messages of w and the header m alone: Bad, or an accepted child -/
def CutAt (g : Gt) (r : Rgy) (q : List ℕ) (m : List K) (d : Leaf.Dg) (w : Asg) : Prop :=
  let B := fun z => WB realC (g.Calls r.top w) z ∨ z = (wi (r.ka.l ++ m), xh (xof realC) (wi (r.ka.l ++ m)))
  (g.Rows r.top w ∧ Rg.Shows ⟨m, RecursiveGate.cD d, [], [], []⟩ w) ∧ (g.R.Bad B r.top (g.kd r.top w) m ∨ ∃ y, g.kd r.top w = [y] ∧
    (y.id ∈ q ∧ w4 y.1 6 = w4 m 6 ∧ (y.1.getD 1 0).toNat ≤ g.X.hi r.top) ∧
    (y.1.length = 10 + 3 * (g.R.np y.id + 1) ∧ RecursiveGate.cD (xof realC g.X.ka y.1 0).1 = y.2) ∧ g.R.Acc B y ∧ g.R.Tru y ∧
    g.R.dec y.id y.1 = true)
variable [Fact (cOk = true)] {g : Gt} {r : Rgy} {Adm : TerminalVerifier.D4 → Prop} {img : TerminalVerifier.D4 → Img} {ht : TerminalVerifier.D4 → LayoutChecks.Hint} {lane lam Q : ℕ} {q}
attribute [local irreducible] chkW parseF UniformProbability.Pr
/-- the checker's bound for a random function -/
def bnd (lam Q : ℕ) : ℚ := Q * (1 / 2 ^ lam + (2 * Q + 1) / 2 ^ 256)
theorem good_bnd (H : ∀ i, Adm i → (img i).Ok ∧ (img i).s.lane = lane ∧ lam ≤ (img i).s.lam) {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => ¬ GoodF lane Adm img (WitF img) (W.trace G)) ≤ bnd lam Q :=
  have ⟨_, h⟩ := goodA_rom; (UniformProbability.Pr_mono fun _ n k => n k.1.F).trans
    (h lane lam Adm img _ (fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2, fun _ _ => id⟩) _ _ W d)
variable (t : g.ok = true) (f : g.top r r.top = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2)
  (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4)
  (H : ∀ i, Adm i → (img i).Ok ∧ (img i).s.lane = lane ∧ lam ≤ (img i).s.lam ∧
    fitF (LayoutChecks.cnOf (img i).l) 4 (img i).b (g.R.C r.top) r.top (r.rk + 2) (ht i) = true)
variable (g r Adm img ht q) in
/-- the node accepts a block under G, h holds its check's calls, and the table that h names fails the cut -/
def Lost (G : ByteVerifier.In → ByteVerifier.Out) (h : Hs) : Prop := ∃ i o e P p, Adm i ∧ nodeR o P r true e (VfF g.R (chkG G (img i) i)) p = true ∧
  (∀ z ∈ (chkW (img i).s i (img i).b (wireOf r o e P p)).trace G, z ∈ h) ∧
  ¬ CutAt g r q (RootCheck.head e o r 0 0 true (anc o p) (opens o P p)) (digest o r true (anc o p) (opens o P p) e)
    (tabOf (img i).b (LayoutChecks.cnOf (img i).l) (ht i) ((img i).cellsOf h i (wireOf r o e P p)))
include t f c s H
theorem cut_of {G h} (v : ∀ e ∈ h, e.2 = G e.1) (gf : GoodF lane Adm img (WitF img) h) : ¬ Lost g r Adm img ht q G h := by
  rintro ⟨i, o, e, P, p, ad, k, hs, n⟩
  obtain ⟨a, b⟩ := on_of v _ fun z m => List.mem_map_of_mem (hs z m)
  rw [← (H i ad).2.1] at gf
  obtain ⟨x, y, R⟩ := gf.wire ad a (b.trans (of_decide_eq_true (node_pre t f k).1))
  have R : WitF img i (pubs (digest o r true (anc o p) (opens o P p) e)) _ := R.stm fun j l => by
    rw [y j l, pubs, ← wire_x _ (e.drop (8 * (r.n - 10)))]; unfold wireOf; generalize wire _ _ = w
    interval_cases j <;> rfl
  exact n ⟨node_rows t f k (H i ad).2.2.2 c R, node_kid t f k (H i ad).2.2.2 c R (.inr rfl) (fun _ => .inl) s⟩
theorem node_step {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => Lost g r Adm img ht q G (W.trace G)) ≤ bnd lam Q :=
  (UniformProbability.Pr_mono fun _ l gf => cut_of t f c s H (trace_ok W) gf l).trans (good_bnd (fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2.1⟩) W d)
/-- the same, G the slice of an ideal cipher that A asks both ways -/
theorem node_ic {α : Type} (A : TowerProofs.OP _ _ α) (a : ∀ ω, (A.calls (CipherLift.bun.ideal.ans ω)).length ≤ Q) :
    CipherLift.bun.ideal.Pr (fun ω => Lost g r Adm img ht q (oc (CipherLift.cf ω)) (OracleSwitch.view CipherLift.bun.ideal tv ω A)) ≤
      (1 + 1 / 2 ^ 235) * (bnd lam Q + Q / 2 ^ 202) := by
  rw [← Ideal.PrC_empty]
  refine (CipherLift.bun.ideal.PrC_mono fun ω _ l gf => cut_of t f c s H (fun y j => ?_) gf l).trans (to_ic (β := bnd lam Q) (sq_le lam Q (c := 2 * Q + 1) (by linarith [Nat.cast_nonneg (α := ℚ) Q]))
    (¬ GoodF lane Adm img (WitF img) ·)
    (good_bnd fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2.1⟩) A a)
  obtain ⟨x, j', u⟩ := List.mem_filterMap.1 j
  unfold tv at u; split at u <;> cases u
  next u =>
  have ow : CipherLift.own x.2.1 = (x.2.1, 0) := dif_neg fun z => by have := u.2.1; omega
  exact view_val (CipherLift.shows (CipherLift.bun.ideal.log_gr ω A ∅ nofun)) ⟨x.2.2, by
    rw [u.1, ow]; exact CipherLift.bun.ideal.calls_log ω A ∅ x j', by rw [u.1, ow]⟩
end CommitFirst
#print axioms CommitFirst.node_step
#print axioms CommitFirst.node_ic
