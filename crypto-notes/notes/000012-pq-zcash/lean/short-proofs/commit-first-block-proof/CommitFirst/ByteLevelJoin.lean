import CommitFirst.NodeWireCheck
import CommitFirst.ExtractedCellsNaming
import CommitFirst.IdealCipherStep
/-! The node's ends with the checker's good event GoodF on the list h of asked pairs; the table is a function of h and the wire. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier
theorem on_of {α : Type} {h : Hs} {G} (c : ∀ e ∈ h, e.2 = G e.1) : ∀ p : ByteVerifier.OP α, (∀ z ∈ p.trace G, z.1 ∈ h.map (·.1)) → p.On h ∧ p.run (Gh h) = p.run G
  | .ret _, _ => ⟨trivial, rfl⟩
  | .ask z k, m => by
    have := on_of c _ fun y x => m y (.tail _ x)
    rw [ByteVerifier.OP.On, ByteVerifier.OP.run, ByteVerifier.OP.run, Gh_eq c (m _ (.head _))]; exact ⟨⟨m _ (.head _), this.1⟩, this.2⟩
variable [Fact (cOk = true)] {g : Gt} {r : Rgy} {o : LedgerRules.Ops LedgerRules.ChainCircuits.W4} {e : List UInt8} {P : LedgerRules.ChainCircuits.Par} {p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4} {r0 : ℕ} {ht : LayoutChecks.Hint}
  {Adm : TerminalVerifier.D4 → Prop} {img : TerminalVerifier.D4 → Img} {cid : TerminalVerifier.D4} {h : Hs}
variable (img) in
/-- GoodF's witness: the rows of the image's dump -/
def WitF (c : TerminalVerifier.D4) (x v : ℕ → K) : Prop := RelF (img c).b (parseF (img c).b) (LayoutChecks.cnOf (img c).l) v x
variable (r o e P p) in
def wireOf : ByteArray := wire (digest o r true (anc o p) (opens o P p) e) (e.drop (8 * (r.n - 10)))
variable (t : g.ok = true) (f : g.top r r.top = true) (ad : Adm cid) (k : nodeR o P r true e (VfF g.R (chkV (img cid).s cid (img cid).b)) p = true)
  (gf : GoodF (img cid).s.lane Adm img (WitF img) h) (re : ∀ y ∈ h, y.2 = oc realC y.1)
  (hs : ∀ z ∈ (chkW (img cid).s cid (img cid).b (wireOf r o e P p)).trace realB, z.1 ∈ h.map (·.1))
include t f ad k gf re hs
attribute [local irreducible] chkW parseF
theorem node_rel : WitF img cid (pubs (digest o r true (anc o p) (opens o P p) e)) ((img cid).cellsOf h cid (wireOf r o e P p)) := by
  obtain ⟨a, b⟩ := on_of (realB_eq ▸ re) _ hs
  obtain ⟨x, y, R⟩ := gf.wire ad a (b.trans (of_decide_eq_true (node_pre t f k).1))
  refine R.stm fun j l => ?_
  rw [y j l, pubs, ← wire_x _ (e.drop (8 * (r.n - 10)))]; unfold wireOf; generalize wire _ _ = w
  interval_cases j <;> rfl
variable (a : fitF (LayoutChecks.cnOf (img cid).l) r0 (img cid).b (g.R.C r.top) r.top (r.rk + 2) ht = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2)
include a c
local notation "m" => RootCheck.head e o r 0 0 true (anc o p) (opens o P p)
local notation "w" => tabOf (Img.b (img cid)) (LayoutChecks.cnOf (Img.l (img cid))) ht (Img.cellsOf (img cid) h cid (wireOf r o e P p))
/-- **The cut on bytes**: Gt.kid's end at the table that h names -/
theorem bytes_kid {B q} (hb : RootCheck.Has (xof realC) B (r.ka.l ++ m)) (hc : ∀ z, WB realC (g.Calls r.top w) z → B z) (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4) :
    g.Rows r.top w ∧ (g.R.Bad B r.top (g.kd r.top w) m ∨ ∃ y, g.kd r.top w = [y] ∧ (y.id ∈ q ∧ w4 y.1 6 = w4 m 6 ∧ (y.1.getD 1 0).toNat ≤ g.X.hi r.top) ∧
    (y.1.length = 10 + 3 * (g.R.np y.id + 1) ∧ RecursiveGate.cD (xof realC g.X.ka y.1 0).1 = y.2) ∧ g.R.Acc B y ∧ g.R.Tru y ∧ g.R.dec y.id y.1 = true) :=
  have R := node_rel t f ad k gf re hs; ⟨(node_rows t f k a c R).1, node_kid t f k a c R hb hc s⟩
local notation "n" => Nm.mk m (RecursiveGate.cD (digest o r true (anc o p) (opens o P p) e)) [] [] []
/-- **JOIN on bytes**, the top theorem's local premise on B beside GoodF on h -/
theorem bytes_lists {Ex B X} (hb : RootCheck.Has (xof realC) B (r.ka.l ++ m)) (cl : ¬ sig.Col B) (y : g.R.Gd (g.rd Ex) B X r.top w) : (n).id = r.top ∧ ListsF g Ex B n w :=
  ⟨(node_pre t f k).2.2.2.2.2.1, node_lists t f k a c (node_rel t f ad k gf re hs) hb cl y⟩
omit re hs in
/-- **One list C of cipher entries**: D = its set shows real BLAKE3 and is good for the recursive design, its tagged view h is good for the checker, it holds the check's calls, the header's and the tables' -/
theorem joint_end {Ex} {C : List (Rows.In × ChildLayoutSteps.Cell)} {D} (hD : ∀ y, y ∈ D ↔ y ∈ C) (hh : h = C.filterMap tv) (sh : CipherLift.Shows D realC) (gd : g.Good D)
    (hs : ∀ z ∈ (chkW (img cid).s cid (img cid).b (wireOf r o e P p)).trace realB, CipherLift.Has D (cu z.1))
    (hb : WB realC (CipherLift.Has D) (wi (r.ka.l ++ m), xo realC (wi (r.ka.l ++ m)))) (u : CipherLift.Unf g.R (g.rd Ex) g.Calls D r.top w) : (n).id = r.top ∧ ListsF g Ex (· ∈ CipherLift.W D) n w := by
  have ow : ∀ y, Tg y → CipherLift.own y = (y, 0) := fun y q => dif_neg fun z => by have := q.2.1; omega
  refine ⟨(node_pre t f k).2.2.2.2.2.1, node_log t f k a c (node_rel t f ad k gf (fun y j => ?_) fun z j => ?_) sh gd hb u⟩
  · obtain ⟨x, i, q⟩ := List.mem_filterMap.1 (hh ▸ j)
    unfold tv at q; split at q <;> cases q
    next q => exact view_val sh ⟨x.2, by rw [q.1, ow _ q]; exact (hD _).2 i, by rw [q.1, ow _ q]⟩
  · obtain ⟨s, x⟩ := hs z j
    have q : Tg (eIn z.1) := ⟨rfl, (chkW_sl ..).trace z j⟩
    rw [show CipherLift.zi (cu z.1) = eIn z.1 from rfl, ow _ q] at x
    have := (List.mem_filterMap (f := tv)).2 ⟨_, (hD _).1 x, if_pos q⟩
    exact hh ▸ List.mem_map_of_mem (f := (·.1)) this
end CommitFirst
#print axioms CommitFirst.bytes_kid
#print axioms CommitFirst.bytes_lists
#print axioms CommitFirst.joint_end
