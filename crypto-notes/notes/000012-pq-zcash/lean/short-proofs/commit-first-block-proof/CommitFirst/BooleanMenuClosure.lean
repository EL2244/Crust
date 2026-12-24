import CommitFirst.ClassJoinSteps
import CommitFirst.AdmittedRowImages

/-! The three listed rows: the menu is one Boolean test on (cid, shape, dump, file), with no Fact and no certificate. -/
set_option autoImplicit false
namespace CommitFirst
open TowerProofs LedgerRules.RecursiveRows CompiledCircuits RecursiveGate ByteVerifier
def rowsListed : List (List ℕ × ℕ) := [([14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4,1,1,0,0,3], 103),
  ([14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], 103),
  ([13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4,1,1,0,0,3], 110)]
/-- cid names (under real BLAKE3) a listed row and a dump that proves the file c -/
def admListed (c : ByteArray) (id rk : ℕ) (m : Img) (ht : LayoutChecks.Hint) (i : TerminalVerifier.D4) : Bool :=
  admitF realO (lD i) m.l m.b c id rk ht && decide ((parseF m.b).d.NI = 11 ∧ (m.l, (parseF m.b).d.RD) ∈ rowsListed)
attribute [local irreducible] parseF Img.Ok fitF admitF
theorem admListed_ok {c id rk m ht i} (a : admListed c id rk m ht i = true) : (m.Ok ∧ m.s.lane = 0 ∧ 132 ≤ m.s.lam ∧
    fitF (LayoutChecks.cnOf m.l) 4 m.b c id rk ht = true) ∧ 0 < m.s.d ∧ 0 < m.s.d2 := by
  obtain ⟨l, b⟩ := m
  simp only [admListed, rowsListed, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a
  obtain ⟨a, n, r⟩ := a
  have f := (admitF_ok a).2
  have k := (fitF_ok (v := 0) (x := 0) f).1.2
  rcases r with ⟨rfl, r⟩ | ⟨rfl, r⟩ | ⟨rfl, r⟩
  exacts [⟨⟨fMid_Ok b ⟨n, r⟩ k.2 k.1, rfl, le_rfl, f⟩, Nat.succ_pos _, Nat.succ_pos _⟩,
    ⟨⟨fFast_Ok b ⟨n, r⟩ k.2 k.1, rfl, le_rfl, f⟩, Nat.succ_pos _, Nat.succ_pos _⟩,
    ⟨⟨fShort_Ok b ⟨n, r⟩ k.2 k.1, rfl, le_rfl, f⟩, Nat.succ_pos _, Nat.succ_pos _⟩]
/-- **The listed rows at the node**: the slice an ideal cipher's, asked both ways; any images and hints -/
theorem fc_menu_node {g : Gt} {r : Rgy} {q} (t : g.ok = true) (f : g.top r r.top = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2)
    (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4) (img ht) {α : Type} {Q : ℕ}
    (A : TowerProofs.OP _ _ α) (a : ∀ ω, (A.calls (CipherLift.bun.ideal.ans ω)).length ≤ Q) :
    CipherLift.bun.ideal.Pr (fun ω => LostC g r (fun i => admListed (g.R.C r.top) r.top (r.rk + 2) (img i) (ht i) i) img ht q (oc (CipherLift.cf ω))
      (OracleSwitch.view CipherLift.bun.ideal tv ω A)) ≤ (1 + 1 / 2 ^ 235) * (bndC 132 Q + Q / 2 ^ 202) :=
  node_icC t f c s (fun _ a => (admListed_ok a).1) (fun _ a => (admListed_ok a).2) A a
end CommitFirst
#print axioms CommitFirst.fc_menu_node
