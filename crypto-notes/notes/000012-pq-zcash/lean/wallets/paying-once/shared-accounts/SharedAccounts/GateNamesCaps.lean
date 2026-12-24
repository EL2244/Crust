import SharedAccounts.GateOutputs
/-! Names and rows at the gate. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {KL : W → W × W} {E : Firm W} {sd : W}
  {tm : Branch W → Nat} {act : GateAct E} {br : U} {a : GateAsk E} {y : Rep E}
theorem who_inv (on : E.off 135 = false) {k tx w} (s : k.single = false) (h : whoOf o E k tx = w) (n : w ≠ none) : E.X.names o k.label tx = true ∧ w = tx.head?.map (false, ·) := by
  simp only [whoOf, s, on, Bool.false_or, Bool.false_eq_true, ite_false] at h
  split at h; exact ⟨‹_›, h.symm⟩; exact (n h.symm).elim
/-- on a group's card the act's name is opened from the label -/
theorem gate_named (on : E.off 135 = false) (rw' : Rows F r d KL E tm) (h : gateRelease o E sd act br a = some y) {k tx} (e : gate_reads o d KL sd a = some (k, tx)) (s : k.single = false) :
    E.X.names o k.label tx = true ∧ act.who = tx.head?.map (false, ·) := by
  obtain ⟨a', _, _, _, _, _, _, rfl, _, _, _, _, g⟩ | ⟨t, h', u⟩ := rel_inv h
  · obtain ⟨x, q, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    exact who_inv on s (g x q s).2.1 (g x q s).1
  simp only [gateYes, Bool.and_eq_true, beq_iff_eq] at u
  rw [← u.1.1.1.2]; clear u h
  cases a <;> gate_simp h' <;> try cases e
  · obtain ⟨b, hb, u, ou, _, ⟨p, _⟩, rfl, _⟩ := h'
    obtain ⟨_, e2, _⟩ := rw' b (at_mem hb)
    have p := (Option.filter_eq_some_iff.1 p).2
    simp only [b.on, ou, Bool.false_or, Option.all_some, txOk, Bool.and_eq_true] at p
    rw [gate_reads, ← e2, ou] at e; cases e; exact ⟨p.1, rfl⟩
  · obtain ⟨_, _, _, w, _, _, rfl, _⟩ := h'; exact who_inv on s w nofun
  · obtain ⟨b, hb, u, ⟨ou, _, p⟩, rfl, _⟩ := h'
    obtain ⟨_, e2, _⟩ := rw' b (at_mem hb)
    simp only [txOk, Bool.and_eq_true] at p
    rw [gate_reads, ← e2, ou] at e; cases e; exact ⟨p.1, rfl⟩
/-- NAME. A reply on a group's card whose tag left at a Join was given under the name of that Join, on its lz and avk. -/
theorem name_same (c : Cx o P D) (on : E.off 135 = false) (rw' : Rows F r d KL E tm) {act0 br0 J tx0 x} (j : gateRelease o E sd act0 br0 (.join J tx0) = some (.card x))
    (h : gateRelease o E sd act br a = some y) {k tx} (e : gate_reads o d KL sd a = some (k, tx)) (t : k.tag o d sd = x.2) (c1 : cardC o d sd k ⊆ D ∧ Small k)
    (c2 : cardC o d sd x.1 ⊆ D ∧ Small x.1) (i : NmInj o E.X tx tx0) : act.who = act0.who ∧ k.lz = E.X.dig o (J.text sd E.X tx0) ∧ k.avk o d sd = x.1.avk o d sd := by
  obtain ⟨_, ⟨⟩, jj, ⟨lz, lb, _, sg⟩, ⟨nm, _⟩, w, _⟩ := gate_join rw' c.ok j
  obtain ⟨_, tg, _⟩ := join_ok (en := x.2) c.ok jj
  have q := c.card c1.1 c2.1 c1.2 c2.2 (t.trans tg)
  obtain ⟨l, n⟩ := gate_named on rw' h e ((congrArg Card.single q).trans sg)
  exact ⟨by rw [n, w, i.head l (((congrArg Card.label q).trans lb).symm ▸ nm on)], (congrArg Card.lz q).trans lz, asRead_avk q⟩
/-- SEE. Whoever Finds a roster in a body whose text opens gets card, tag and vf under the name read -/
theorem see_live (ok : P.Ok) (rw' : Rows F r d KL E tm) {b} (hb : E.T.at? br = some b) {iss hd i} {R : Jn W} (f : Finds o P d E.m KL iss sd hd R i)
    (t : ∀ u, opn o d E.m (findKey o sd) hd = some u → txOk o E.m E.X hd u = true) : ∃ u, opn o d E.m (findKey o sd) hd = some u ∧ (u.card o KL d sd).avk o d sd = (R.op o P d []).avk o d ∧
      gateRelease o E sd { kind := 12, who := (readTx o E.m E.X hd u).head?.map (false, ·) } br (.see hd) = some (.seen (u.card o KL d sd, u.tag o) (R.vf o P)) := by
  obtain ⟨u, ou, eu, g, _⟩ := f
  obtain ⟨_, e2, e3, _⟩ := rw' b (at_mem hb)
  have g : u.tag o = (u.card o KL d sd).tag o d sd := by simpa [Card.ok, ok.on] using g
  refine ⟨u, ou, by rw [card_avk, eu]; rfl, ?_⟩
  have v : u.vf = R.vf o P := congrArg Op.vf eu
  simp [gateRelease, gateDevice, hb, e2, e3, ou, ← g, t u ou, Option.filter, gateYes, v]
/-- a found press at the gate tested the text -/
theorem found_tx (rw' : Rows F r d KL E tm) {q bl nk ys} (h : gateRelease o E sd act br (.found q bl nk ys) = some y) : ∀ u, opn o d E.m (findKey o sd) q.hd = some u → txOk o E.m E.X q.hd u = true := fun u e => by
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩, _⟩ | ⟨s, h', -⟩ := rel_inv h
  gate_simp h'
  obtain ⟨b, hb, _, _, _, ⟨p, _⟩, _⟩ := h'
  have p := (Option.filter_eq_some_iff.1 p).2
  simpa only [b.on, (rw' b (at_mem hb)).2.1, e, Bool.false_or, Option.all_some] using p
/-- SHOW. An address that leaves is a single's, or passed shwDevice, so slots applies. -/
theorem gate_show (rw' : Rows F r d KL E tm) {pk fp} (h : gateRelease o E sd act br a = some (.adr pk fp)) : (∃ k en j n X, a = .shwCard k en j n X ∧ k.single = true ∧ en = k.tag o d sd) ∨
    ∃ k en tx n p ct vf mk0 e pt, a = .shw k en tx n p ct vf mk0 e pt ∧ shwDevice o P E.Hs d E.tf sd k en n p ct vf mk0 e pt = some (pk, fp) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟩, _⟩ | ⟨s, h', -⟩ := rel_inv h
  cases a <;> gate_simp h'
  · obtain ⟨b, hb, _, _, _, ⟨p, _⟩, _, ⟨⟩⟩ := h'
    obtain ⟨e1, e2, _⟩ := rw' b (at_mem hb)
    rw [e1, e2] at p; exact .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, p⟩
  · obtain ⟨b, hb, ⟨⟨s, t⟩, _⟩, _⟩ := h'
    exact .inl ⟨_, _, _, _, _, rfl, s, (rw' b (at_mem hb)).2.1 ▸ by simpa [Card.ok, b.on] using t⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.gate_named
#print axioms LedgerRules.Safe.name_same
#print axioms LedgerRules.Safe.see_live
#print axioms LedgerRules.Safe.gate_show
