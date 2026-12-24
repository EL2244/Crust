import SharedAccounts.DeviceGate
import SharedAccounts.FoundOnceRestore
import SharedAccounts.AddressPolicy
/-! What leaves the gate. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {KL : W → W × W} {E : Firm W} {sd : W}
  {tm : Branch W → Nat} {act : GateAct E} {br : U} {a : GateAsk E} {y : Rep E}
variable (o) in
/-- of the base part: pool signatures are presses under a row, tags are singles' -/
def Law (O : BaseDev W) (T' : Table W) (sd : W) : Prop := ∀ w g br a y, O.give w g br a = some y → O.ceded a = false →
  (O.pool y = [] ∨ ∃ k en q, O.card a = some (k, en) ∧ O.req a = some q ∧ ∃ b ∈ T'.rows, ∃ B ∈ T'.rows, ∃ chk ln dp kp, press o B.par b.d sd chk k en ln q = some (dp, kp, O.pool y)) ∧
  ∀ x ∈ O.tags y, x.1.single = true ∧ ∃ b ∈ T'.rows, x.2 = x.1.tag o b.d sd
theorem at_mem {T' : Table W} {br b} (h : T'.at? br = some b) : b ∈ T'.rows := mem_of_find?_eq_some (Option.filter_eq_some_iff.1 h).1
open LedgerRules.ChainCircuits.SingleDevice TransparentLane in
theorem one_card {net c occ seed} {o : Ops W4} {T' : Table W4} {KL act br x} {a : SingleDevice.Ask} (h : SingleDevice.release net o T' KL c occ seed act br a = some (.card x)) :
    (∃ R z, a = .join R z) ∨ x.1.single = true ∧ ∃ b ∈ T'.rows, x.2 = x.1.tag o b.d (acctSeed net seed) := by
  simp only [SingleDevice.release, SingleDevice.device, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, _⟩, ⟨⟨b, -, h⟩, -⟩, ⟨⟩⟩ := h
  cases a <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, DevicePress.gd, Ans.card.injEq] at h
  · obtain ⟨_, h, _, rfl⟩ := h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
    exact .inr ⟨rfl, b', at_mem hb, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
open LedgerRules.ChainCircuits.SingleDevice TransparentLane in
/-- the recursive design's device obeys it -/
theorem one_law {dt net c occ seed} {o : Ops W4} {T' : Table W4} {KL} : Law o (oneBase dt net o T' KL c occ seed) T' (acctSeed net seed) := fun w g br a y h n => by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨act, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases y with
  | sigs ps ls =>
    refine ⟨(one_press h).imp_right fun ⟨k, en, _, q, _, e, b, mb, B, mB, _, w⟩ => ?_, nofun⟩
    obtain ⟨B', m, rfl⟩ := mem_map.1 mB
    exact ⟨k, en, q, e ▸ rfl, e ▸ rfl, b, mb, B', m, w⟩
  | adr => exact ⟨.inl rfl, nofun⟩
  | words => exact ⟨.inl rfl, nofun⟩
  | card x => exact ⟨.inl rfl, fun _ m => mem_singleton.1 m ▸ (one_card h).resolve_left fun ⟨_, _, e⟩ => by subst e; cases n⟩
theorem rel_inv (h : gateRelease o E sd act br a = some y) : (∃ a' tx t g w y' v, a = .base a' tx t ∧ y = .base y' v ∧ act.kind = 0 ∧ E.O.ceded a' = false ∧ E.O.give w g br a' = some y' ∧
      ∀ k, E.O.card a' = some k → k.1.single = false → act.who ≠ none ∧ whoOf o E k.1 tx = act.who ∧ ∃ b ∈ E.T.rows, w = some (k.1.avk o b.d sd) ∧
        (E.O.dated a' = true → E.off 152 = false → ∃ u, t = some u ∧ u.ok o b k.1 = true ∧ v = some (fpS o b.par E.tf (E.O.word y') u.k (u.X o E))) ∧ (E.off 151 = false → k.2 = k.1.tag o b.d sd)) ∨
    ∃ s, gateDevice o E sd br a = some (s, y) ∧ gateYes E s act = true := by
  cases a
  case base a' tx t =>
    obtain ⟨g, u, h0⟩ := Option.bind_eq_some_iff.1 h; clear h
    have u := (Option.filter_eq_some_iff.1 u).2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at u
    split at h0
    · next e =>
      obtain ⟨y', h1, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h0).2
      exact .inl ⟨a', tx, t, g, _, y', _, rfl, rfl, u.1, u.2, h1, fun k q s => by simp [q, s] at e⟩
    · next k e =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h0; obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨y', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_ne_none] at c
      refine .inl ⟨a', tx, t, g, _, y', _, rfl, rfl, u.1, u.2, h1, fun k' q _ => ?_⟩
      cases q.symm.trans (Option.filter_eq_some_iff.1 e).1
      refine ⟨c.1.1.1, c.1.1.2, b, at_mem hb, rfl, fun x z => ?_, fun z => by simpa [z] using c.2⟩
      obtain ⟨w, rfl, v⟩ := (Option.any_eq_true _ _).mp (by simpa only [x, z, Bool.not_true, Bool.false_or] using c.1.2)
      exact ⟨w, rfl, v, by rw [x]; rfl⟩
  all_goals obtain ⟨⟨s, _⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inr ⟨s, Option.filter_eq_some_iff.1 h1⟩
macro "gate_simp" h:ident : tactic => `(tactic| simp only [gateDevice, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
  Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at $h:ident)
variable (F E r d KL tm) in
def Rows : Prop := ∀ b ∈ E.T.rows, b.par = F.at' (tm b) ∧ b.d = d ∧ E.KL b.alg = KL ∧ b.r ≤ r
variable (F D d KL sd tm) in
/-- the hash calls of an ask are listed -/
def Listed (a : GateAsk E) : Prop := ∀ b ∈ E.T.rows, match a with
  | .base a .. => ∀ k en q, E.O.card a = some (k, en) → E.O.req a = some q → devC (F.N (tm b)).sc (k.avk o d sd) q ⊆ D ∧ cardC o d sd k ⊆ D ∧ Small k
  | .found q bl nk _ => ∀ u, opn o d E.m (findKey o sd) q.hd = some u → Fp.calls F d KL ⟨tm b, sd, q, bl, nk⟩ u ⊆ D ∧ Small (u.card o KL d sd)
  | .join J tx => let J := J.withText o sd E.X tx; cardC o d sd (J.card o P KL d sd) ⊆ D ∧ Small (J.card o P KL d sd) ∧ jnC o P d (J.fill o P KL sd) ⊆ D
  | _ => True
variable (o d KL sd) in
/-- the card and the text that an ask makes the device read -/
def gate_reads : GateAsk E → Option (Card W × List W)
  | .base a tx _ => (E.O.card a).map (·.1, tx) | .shw c _ tx .. => some (c, tx)
  | .found q .. => (opn o d E.m (findKey o sd) q.hd).map fun u => (u.card o KL d sd, readTx o E.m E.X q.hd u)
  | .see h => (opn o d E.m (findKey o sd) h).map fun u => (u.card o KL d sd, readTx o E.m E.X h u) | _ => none
/-- SIGNATURES. Every pool signature that leaves is a tagged press or a found press, so found_end, spend, slots hold for logs of the gate. -/
theorem gate_sigs (c : Cx o P D) (lw : Law o E.O E.T sd) (rw' : Rows F r d KL E tm) (h : gateRelease o E sd act br a = some y) (l : Listed F D d KL sd tm a) :
    y.pool = [] ∨ (∃ p : Pr W, (p.sd = sd ∧ (∃ tx, gate_reads o d KL sd a = some (p.c, tx)) ∧ ∃ a' tx t, a = .base a' tx t ∧ E.O.req a' = some p.q) ∧ p.Any o P D d y.pool) ∨
      ∃ f : Fp W, (f.sd = sd ∧ ∃ u, a = .found f.q f.b f.nk u) ∧ f.Ok F D d E.m KL y.pool := by
  obtain ⟨a', _, _, _, _, y', _, rfl, rfl, _, n, g, _⟩ | ⟨s, h, -⟩ := rel_inv h
  · refine (lw _ _ _ _ _ g n).1.imp_right fun ⟨k, en, q, e1, e2, b, mb, B, mB, w⟩ => .inl ⟨⟨tm B, sd, k, en, q⟩, ⟨rfl, ⟨_, by rw [gate_reads, e1]; rfl⟩, _, _, _, rfl, e2⟩, Pr.Ok.any (F := F) c ⟨?_, l B mB k en q e1 e2⟩⟩
    rwa [(rw' B mB).1, (rw' b mb).2.1] at w
  cases a <;> gate_simp h
  case found q bl nk _ _ =>
    obtain ⟨b, hb, _, _, _, ⟨p, _⟩, _, rfl⟩ := h
    obtain ⟨e1, e2, e3, _⟩ := rw' b (at_mem hb)
    have p := (Option.filter_eq_some_iff.1 p).1
    rw [e2, e3] at p
    exact .inr (.inr ⟨⟨tm b, sd, q, bl, nk⟩, ⟨rfl, _, rfl⟩, ⟨_, e1 ▸ p⟩, l b (at_mem hb)⟩)
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, _, _, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact .inl rfl
theorem join_up (h : P.Ok) {r' J x} (l : r' ≤ r) (e : join o P KL r' d sd J = some x) : join o P KL r d sd J = some x := by
  obtain ⟨x, en⟩ := x
  obtain ⟨rfl, rfl, a1, a2, a3, a4, a5⟩ := join_ok h e
  simp [join, Jn.cks, h.on, a1, a2, a3, a5, Nat.le_trans a4 l]
/-- JOIN. The users' act held the word, t, n, terms and the name that the tag binds; lz is 0 or the lane's digest of a text that passed check 74. -/
theorem gate_join (rw' : Rows F r d KL E tm) (ok : P.Ok) {J tx} (h : gateRelease o E sd act br (.join J tx) = some y) :
    ∃ x, y = .card x ∧ join o P KL r d sd (J.withText o sd E.X tx) = some x ∧ (x.1.lz = E.X.dig o (J.text sd E.X tx) ∧ x.1.label = J.label ∧ x.1.place = J.p ∧ x.1.single = false) ∧
      ((E.off 135 = false → E.X.names o J.label tx = true) ∧ laneFits o E sd J tx = true) ∧ act.who = tx.head?.map (false, ·) ∧
      act.words = x.1.avk o d sd :: (val o).n J.t :: o.num J.lv.length :: E.X.terms tx := by
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩, _⟩ | ⟨s, h, u⟩ := rel_inv h
  gate_simp h
  obtain ⟨b, hb, x, ⟨j, n, t, _⟩, rfl, rfl⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := rw' b (at_mem hb)
  simp only [gateYes, Bool.and_eq_true, beq_iff_eq] at u
  rw [e1, e2, e3] at j
  have j := join_up ok e4 (show join o P KL b.r d sd _ = _ from j)
  exact ⟨x, rfl, j, by rw [(join_ok (en := x.2) ok j).1, Jn.card, fill_on ok]; exact ⟨rfl, rfl, rfl, rfl⟩, ⟨fun z => by simpa [z] using n, t⟩, u.1.1.1.2.symm, e2 ▸ u.1.1.2.symm⟩
/-- TAGS. Every tag that leaves is on an issued card. -/
theorem gate_tags (c : Cx o P D) (lw : Law o E.O E.T sd) (rw' : Rows F r d KL E tm) (h : gateRelease o E sd act br a = some y) (l : Listed F D d KL sd tm a) {x} (m : x ∈ y.tags)
    (s1 : x.1.single = true → cardC o d sd x.1 ⊆ D ∧ Small x.1 ∧ (DomainTagNumber.key, [x.1.seed o sd, o.num (4 : Nat), o.num (0 : Nat)]) ∈ D) : x.2 = x.1.tag o d sd ∧ Iss o P D r d KL sd x.1 := by
  obtain ⟨a', _, _, _, _, y', _, rfl, rfl, _, n, g, _⟩ | ⟨s, h', -⟩ := rel_inv h
  · obtain ⟨s, b, mb, e⟩ := (lw _ _ _ _ _ g n).2 x m
    exact ⟨(rw' b mb).2.1 ▸ e, (s1 s).1, (s1 s).2.1, .inl ⟨s, (s1 s).2.2⟩⟩
  cases a <;> gate_simp h'
  case join J tx =>
    obtain ⟨x', rfl, j, _⟩ := gate_join rw' c.ok h
    obtain ⟨b, hb, _⟩ := h'
    cases mem_singleton.1 m
    obtain ⟨e, t, _⟩ := join_ok (en := x.2) c.ok j
    have u := l b (at_mem hb)
    exact ⟨t, e ▸ u.1, e ▸ u.2.1, .inr ⟨_, _, j, u.2.2⟩⟩
  · obtain ⟨_, _, _, _, rfl⟩ := h'; cases m
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h'; cases m
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h'; cases m
  · obtain ⟨_, _, _, _, rfl⟩ := h'; cases m
  · obtain ⟨_, _, _, rfl⟩ := h'; cases m
  · obtain ⟨_, _, _, _, _, rfl⟩ := h'; cases m
end LedgerRules.Safe
#print axioms LedgerRules.Safe.one_law
#print axioms LedgerRules.Safe.gate_sigs
#print axioms LedgerRules.Safe.gate_join
#print axioms LedgerRules.Safe.gate_tags
