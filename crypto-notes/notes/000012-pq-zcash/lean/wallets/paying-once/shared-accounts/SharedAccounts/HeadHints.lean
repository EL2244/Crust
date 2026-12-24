import SharedAccounts.GateToChain
import SharedAccounts.SplitQuorums
/-! HINTS (a scan of heads finds F), singles on slots, and the gate with two more tests: hint (check 149), single's index (check 128). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (m : Mask W)
/-- what servers list in clear: the last cell word and three memo words (hw says where they lie): nu and 16 hints of 4 bytes -/
def headOf (hw : List W → W × W × W) (h : Hd W) : W × W × W × W := (h.As.getLastD (zero o), hw h.memo)
def hintOf (pt A : W) : Nat := m.nat (sub o pt 7 [A]) % 2 ^ 32
def hit (f : W) (x : W × W × W × W) : Bool := (List.range 16).any fun i =>
  m.nat (if i < 8 then x.2.2.1 else x.2.2.2) / 2 ^ (32 * (i % 8)) % 2 ^ 32 == hintOf o m (partOf o f x.2.1) x.1
variable (E : Firm W) (hw : List W → W × W × W) (sd : W)
def more : GateAsk E → Bool
  | .found q .. => E.off 149 || hit o E.m (fs o sd) (headOf o hw q.hd)
  | .shwCard _ _ j k _ => E.off 128 || j / 16 == k.toNat * 256
  | _ => true
def hintRelease (act : GateAct E) (br : U) (a : GateAsk E) : Option (Rep E) := if more o E hw sd a then gateRelease o E sd act br a else none
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tf : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {iss : W → List (Card W)} {hw : List W → W × W × W}
/-- the gate with more tests releases less, so every theorem on gateRelease holds; and each test passed -/
theorem hint_rel {E : Firm W} {sd act br a y} (on : E.off 149 = false ∧ E.off 128 = false) (h : hintRelease o E hw sd act br a = some y) : gateRelease o E sd act br a = some y ∧
    (∀ q b nk u, a = .found q b nk u → hit o E.m (fs o sd) (headOf o hw q.hd) = true) ∧ ∀ c en j k X, a = .shwCard c en j k X → ∃ ct < 16, j = adr k.toNat 0 ct := by
  obtain ⟨t, h⟩ := Option.ite_none_right_eq_some.1 h
  refine ⟨h, ?_, ?_⟩
  · rintro _ _ _ _ rfl; simpa [more, on.1] using t
  · rintro _ _ j k _ rfl
    have : j / 16 = k.toNat * 256 := by simpa [more, on.2] using t
    exact ⟨j % 16, Nat.mod_lt _ (by decide), by unfold adr; omega⟩
/-- HEADS. If found presses test the hint, each honest member's scan of heads alone returns F, and the reader opens it. -/
theorem heads {bad Lf R y} (e : End F D d m KL Z iss bad Lf R y) (t : ∀ f ∈ Lf, hit o m (fs o f.1.sd) (headOf o hw f.1.q.hd) = true) {i s} (l : R.lv[i]? = some (leafOf o KL s R.label))
    (k : (DomainTagNumber.kl, [(myLeaf o KL s R.label).1, (myLeaf o KL s R.label).2]) ∈ D) (n : ¬ bad (myLeaf o KL s R.label).1)
    (u : ∀ f ∈ Lf, (myLeaf o KL f.1.sd R.label).1 = (myLeaf o KL s R.label).1 → f.1.sd = s) :
    y ∈ Z.filter (fun b => hit o m (fs o s) (headOf o hw b.b.toHd)) ∧ Finds o P d m KL iss s y.b.toHd R i := by
  obtain ⟨⟨f, mf, rfl, q⟩, g⟩ := e.2.2 i s l k n u
  exact ⟨mem_filter.2 ⟨e.1, q ▸ t f mf⟩, g⟩
/-- the found presses of a log of hintRelease tested the hint -/
theorem of_hit {E : W → Firm W} {G : List (GateRun E)} {Lf} (u : Of G Lf) (h : ∀ g ∈ G, (E g.sd).m = m ∧ ((E g.sd).off 149 = false ∧ (E g.sd).off 128 = false) ∧
    hintRelease o (E g.sd) hw g.sd g.act g.br g.a = some g.y) : ∀ f ∈ Lf, ChainCircuits.hit o m (fs o f.1.sd) (headOf o hw f.1.q.hd) = true := fun f mf => by
  obtain ⟨g, mg, e, _, a⟩ := u f mf; obtain ⟨e1, on, k⟩ := h g mg
  exact e ▸ e1 ▸ (hint_rel on k).2.1 _ _ _ _ a
/-- RESTORE, from seed and chain. In a log of hintRelease, the host's scan under fs (which opens nothing) returns F, and See on it gives card, tag and vf of the roster under its name. -/
theorem heads_see (ok : P.Ok) {E : W → Firm W} {G : List (GateRun E)} {tm bad Lf R y} (e : End F D d m KL Z iss bad Lf R y) (u : Of G Lf) (h : ∀ g ∈ G, (E g.sd).m = m ∧
      ((E g.sd).off 149 = false ∧ (E g.sd).off 128 = false) ∧ hintRelease o (E g.sd) hw g.sd g.act g.br g.a = some g.y)
    {i : Nat} {s br b} (rw' : Rows F r d KL (E s) tm) (hb : (E s).T.at? br = some b) (l : R.lv[i]? = some (leafOf o KL s R.label)) (k : (DomainTagNumber.kl, [(myLeaf o KL s R.label).1, (myLeaf o KL s R.label).2]) ∈ D)
    (n : ¬ bad (myLeaf o KL s R.label).1) (v : ∀ f ∈ Lf, (myLeaf o KL f.1.sd R.label).1 = (myLeaf o KL s R.label).1 → f.1.sd = s) :
    y ∈ Z.filter (fun b => ChainCircuits.hit o m (fs o s) (headOf o hw b.b.toHd)) ∧ ∃ w x, gateRelease o (E s) s { kind := 12, who := w } br (.see y.b.toHd) = some (.seen x (R.vf o P)) ∧ x.1.avk o d s = (R.op o P d []).avk o d := by
  obtain ⟨a, f⟩ := heads e (of_hit u h) l k n v
  obtain ⟨⟨p, mp, rfl, q⟩, _⟩ := e.2.2 i s l k n v
  obtain ⟨g, mg, e1, _, ga⟩ := u p mp; obtain ⟨e2, on, t⟩ := h g mg
  have t := (hint_rel on t).1
  rw [ga] at t; rw [← e1] at rw' hb f ⊢; rw [← e1] at a; subst e2
  obtain ⟨x, _, b1, b2⟩ := see_live ok rw' hb f (q ▸ found_tx rw' t)
  exact ⟨a, _, _, b2, b1⟩
/-- SINGLES. Any keys ks: an address of slot k whose word the payer's page showed, paid past the host's test, is on the list that the seed derives. -/
theorem slots1 (c : Cx o P D) {Sg} (H : F.Ok Sg D lv vs Z M) {ks : Nat → W} {k k' : U} {ct X pk' X' i L g} (cl : ct < 16) (pg : fpS o P tf (ks (adr k.toNat 0 ct)) k X = fpS o P tf pk' k' X')
    (f1 : (tf, [ks (adr k.toNat 0 ct), (val o).n k, X]) ∈ D) (f2 : (tf, [pk', (val o).n k', X']) ∈ D) (mz : z ∈ Z) (lt : i < z.c)
    (ho : hostOkPast o P X' (z.vw i).rt L k'.toNat g = true) (hc : hostC o P L k'.toNat g ⊆ D) : k'.toNat * 2 ^ g < z.t ∧ ∃ j ∈ range 16 ++ watch g 1 0 z.t, pk' = ks j := by
  simp only [fpS, u_on c.ok.on] at pg
  have t := (c.nc.args f1 f2 pg).2
  simp only [cons.injEq, and_true] at t
  obtain ⟨rfl, t, rfl⟩ := t
  obtain rfl : k = k' := c.num.n t
  obtain ⟨n, nl, _, _, rt, _⟩ := (H.body z mz).2 i lt
  have up := c.past (rt ▸ ho) hc (append_subset.1 (H.tree n)).2
  simp only [length_map, length_take] at up
  refine ⟨by omega, _, ?_, rfl⟩
  rcases Nat.eq_zero_or_pos k.toNat with e | e
  · exact mem_append_left _ (mem_range.2 (by rw [e]; unfold adr; omega))
  · exact mem_append_right _ (mem_watch (Nat.mul_pos e (Nat.two_pow_pos g)) (by omega) (by decide) cl)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.hint_rel
#print axioms LedgerRules.Safe.heads
#print axioms LedgerRules.Safe.of_hit
#print axioms LedgerRules.Safe.slots1
#print axioms LedgerRules.Safe.heads_see
