import LedgerRules.ProfileWordEvents
import LedgerRules.SafeEndStatement
/-! Linked cells refine the box, with the evidence Sw read on the signed cell (no item word enters). Any words, any schedule. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (Sw : W → SPub W U → Prop) (D : List (Call W))
/-- the two openings, and the box's message (a proof aid: the check does not evaluate it) -/
def callsE (x : SPub W U) (w : Lw W) : List (Call W) := oaC o P w.au w.z w.rest w.blinds w.lo w.hi ++ oaC o P w.au w.zP w.restP w.blindsP w.lo w.hi ++ [(DomainTagNumber.msg, [x.m, (val o).n2 (dS o P x w).lo w.hi])]
def EOk (x : SPub W U) (w : Lw W) : Prop := okL o P x w = true ∧ (w.hd = true → Sw w.au x) ∧ callsE o P x w ⊆ D
/-- the cell that a run signs -/
def cellQ (q : SReq W) : SPub W U := q.hd.spub o P q.lo
def RunE (q : SReq W) : Prop := (∃ au ks, Dev o P D au q ks) ∧ q.cells ≠ []
def AtE (m : W) (x : W × W) : Prop := ∃ z : SPub W U, z.m = m ∧ Sw x.1 z ∧ ∀ q, RunE o P D q → cellQ o P q = z → x.2 = q.msg o P
def ViaE (x : W × W) : Prop := ∃ m r, (DomainTagNumber.msg, [m, r]) ∈ D ∧ x.2 = o.H DomainTagNumber.msg [m, r] ∧ AtE o P Sw D m x
/-- a cell of b's txid has Sw under x's au, and every run that signs this cell was under au, agrees with b and lists x's note -/
def SignedE (Lg : List (W × SReq W)) (x : HN W) (b : Body W) : Prop := ∃ z : SPub W U, z.m = b.m o P ∧ Sw x.1.au z ∧
  ∀ p ∈ Lg, p.2.tau = none → cellQ o P p.2 = z → p.1 = x.1.au ∧ Agree o P b p.2 ∧ x.2 ∈ p.2.acts true
variable {o P Sw D} (c : Cx o P D)
include c
theorem ViaE.of {x : SPub W U} {w : SWit W U Bool} (cs : callsS o P x w ⊆ D) : ViaE o P Sw D (w.au, w.msg (val o) P x) ↔ AtE o P Sw D x.m (w.au, w.msg (val o) P x) :=
  have e : w.msg (val o) P x = o.H DomainTagNumber.msg [x.m, (val o).n2 w.lo w.hi] := by simp only [SWit.msg, msgOf, u_on c.ok.on]; rfl
  have m := cs (.tail _ (.tail _ (.head _)))
  ⟨fun ⟨_, _, a, b, g⟩ => (c.two m a (e.symm.trans b)).1 ▸ g, fun g => ⟨_, _, m, e, g⟩⟩
variable {b : Hd W} (h : ∀ k < b.As.length, ∃ w, EOk o P Sw D (b.spub o P k) w)
section
include h
/-- down the chain to the signed cell -/
theorem chainE : ∀ k < b.As.length, ∀ w, EOk o P Sw D (b.spub o P k) w → ∃ z : SPub W U, z.m = b.m o P ∧ Sw w.au z ∧ ∀ q, RunE o P D q → cellQ o P q = z →
    w.lo = .ofNat q.lo ∧ w.hi = .ofNat q.hi ∧ (w.hd = true → (.ofNat k : U) = .ofNat q.lo) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l w ⟨ok, sg, cs⟩
    obtain ⟨l1, l2, a1, _, a2⟩ := okL_ok c.ok.on ok
    simp only [callsE, append_subset] at cs
    cases hd : w.hd with
    | true =>
      refine ⟨_, rfl, sg hd, fun q ⟨⟨_, _, d⟩, ne⟩ x => ?_⟩
      simp only [cellQ, Hd.spub, SPub.mk.injEq] at x a1
      have := c.dev_open d (length_pos_iff.2 ne) cs.1.1 l1 (x.1.trans a1)
      exact ⟨this.1, this.2, fun _ => x.2.1.symm⟩
    | false =>
      obtain ⟨lt, ap⟩ := a2 hd
      cases k with
      | zero => exact absurd lt UInt64.not_lt_zero
      | succ j =>
        obtain ⟨v, ov⟩ := h j (by omega)
        have cv := ov.2.2; simp only [callsE, oaC, append_subset, cons_subset] at cv
        obtain ⟨e1, e2⟩ := c.oa cs.1.2 cv.1.1.2.2 cv.1.1.2.1 l2 (ap.symm.trans (okL_ok c.ok.on ov.1).2.2.1)
        obtain ⟨e2, e3⟩ := c.al (cs.1.2 (.head _)) cv.1.1.1 e2
        obtain ⟨y, n, s, g⟩ := ih j (by omega) (by omega) v ov
        exact ⟨y, n, e1 ▸ s, fun q r e => let ⟨lo, hi, _⟩ := g q r e; ⟨e2.trans lo, e3.trans hi, nofun⟩⟩
theorem boxE {k} (lt : k < b.As.length) : ∃ w, True1 o P Hs box (ViaE o P Sw D) (.s (b.spub o P k), .s w) ∧ callsS o P (b.spub o P k) w ⊆ D := by
  obtain ⟨w, g⟩ := h k lt
  obtain ⟨l1, _, a1, a2, a3⟩ := okL_ok c.ok.on g.1
  have cs : callsS o P (b.spub o P k) (dS o P (b.spub o P k) w) ⊆ D := by
    have cs := g.2.2; simp only [callsE, oaC, rkC, append_subset, cons_subset] at cs
    exact append_subset.2 ⟨cons_subset.2 ⟨cs.1.1.2.2.1, cons_subset.2 ⟨cs.1.1.2.1, cons_subset.2 cs.2⟩⟩, cs.1.1.2.2.2⟩
  refine ⟨dS o P (b.spub o P k) w, ⟨R_box l1 rfl ⟨a1, ⟨?_, a2⟩, rfl⟩, ?_⟩, cs⟩
  · cases hd : w.hd <;> simp only [dS, hd]; exact UInt64.le_of_lt (a3 hd).1; exact UInt64.le_refl _
  · rintro _ _ ⟨⟩ ⟨⟩
    obtain ⟨y, n, s, u⟩ := chainE c h k lt w g
    refine (ViaE.of c cs).2 ⟨y, n, s, fun q r e => ?_⟩
    obtain ⟨lo, hi, hd⟩ := u q r e
    show msgOf (val o) P (b.m o P) (if w.hd then .ofNat k else w.lo) w.hi = _
    rw [SReq.msg, ← n, ← e, hi]; congr 1; split; exact hd ‹_›; exact lo
end
variable {F : Fam o P Hs}
theorem ViaE.up {t x} (h : ViaE o (F.at' t) Sw D x) : ViaE o P Sw D x :=
  let ⟨m, r, u, v, y, n, a, b⟩ := h; ⟨m, r, u, v, y, n, a, fun q ⟨⟨u, k, d⟩, g⟩ => b q ⟨⟨u, k, (cx c t).dev c d⟩, g⟩⟩
omit c
/-- Whole chain -/
theorem WitS.wordsE {J ch} {Hn : List (HN W)} {Lg : List (W × SReq W)} (w : WitS F (ViaE o P Sw D) D ch) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, Ran o P D p ∧ p.2.cells ≠ []) (hJ : P.x ch.length < J) : Words o P Hs (fun _ => True) J ch Hn Lg ∧
    ∀ x ∈ Hn, x.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.hit o P Hs J g = true → SignedE o P Sw Lg x b := by
  refine ⟨(w.words hn (fun p m => (lg p m).1) hJ).imp fun _ _ _ _ => trivial, fun x m l b mb g mg e => ?_⟩
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨s, _, n⟩ := Fam.hit c h (hn x m).1 (hn x m).2 ma e
  obtain ⟨_, _, u, mu, _, _, v, f, _⟩ := H.birth c h an s
  obtain ⟨_, a1, a2⟩ := mem_flatten.1 l
  obtain ⟨_, u', mu', _, f', v', _⟩ := H.leaf_made c (fun _ t => (hn x m).2 (mem_append_left _ (mem_append_left _ t))) a1 a2
  cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
  have h' : F.B (AtE o P Sw D (z.b.m o P)) D z := { h with s := fun k l => let ⟨a, b, g⟩ := h.s k l; ⟨a, b, (ViaE.of (x := z.b.spub o P k) c b).1 g⟩ }
  obtain ⟨_, _, ⟨y, n, s, u⟩, g⟩ : Signed o P _ Lg x x.2.v z.b := v' ▸ v ▸ Fam.theft c h' (hn x m).1 (hn x m).2 (fun p m => (lg p m).1) ma e
  exact ⟨y, n, s, fun p m t e => let ⟨⟨⟨k, d⟩, _⟩, a⟩ := lg p m; g p m t (u _ ⟨⟨_, k, d⟩, a⟩ e).symm⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.boxE
#print axioms LedgerRules.Safe.WitS.wordsE
