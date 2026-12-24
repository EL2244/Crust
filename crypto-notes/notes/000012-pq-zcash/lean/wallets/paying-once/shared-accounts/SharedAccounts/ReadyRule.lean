import SharedAccounts.GateToChain
/-! READY. The recursive design's Show (tag, index below 2^20, no path) and ONE host with a true view that runs sawF on a card with the same avk. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (d : Nat) (sd : W)
def shwPlain (c : Card W) (en : W) (a : Nat) : Option W := if (P.off (.slot 151) || en == c.tag o d sd) && !c.single && a < 2 ^ 20 then some (c.pk o P d sd a) else none
/-- what a host tests before its member says 'ready': rt is the note root of its view -/
def sawF (c : Card W) (vf mk0 : W) (e : U) (q : Path W Bool) (rt : W) : Bool :=
  !c.single && c.vr == o.H DomainTagNumber.vr [vf, mk0] && q.length == P.dI + P.dH && (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) q == rt
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tf : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {iss : W → List (Card W)} {bad : W → Prop}
variable (F D r d m KL Z iss) in
/-- the card shown was joined, F lies in the first n blocks with the end for every honest member, and pk is one of the 2^20 addresses that every host lists -/
def Rdy (bad : W → Prop) (Lf : List (Fp W × List (W × W))) (sd : W) (x : Card W) (pk : W) (n : Nat) : Prop := ∃ J en, join o P KL r d sd J = some (x, en) ∧ let R := J.fill o P KL sd
  (R.fits d = true ∧ jnC o P d R ⊆ D) ∧ (∃ y, y.t < n ∧ End F D d m KL Z iss bad Lf R y) ∧ ∃ a < 2 ^ 20, pk = (pakV o ((R.op o P d []).avk o d) ((R.op o P d []).vr o) a).pk o P
/-- sd's host is hostile, the payer's too. same: the card shown is the account that sd' called ready (the users' duty on names). -/
theorem ready_show {Lg Lf} (w : World F D r d m KL lv vs Z M iss bad Lg Lf) {sd x en a pk sd' x' vf mk0 e q n} (h : shwPlain o P d sd x en a = some pk) (k : cardC o d sd x ⊆ D ∧ Small x)
    (n0 : ¬ TagForged o d iss sd x) (mi : x' ∈ iss sd') (same : x'.avk o d sd' = x.avk o d sd)
    (s : sawF o P Hs x' vf mk0 e q (AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n)) = true) (sc : shwC F d sd' x' vf mk0 e q ⊆ D) : Rdy F D r d m KL Z iss bad Lf sd x pk n := by
  have c := w.c
  simp only [shwPlain, c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, sg⟩, lt⟩, rfl⟩ := h
  simp only [sawF, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', climb_val] at s
  obtain ⟨⟨⟨sg', v⟩, ql⟩, qe⟩ := s
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨s1, ⟨_, s3⟩, s4⟩ := sc
  obtain ⟨mx, J, jj, jc⟩ := (joined c w.is k sg).resolve_left n0
  obtain ⟨u, _⟩ | ⟨J', _, jj', jc'⟩ := (w.is sd' x' mi).2.2
  · cases sg'.symm.trans u
  have vv : x.vr = x'.vr := by
    obtain ⟨e1, _⟩ := join_ok c.ok jj; obtain ⟨e2, _⟩ := join_ok c.ok jj'
    rw [e1, e2] at same ⊢
    exact (c.pol (op_pol (jn_op jc).1).1 (op_pol (jn_op jc').1).1 same.symm).2.2.1
  obtain ⟨J1, en1, j1, g1, y, _, yn, ye⟩ := ready w mx sg (vv.trans v) s1 s3 s4 ql qe
  exact ⟨J1, en1, j1, g1, ⟨y, yn, ye⟩, a, lt, by rw [(join_ok c.ok j1).1]; rfl⟩
/-- the same from the runs of the gate -/
theorem ready_gate {E : W → Firm W} {tm} {G : List (GateRun E)} (c : Cx o P D) (rl : r < 256) (ok : ∀ g ∈ G, g.Ok F D r d tf m KL tm (issOf G))
    (H : F.Ok (SgL o d (fun s => bad s.1 ∨ ∃ g ∈ G, s ∈ g.y.pool) D) D lv vs Z M) {sd x en a pk sd' x' vf mk0 e q n} (h : shwPlain o P d sd x en a = some pk) (k : cardC o d sd x ⊆ D ∧ Small x)
    (n0 : ¬ TagForged o d (issOf G) sd x) (mi : x' ∈ issOf G sd') (same : x'.avk o d sd' = x.avk o d sd)
    (s : sawF o P Hs x' vf mk0 e q (AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n)) = true) (sc : shwC F d sd' x' vf mk0 e q ⊆ D) : ∃ Lf, Of G Lf ∧ Rdy F D r d m KL Z (issOf G) bad Lf sd x pk n :=
  let ⟨_, Lf, u, w⟩ := gate_world c rl ok H; ⟨Lf, u.1, ready_show w h k n0 mi same s sc⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.ready_show
#print axioms LedgerRules.Safe.ready_gate
