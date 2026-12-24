import LedgerRules.SafeAcct
/-! The key lemma of the fee-note protocol on the ledger (any schedule, mints, any slot, any hash off the listed calls D).
    A spent note whose psi opens as a cell word on avk is the fee change of a lower bundle whose last cell avk signed. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)}
variable (o P) in
/-- the calls that open a cell word on au: rk = H_rk(al, os), one member of os being H_ak(au, bl) -/
def evC (au bl al : W) (os : List W) (rest : W) : List (Call W) :=
  [(DomainTagNumber.A, [rkOf (val o) P al os, rest]), (DomainTagNumber.rk, al :: os), (DomainTagNumber.ow, [au, bl])]
variable (c : Cx o P D) (H : F.Ok Sg D lv vs Z M)
include c H
/-- a spent note whose psi is a cell word is the fee change of a lower bundle -/
theorem Fam.Ok.feeBorn (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {a} (m : a ∈ F.sps z) (t : Tag o D DomainTagNumber.A a.p.f) :
    ∃ y ∈ Z, y.t < z.t ∧ y.A o (y.c - 1) = a.p.f ∧ y.b.cmF = a.cm o P := by
  obtain ⟨i, l, n, ⟨y, my, rfl, mn⟩ | mn, e, _, _, f, _⟩ := H.birth c h an m
  · have g := (H.body y my).1
    rcases mem_append.1 mn with mn | mn
    · obtain ⟨b, mb, rfl⟩ := mem_map.1 mn
      obtain ⟨mb, s⟩ := mem_filter.1 mb
      obtain ⟨_, _, p⟩ := g.ap mb
      obtain ⟨_, e1, e2, e3⟩ := p.out (cx c _) s
      cases c.tag t ⟨_, e2, f ▸ e1 ▸ e3⟩
    · cases mem_singleton.1 mn
      exact ⟨y, my, l, f, (g.chg (cx c _)).1.trans e⟩
  · cases c.tag t (f ▸ (H.mint _ mn).2.2.2)
omit c in
/-- a body is mined in the epoch of its index or the next -/
theorem Fam.Ok.epoch (mz : z ∈ Z) : z.b.x.toNat ≤ z.t / P.E ∧ z.t / P.E ≤ z.b.x.toNat + 1 := by
  have k : ∀ {vs s}, Run o P Hs vs s → ∀ g ∈ ChainCircuits.actsT vs, g.2.1 ≤ P.x g.1 ∧ g.1 ≤ Hs.exp g.2.1 := fun r => by
    induction r with
    | nil => nofun
    | snoc _ f _ ih =>
      simp only [ChainCircuits.actsT, zipIdx_append, flatMap_append, forall_mem_append, Nat.zero_add, zipIdx_singleton, flatMap_singleton, forall_mem_map]
      exact ⟨ih, f.2.2⟩
  obtain ⟨_, r⟩ := H.run
  have n := (H.body z mz).1.count
  obtain ⟨g, mg⟩ := exists_mem_of_length_pos (show 0 < z.b.pairs.length by omega)
  obtain ⟨a, b⟩ := k r _ (H.actsT ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem mg⟩)
  have e : Hs.exp z.b.x.toNat + _ + 1 = (_ + 2) * P.E := (F.N 0).exp.2 _
  exact ⟨Nat.le_trans a (Nat.div_le_div_right (by omega)), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (show z.t < (z.b.x.toNat + 2) * P.E by dsimp only at b; omega))⟩
/-- bodies with a common root are one body -/
theorem Fam.Ok.same {y} (my : y ∈ Z) (mz : z ∈ Z) (e : ∃ r ∈ F.sig.roots y, r ∈ F.sig.roots z) : y = z :=
  Classical.byContradiction fun n => let ⟨r, a, b⟩ := e
    ((H.roots c).imp (S := fun y z => y ≠ z → ∀ r ∈ F.sig.roots z, r ∉ F.sig.roots y) fun k _ => k).forall_of_forall_of_flip (fun _ _ k => (k rfl).elim)
      ((H.roots c).imp fun k _ r a b => k r b a) my mz n r b a
/-- psi fixes the height of birth -/
theorem Fam.Ok.madeT {t t' n n'} (m : F.Made Z M t n) (m' : F.Made Z M t' n') (e : n.psi = n'.psi) : t = t' := by
  have k := nodup_append.1 (map_append ▸ H.psiN c)
  obtain ⟨y, my, rfl, a⟩ | a := m <;> obtain ⟨z, mz, rfl, b⟩ | b := m'
  · rw [H.same c my mz (share c (H.body y my).1 (H.body z mz).1 a b e)]
  · exact (k.2.2 _ (mem_map_of_mem (Sig.mem_M.2 ⟨y, mem_reverse.2 my, a⟩)) _ (mem_map_of_mem (mem_map_of_mem b)) e).elim
  · exact (k.2.2 _ (mem_map_of_mem (Sig.mem_M.2 ⟨z, mem_reverse.2 mz, b⟩)) _ (mem_map_of_mem (mem_map_of_mem a)) e.symm).elim
  · exact congrArg Prod.fst (inj_on_of_nodup_map H.mintN a b e)
/-- an action that shows a nullifier of the key H_mk(xs) is a spend that opens it -/
theorem Fam.Ok.shows (mz : z ∈ Z) {xs f g} (k : (DomainTagNumber.mk, xs) ∈ D) (q : (F.N 0).nfC (o.H DomainTagNumber.mk xs) f ⊆ D) (m : g ∈ z.b.pairs)
    (e : Hs.Nf (val o) (o.H DomainTagNumber.mk xs) f = g.1 ∨ Hs.Nf (val o) (o.H DomainTagNumber.mk xs) f = g.2) :
    ∃ a ∈ F.sps z, a.mkk o P = o.H DomainTagNumber.mk xs ∧ xs = [a.p.x, a.p.o, a.p.t, a.p.f] := by
  have h := (H.body z mz).1
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) m
  rcases h.word (cx c _) ma e with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap ma
    have mk := nf_eq c q q' e'
    exact ⟨a, s, mk.symm, (c.nc.args k (p.pos (by simp [posC, sp])) (mk.trans (sp_eq c.ok.on sp a.rho).2.2.2)).2⟩
  · exact absurd (nf_t c q rfl t) (by decide)
  · exact absurd (nf_t c q rfl t) (by decide)
  · exact (nf_v c ⟨_, k, rfl⟩ q rfl w).elim
omit H in
/-- whoever opens a mined cell word on au names the signer of that cell -/
theorem Fam.signer (h : F.B Sg D z) {k au bl al os rest} (hk : k < z.c) (ec : evC o P au bl al os rest ⊆ D) (mo : owOf (val o) au bl ∈ os)
    (e : z.A o k = cellOf (val o) (rkOf (val o) P al os) rest) : (z.sw k).au = au := by
  obtain ⟨v, cs, _⟩ := h.s k hk
  simp only [callsS, evC, append_subset, cons_subset] at cs ec
  have r := (c.two cs.1.2.1 ec.1 (v.opn.symm.trans e)).1
  obtain ⟨b, hb, eb⟩ := mem_map.1 ((c.rk cs.1.1 ec.2.1 r).2 ▸ mo)
  exact (c.two (cs.2 (mem_map_of_mem hb)) ec.2.2.1 eb).1
/-- KEY LEMMA. The lower bundle y has last word psi and fee change this note; au signed a range that holds its last cell;
    every device run on that message ran under au on y and held a fee note with this kappa, psi and value w - fee. -/
theorem Fam.Ok.baton (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {a} (m : a ∈ F.sps z) {au bl al os rest}
    (ec : evC o P au bl al os rest ⊆ D) (mo : owOf (val o) au bl ∈ os) (e : a.p.f = cellOf (val o) (rkOf (val o) P al os) rest) :
    ∃ y ∈ Z, y.t < z.t ∧ y.b.As.getLast? = some a.p.f ∧ y.b.cmF = a.cm o P ∧ ∃ lo hi : U, Sg (au, msgOf (val o) P (y.b.m o P) lo hi) ∧
      ∀ au' q ks, Dev o P D au' q ks → q.tau = none → q.msg o P = msgOf (val o) P (y.b.m o P) lo hi →
        au' = au ∧ q.hd = y.b.toHd ∧ Shown o (F.at' y.t) y q ∧ ∃ n, q.chg o P = some n ∧
          kOf (val o) n.rcm n.pk = kOf (val o) (a.note o P).rcm (a.note o P).pk ∧ n.psi = a.p.f ∧ (atFee n y.b.fee.toNat).v = a.p.v := by
  obtain ⟨y, my, l, f, g⟩ := H.feeBorn c h an m ⟨_, ec (.head _), e⟩
  have b := (H.body y my).1
  have c' := cx (F := F) c y.t
  have p := (c'.cells b).1
  have hk : y.c - 1 < y.c := by omega
  refine ⟨y, my, l, ?_, g, _, _, Fam.signer c b hk ec mo (f.trans e) ▸ (b.s _ hk).2.2, fun au' q ks v t u => ?_⟩
  · rw [← f, getLast?_eq_getElem?, WB.A, getD_eq_getElem?_getD]; unfold WB.c at hk ⊢; rw [getElem?_eq_getElem hk]; rfl
  have v' := c'.dev c v
  obtain ⟨hd, r⟩ := c'.press_range b v' hk t u
  have s := c'.shown b v' hd
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 (s.last.2 r)
  obtain ⟨ma, sp⟩ := mem_filter.1 m
  obtain ⟨_, _, pa⟩ := h.ap ma
  have nc := (cx (F := F) c z.t).ap_note pa.pos sp
  have k := (s.chg n en).2.2.2
  have e1 := c.cm (k ▸ (b.chg c').2.1) (nc (.head _)) (by
    have := congrArg (fun x : Call W => o.H x.1 x.2) k
    exact this.trans ((b.chg c').1.symm.trans (g.trans (note_cm sp).symm)))
  refine ⟨?_, hd, s, n, en, e1.1, e1.2.1, e1.2.2⟩
  obtain ⟨i, x, ex, ei⟩ := mem_rng.1 r
  have rk := (c'.press_cell b v' hd ex).2.2.2.2
  have lk := b.lkC hk
  simp only [evC, linkC, cons_subset] at ec lk
  have r2 := (c.two lk.2.1.2.1 ec.1 (lk.2.2.symm.trans (f.trans e))).1
  have rc := (v.cell i x ex).2.1
  simp only [rkC, cons_subset] at rc
  obtain ⟨w, hw, ew⟩ := mem_map.1 ((c.rk rc.1 ec.2.1 ((ei ▸ rk).trans r2)).2 ▸ mo)
  exact (c.two (rc.2 (mem_map_of_mem hw)) ec.2.2.1 ew).1
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.Ok.baton
