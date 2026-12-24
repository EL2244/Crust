import FeeChannel.NoStrand
/-! The fee-note protocol: from presses to credits. Credits for payee and payer, change and fee notes, soundness. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {D : List (Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs}
  {Z : List (WB W)} {M} {au vr : W} {q : SReq W} {g : GoF W} {b : Body W} {z : WB W} {P' : Par} {Hs' : Hist} {N' : Slot o P' Hs'} {ys : List (PyF W)}
variable (o P X) in
/-- n is the change output that the record names -/
def IsChg (au vr : W) (b : Body W) (m : Memo W) (n : Note W) : Prop := let r := X.mine o vr b.toHd m
  b.at r.2.2.1 = some (n.cm o, n.psi) ∧ n = X.innN o P au vr n.psi 8 n.psi r.2.1
variable (o P X D) in
/-- what a checked request says of the mined body b: ls are the lines of its outputs -/
structure Seen (au vr : W) (q : SReq W) (b : Body W) (m : Memo W) (ls : List (Note W × ChainCircuits.Shown W)) : Prop where
  prs : X.prs b.toHd = some m
  out : ∀ x ∈ ls, x.2.fp = zero o ∧ IsChg o P X au vr b m x.1 ∨
    ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧ Paid o P X D au vr q b g
  fee : ∀ n, q.chg o P = some n → (DomainTagNumber.k, [n.rcm, n.pk]) ∈ D ∧ let w := (X.mine o vr b.toHd m).1
    (∃ y, IsChg o P X au vr b m y ∧ n = X.innN o P au vr y.psi 10 (b.A o) w ∧ derC o au vr (X.inn (F o (X.ck o vr) 10 [y.psi])) ⊆ D) ∨
    ∃ g, Paid o P X D au vr q b g ∧ n = bat o g.l (X.cm o g) g.x (b.A o) w ∧ n.v.toNat = (q.display o P).cap
  mark : b.coin ≠ 0 → X.marked o (X.ck o vr) b.toHd = true
theorem derived {j} {n : Note W} (k : derC o au vr j ⊆ D) (e : n.pk = (pakV o au vr j).pk o P) : Derived o P D n :=
  ⟨_, (cons_subset.1 k).2, e, DomainTagNumber.key, by decide, _, k (.head _), rfl⟩
theorem Seen.duty {m ls} (h : Seen o P X D au vr q b m ls) (hd : q.hd = b.toHd) : Fee o P X D au q b := fun n e =>
  (h.fee n e).imp_right (·.imp (fun ⟨_, _, a, k⟩ => derived k (congrArg Note.pk a)) fun ⟨g, a, e, _⟩ => ⟨vr, g, _, a, hd ▸ e⟩)
theorem fee_call (dc : devC N'.sc au q ⊆ D) {n} (e : q.chg o P = some n) : (DomainTagNumber.k, [n.rcm, n.pk]) ∈ D := by
  obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x, ex, fx⟩ := Option.bind_eq_some_iff.1 ef
  exact dc (by simp only [devC, cellC, mem_append, mem_flatMap]; exact .inl (.inr ⟨x, mem_of_getLast? ex, .inr ⟨f, by simp [fx], .tail _ (.head _)⟩⟩))
theorem press_inv {chk d sd cd en ln dp ls ss} (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss)) : ∃ l s0,
    chk (cd.avk o d sd) (cd.view o sd) q = some l ∧ sign o P' byWord (fun _ _ => true) (cd.avk o d sd) q = some (dp, s0) ∧
    ls = l.map fun y => { y with kept := cd.own o P' ln q && y.kept } := by
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pr
  obtain ⟨_, _, _, ck, _, _, ⟨_, _⟩, sg, rfl, rfl, _⟩ := pr
  exact ⟨_, _, ck, sg, rfl⟩
variable (o P X) in
/-- chk tests at least what the fee-note protocol's check tests -/
def Runs (ys : List (PyF W)) (chk : W → W → SReq W → Option (List (ChainCircuits.Shown W))) : Prop := ∀ au vr q ls, chk au vr q = some ls → X.chk o P ys au vr q = some ls
variable (c : Cx o P D)
include c
theorem sh_of (h : Fm.B Sg D z) (dv : Dev o (Fm.at' z.t) D au q (cellKs o P' au)) (hd : q.hd = z.b.toHd) : Sh Fm z q := by
  have cq := cx (F := Fm) c z.t
  refine ⟨cq.shown h dv hd, fun n e => ?_⟩
  simp only [SReq.first, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    head?_eq_getElem?] at e
  obtain ⟨y, ⟨⟨x, ex, ea⟩, ⟨l0, v⟩, s⟩, rfl⟩ := e
  obtain ⟨lt, a, _⟩ := cq.press_cell h dv hd ex
  rw [l0] at lt a
  have a := congrArg (·[0]?) a
  simp only [cellKs, WB.ks] at a
  rw [getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ea).1)] at a
  simp only [getElem?_map, getElem?_zipIdx, ea, Option.map_some, actKey, v, s, ite_true] at a
  obtain ⟨g, eg, a⟩ := Option.map_eq_some_iff.1 a.symm
  split at a; swap; cases a
  rename_i on
  have e1 := (getElem?_zip_eq_some.1 eg).1
  simp only [WB.x, Body.vpub, getElem?_map, getElem?_range cq.ok.C.1, Option.map_some, Option.some.injEq] at e1
  split at e1; swap; rw [← e1] at on; cases on
  rename_i u pr
  unfold AP.key at a
  split at a; swap; split at a <;> cases a
  exact ⟨_, mem_filter.2 ⟨WB.mem_aps lt (mem_filterMap.2 ⟨g, mem_of_getElem? eg, ite_eq_left on⟩), ‹_›⟩, Key.spend.inj a,
    by rw [head?_eq_getElem?, ← show u = _ from congrArg Prod.snd e1, ← pr]; simp⟩
/-- A valid body has the txid of a press, made under any dials. -/
theorem pressed (c' : Cx o P' D) (h : Fm.B Sg D z) {chk d sd cd en ln dp ls ss} (ru : Runs o P' X ys chk) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (kc : chkC o P X ys (cd.avk o d sd) (cd.view o sd) q ⊆ D) (e : q.hd.m o P = z.b.m o P) :
    dp = q.display o P ∧ q.hd = z.b.toHd ∧ Sh Fm z q ∧ dp.outs.length ≤ ls.length ∧
      ∃ m, Seen o P X D (cd.avk o d sd) (cd.view o sd) q z.b m (dp.outs.zip ls) := by
  obtain ⟨_, _, ck, sg, rfl⟩ := press_inv pr
  have cq := cx (F := Fm) c z.t
  obtain ⟨rfl, _, dv⟩ := c'.sign sg dc
  have dv := cq.dev c' dv; have bl := sign_cls c'.ok.on sg
  obtain ⟨m, l, pa, b, f, a, mk, rfl⟩ := chk_some c'.ok.on (ru _ _ _ _ ck)
  have hd := cq.dev_hd h dv e
  have key : ∀ x ∈ (q.outsAt P').zip l, derC o (cd.avk o d sd) (cd.view o sd) (X.inn (F o (X.ck o (cd.view o sd)) 10 [x.1.1.psi])) ⊆ D ∧ match x.2 with
      | none => IsChg o P X (cd.avk o d sd) (cd.view o sd) z.b m x.1.1
      | some g => x.1.1 = X.note o g ∧ Paid o P X D (cd.avk o d sd) (cd.view o sd) q z.b g := fun ⟨⟨n, p⟩, r⟩ mx => by
    have pp := (place cq h dv hd dc bl (of_mem_zip mx).1).1
    have lt : p < z.b.n.toNat := h.count.2.2.1 ▸ (List.getElem?_eq_some_iff.1 pp).1
    have pp : z.b.at p = some (n.cm o, n.psi) := by rw [Body.at, ite_eq_left lt, pp]
    have k := append_subset.1 fun _ u => kc (mem_flatMap.2 ⟨n, outsAt_fst (P := P') q ▸ mem_map_of_mem (of_mem_zip mx).1, u⟩)
    have t := line_some c'.ok.on (f _ mx)
    obtain ⟨v, rfl⟩ := c.par c'
    refine ⟨k.1, ?_⟩
    cases r with
    | none => rw [hd] at t; exact ⟨(congrArg z.b.at t.1).symm.trans pp, t.2⟩
    | some g =>
      obtain ⟨y, my, eg, en, t⟩ := t
      have ps : g.psi = n.psi := congrArg GoF.psi eg
      exact ⟨en, m, p, y, pa, ps ▸ eg, t, ps ▸ fun _ u => k.2 (mem_flatMap.2 ⟨y, my, u⟩),
        by rw [pp, ps, cm, ← show n = _ from en]⟩
  obtain ⟨v, rfl⟩ := c.par c'
  refine ⟨rfl, hd, sh_of c h dv hd, by simp [SReq.display, b, ← outsAt_fst (P := { v with off := P.off }) q], m, hd ▸ pa, fun x mx => ?_,
    fun n k => ⟨fee_call dc k, ?_⟩, hd ▸ mk⟩
  · obtain ⟨y, my, rfl⟩ := zip_lines (m := l.map (X.face o)) (by simpa using b) (by rw [outsAt_fst]; exact mx)
    rw [zip_map_right] at my
    obtain ⟨⟨x, r⟩, mr, rfl⟩ := mem_map.1 my
    have := (key _ mr).2
    cases r with
    | none => exact .inl ⟨rfl, this⟩
    | some g => exact .inr ⟨g, by simp [face], this⟩
  · obtain ⟨⟨x, r⟩, mr, t⟩ := a n k
    obtain ⟨k1, k2⟩ := key _ mr
    rw [hd] at t
    cases r with
    | none => simp only [fee, beq_iff_eq, hd] at t; exact .inl ⟨_, k2, t, k1⟩
    | some g =>
      simp only [fee, cks_cons c'.ok.on, Bool.and_eq_true, beq_iff_eq, hd] at t
      exact .inr ⟨g, k2.2, t.1, t.2.1⟩
/-- the fingerprint fixes the full address -/
theorem adr_binds {a a' : AdF W} (k : adrC o X a ⊆ D) (k' : adrC o X a' ⊆ D) (j : a.j < 2 ^ 128) (j' : a'.j < 2 ^ 128) (e : a.pk = a'.pk)
    (e' : dg o a = dg o a') : a = a' := by
  simp only [adrC, cons_subset] at k k'
  have u := (c.nc.args k.1 k'.1 e').2
  simp only [cons.injEq, and_true] at u
  show (⟨a.j, a.pk, a.tagKey, a.ek⟩ : AdF W) = _
  rw [e, u.2.1, (c.nc.args k.2.1 k'.2.1 u.2.2).2, c.num _ _ (by omega) (by omega) u.1]
theorem Paid.fat (hd : q.hd = b.toHd) (h : Paid o P X D au vr q b g) (f : g.fat = true) : ∃ a s p, a.pk = g.l.pk ∧ dg o a = g.l.dg ∧ a.j < 2 ^ 128 ∧
    adrC o X a ⊆ D ∧ (X.fatE o (X.ovk o vr) s a g p, s) ∈ X.ents o b.toHd ∧ b.at p = some (X.cm o g, g.psi) := by
  obtain ⟨m, p, y, pm, e, en, k, pr⟩ := h
  have fy : y.how.isLeft = true := (congrArg GoF.fat e).symm.trans f
  obtain ⟨a, ey⟩ : ∃ a, y.how = .inl a := by cases u : y.how; exact ⟨_, rfl⟩; simp [u] at fy
  simp only [goC, ey, howC, append_subset] at k
  simp only [ey, entry, cks_cons c.ok.on, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, hd] at en
  obtain ⟨⟨e1, e2⟩, ⟨e3, _⟩, ⟨u, me, eu⟩, _⟩ := en
  exact ⟨a, u.2, p, e1, e2, e3, k.2, eu ▸ me, pr⟩
variable (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (hon : Hon o P X D Fm Sg Z au) {Z1 Z2} (e : Z = Z1 ++ z :: Z2) (hd : q.hd = z.b.toHd)
  (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g)
include L H hon e hd s h
theorem sent : ((z.t, z.b), { g with j := 0 }) ∈ X.walk o P Hs (X.outgoing o P (X.ovk o vr)) ((Z1 ++ [z]).map fun y => (y.t, y.b)) :=
  (chain c L H hon (Bad := False) (fun y _ vr' _ g' hd' h' el f => by
    obtain ⟨a, t, p, _, _, _, _, me, pr⟩ := h'.fat c hd' f
    rw [(K_binds c h.lnk.2.1 h'.lnk.2.1 ((congrArg Lnk.K h.lnk.1).symm.trans ((congrArg Lnk.K el).symm.trans (congrArg Lnk.K h'.lnk.1)))).2.2]
    exact .inl (mem_filterMap.2 ⟨_, me, f ▸ out_entry L pr (congrArg Lnk.K h'.lnk.1)⟩)) e hd s h rfl).resolve_right id
/-- Payee: whoever holds ik and pk of the address with the fingerprint shown credits the payment, unless decapsulation errs on that key and the coin of a mined word -/
theorem received {ik pkOf j} (q0 : 0 < X.q ik) (jl : j < 2 ^ 128) (k : adrC o X (X.adr o ik (pkOf j) j) ⊆ D)
    (ef : X.fp o g.l.pk g.l.dg = X.fp o (pkOf j) (dg o (X.adr o ik (pkOf j) j))) :
    ((z.t, z.b), { g with j }) ∈ X.walk o P Hs (X.incoming o P ik pkOf) ((Z1 ++ [z]).map fun y => (y.t, y.b)) ∨
    ∃ y ∈ Z, ∃ u ∈ y.b.pairs, X.Fails (X.dk o ik j) (o.H DomainTagNumber.sm [X.ovk o vr, X.fp o g.l.pk g.l.dg, u.1]) :=
  chain c L H hon (fun y my vr' _ g' hd' h' el f => by
    obtain ⟨a, t, p, e1, e2, e3, ka, me, pr⟩ := h'.fat c hd' f
    have u := (c.nc.args (h.lnk.2.1 (.head _)) (k (.tail _ (.tail _ (.head _)))) ef).2
    simp only [cons.injEq, and_true, true_and] at u
    rw [(K_binds c h.lnk.2.1 h'.lnk.2.1 ((congrArg Lnk.K h.lnk.1).symm.trans ((congrArg Lnk.K el).symm.trans (congrArg Lnk.K h'.lnk.1)))).2.2, ← el]
    exact (recv_entry L pr (congrArg Lnk.K h'.lnk.1) (adr_binds c ka k e3 jl (e1.trans (el ▸ u.1)) (e2.trans (el ▸ u.2))) e1 e2).imp
      (fun r => mem_flatMap.2 ⟨_, me, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ q0), f ▸ r⟩⟩) (⟨y, my, _, mem_of_getElem? pr, ·⟩)) e hd s h rfl
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.pressed
#print axioms LedgerRules.ChainCircuits.FeePay.received
#print axioms LedgerRules.ChainCircuits.FeePay.sent
