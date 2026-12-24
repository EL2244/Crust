import FlatLookup.TaggedBoxSoundness
/-! Approved pages, mined, found; on witnesses and on THE node on bytes. No premise on funding, on other signers or on the finder. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : FL W} {D : List (Safe.Call W)} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
  {q : SReq W} {ys : List (Payee W)} {au vr : W} {kd : Nat} {P' : Par} {Hs' : Hist} {N' : Slot o P' Hs'} {b : Body W}
variable (o P F D) in
def Delivered (kd : Nat) (au vr : W) (b : Body W) (n : Note W) (l : ChainCircuits.Shown W) : Prop :=
  (l.first = false → ∃ g ∈ F.own o P kd au vr b, g.nt = n) ∧ (l.fp = zero o ∧ l.first = false ∨
    ∃ g ∈ F.sent o P kd vr b, g.nt = n ∧ g.fp = l.fp ∧ l.fp ≠ zero o ∧ o.H DomainTagNumber.stx g.text = l.text ∧ ∀ kd au' vr' j, let a := F.adr o P kd au' vr' j; let ik := F.X.key o vr' 0 0
      F.X.has j = true → kind j = kd → 0 < F.q kd → fpC o F.X a ⊆ D → l.fp = F.X.fp o a → g.j = j ∧ ∀ pkOf, pkOf j a.pk = some a.pk → g ∈ F.incoming o P kd ik pkOf b ∨
        ∃ p : Nat, b.pairs[p]? = some (n.cm o, n.psi) ∧ F.X.Fails (F.X.dk o ik (F.scope o kd ik j)) (o.H DomainTagNumber.sm [F.X.key o vr 1 0, l.fp, n.cm o, o.num p]))
variable (o P F) in
/-- on request q the device's check tests at least what FL's does -/
def Runs (kd : Nat) (ys : List (Payee W)) (ck : W → W → SReq W → Option (List (ChainCircuits.Shown W))) (q : SReq W) : Prop := ∀ au vr ls, ck au vr q = some ls → F.chk o P kd ys au vr q = some ls
/-- NO STRAND: each line is delivered or void, the fee note is in the record, and a bundle of a kind above 0 carries its mark -/
theorem pressed (c : Cx o P D) (c' : Cx o P' D) (L : Lw o F.X) (h : BOk Au N Sg D z) {ck d sd cd en ln dp ls ss} (ru : Runs o P' F kd ys ck q)
    (pr : ChainCircuits.press o P' d sd ck cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o F.X y.a ⊆ D)
    (e : dp.txid = z.b.m o P) : (∀ x ∈ dp.outs.zip ls, Delivered o P F D kd (cd.avk o d sd) (cd.view o sd) z.b x.1 x.2 ∨ Vs.Void o x.1 x.2) ∧ dp.outs.length ≤ ls.length ∧
    (∀ n, dp.chg = some n → ∃ g ∈ F.own o P kd (cd.avk o d sd) (cd.view o sd) z.b, g.nt = atFee n z.b.fee.toNat) ∧ (kd ≠ 0 → F.marked o P (cd.avk o d sd) (cd.view o sd) z.b = true) := by
  have on := c.ok.on
  simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pr
  obtain ⟨_, _, _, ck, _, _, ⟨_, _⟩, sg, rfl, rfl, _⟩ := pr
  obtain ⟨rfl, _, dv⟩ := c'.sign sg dc
  have dv := c.dev c' dv; have bl := sign_cls c'.ok.on sg
  obtain ⟨l, _, a, ⟨m1, m2, m3⟩, b, f, rfl⟩ := (chk_iff c'.ok.on).1 (ru _ _ _ ck)
  obtain ⟨v, rfl⟩ := c.par c'
  have hd := c.dev_hd h dv e
  generalize cd.avk o d sd = au at *; generalize cd.view o sd = vr at *
  rw [hd] at a f m1 m3
  have ch {u y} (t : F.X.mine o P au vr (F.sH o z.b.toHd) = some u) (s : y ∈ (z.b.cmF, atFee u.2.1 z.b.fee.toNat) :: z.b.pairs.map fun g => (g.1, u.2.2 g.2))
      (r : y.2.cm o = y.1) : ∃ g ∈ F.own o P kd au vr z.b, g.nt = y.2 :=
    ⟨_, mem_append_right _ (mem_flatMap.2 ⟨u, Option.mem_toList.2 t, mem_map_of_mem (mem_filter.2 ⟨s, by simp [r]⟩)⟩), rfl⟩
  refine ⟨fun x mx => ?_, by simp [SReq.display, b, ← outsAt_fst (P := { v with off := P.off }) q], fun n k => ?_, fun k => ?_⟩
  · obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
    obtain ⟨pp, _⟩ := place c h dv hd dc bl (of_mem_zip my).1
    have := f _ my; split at this
    · next t =>
      obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
      have e := beq_iff_eq.1 e
      obtain ⟨g, a, b⟩ := ch t (.tail _ (mem_map_of_mem (mem_of_getElem? pp))) (congrArg (Note.cm o) e)
      cases this; exact .inl ⟨fun _ => ⟨g, a, b.trans e⟩, .inl ⟨rfl, rfl⟩⟩
    split at this
    · next t => cases this; exact .inr (by simpa [Vs.void, on, Vs.Void, Vs.blank] using t)
    obtain ⟨y, fy, t, rfl⟩ := (line_iff (P := P) on).1 this
    obtain ⟨i, mi⟩ := t.mem
    have ky := fc y (mem_of_find?_eq_some fy)
    have st : (⟨n, y.a.j, F.X.fp o y.a, y.text⟩ : Got W) ∈ F.sent o P kd vr z.b := mem_filterMap.2 ⟨_, ents_sub (Nat.le_add_right ..) mi, (both on L t pp).1⟩
    have pk : n.pk = y.a.pk := congrArg Note.pk t.ln.nt
    refine .inl ⟨fun k => ⟨_, mem_append_left _ (mem_filter.2 ⟨st, ?_⟩), rfl⟩, .inr ⟨_, st, rfl, rfl, c.nc.ne (ky (.head _)), rfl, fun kd' au' vr' j hj hk g0 k e => ?_⟩⟩
    · have w : y.own = true := by simpa [face] using k
      simp [pk, t.ln.own w, by simpa [w] using t.ln.j]
    · have e := (PS.fp_binds c.nc c.num ky k (L.lt t.ln) (L.law.lt hj) e).2
      obtain rfl : y.a.j = j := congrArg Adr.j e
      subst hk
      have ow : y.own = false := Bool.eq_false_iff.2 fun w => by have := t.ln.j; rw [w, ite_eq_left rfl, has_out hj] at this; cases this
      exact ⟨rfl, fun pkOf w => (recv_entry on L t pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl)) (by rw [congrArg Adr.pk e]; exact w)).imp
        (fun r => mem_flatMap.2 ⟨_, ents_sub (by simp [ow]) mi, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ g0), r⟩⟩) (⟨p, pp, ·⟩)⟩
  · obtain ⟨u, t, rfl⟩ := a n k
    exact ch t (.head _) (congrArg Prod.fst (cons.inj ((c.shown h dv hd).chg _ k).2.2.1).1).symm
  · obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (m2.resolve_left k)
    obtain ⟨u, t, rfl⟩ := a n e
    simp only [marked, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff, beq_iff_eq, Option.any_eq_true]
    exact ⟨⟨fun u => m1 ((ents_pos k).trans u), (m3.resolve_left (by simp [e])).1.trans (ite_eq_right k)⟩, .inr ⟨u, t, (congrArg Prod.fst (cons.inj ((c.shown h dv hd).chg _ e).2.2.1).1).symm⟩⟩
/-- a payment that the user means: kind, account and index of the address whose fingerprint she holds (shw_spec), and the value -/
structure Mean (W : Type) where
  kd : Nat
  (au vr : W)
  j : Nat
  v : U
variable (o P F)
def Mean.pg (m : Mean W) : W × U := (F.X.fp o (F.adr o P m.kd m.au m.vr m.j), m.v)
def calls (ys : List (Payee W)) (M : List (Mean W)) : List (Safe.Call W) := (ys.map (·.a) ++ M.map fun m => F.adr o P m.kd m.au m.vr m.j).flatMap (fpC o F.X)
/-- body b ALONE gives the account the note -/
def Gets (b : Body W) (kd : Nat) (au vr : W) (n : Note W) : Prop := ∃ g ∈ F.scan o P kd au vr b, g.nt = n
/-- DefaultFormat.Paid with kinds. The outputs part into those meant, one each, credited to the account meant (or decapsulation errs on the one coin), in Sent with the text shown;
    and the rest, the payer's or void. -/
def Paid (Cr : Nat → W → W → Note W → Prop) (kd : Nat) (au vr : W) (b : Body W) (dp : Display (Note W) W) (ps : List (Page W)) (M : List (Mean W)) : Prop :=
  (kd ≠ 0 → F.marked o P au vr b = true) ∧ (∀ n, dp.chg = some n → Cr kd au vr (atFee n b.fee.toNat)) ∧ ∃ (pay : List (Note W × W)) (rest : List (Note W)),
    pay.map (·.1) ++ rest ~ dp.outs ∧ (∀ n ∈ rest, Cr kd au vr n ∨ n.v = 0 ∧ n.pk = zero o) ∧ pay.map (fun x => (x.2, x.1.v)) ~ M.map (·.pg o P F) ∧
    ∀ x ∈ pay, ∀ m ∈ M, (m.pg o P F).1 = x.2 → let ik := F.X.key o m.vr 0 0
      (∃ g ∈ F.sent o P kd vr b, g.nt = x.1 ∧ g.fp = x.2 ∧ ∃ t, [.to x.2 x.1.v, .text t] <:+: ps ∧ o.H DomainTagNumber.stx t = o.H DomainTagNumber.stx g.text) ∧ (Cr m.kd m.au m.vr x.1 ∨ ∃ p : Nat,
        b.pairs[p]? = some (x.1.cm o, x.1.psi) ∧ F.X.Fails (F.X.dk o ik (F.scope o m.kd ik m.j)) (o.H DomainTagNumber.sm [F.X.key o vr 1 0, x.2, x.1.cm o, o.num p]))
variable {o P F}
theorem Paid.imp {Cr Cr' dp ps M} (h : Paid o P F Cr kd au vr b dp ps M) (g : ∀ kd au vr n, Cr kd au vr n → Cr' kd au vr n) : Paid o P F Cr' kd au vr b dp ps M :=
  ⟨h.1, fun n e => g _ _ _ _ (h.2.1 n e), let ⟨p, r, a, b, c, d⟩ := h.2.2
    ⟨p, r, a, fun n m => (b n m).imp_left (g _ _ _ _), c, fun x m u v w => (d x m u v w).imp_right (·.imp_left (g _ _ _ _))⟩⟩
theorem press_inv {A ck d sd R c en ln own x r} (h : press o P A ck d sd R ys c en ln own q x = some r) :
    pressL o P d sd R ck c en ln own q x = some r.1 ∧ ∃ pp, (r.1.1.1.1.outs.zip r.1.1.1.2.1).mapM (DefaultFormat.page o P ys) = some pp ∧
      r.2 = .acct (c.avk o d sd) c.label c.t.toNat c.n :: pp.flatten ++ r.1.1.1.1.chg.toList.map fun n => Page.own (n.v - UInt64.ofNat r.1.1.1.1.cap) (c.own o P ln q) := by
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, u, _, v, rfl⟩ := h; exact ⟨u, _, v, rfl⟩
theorem paid_of (c : Cx o P D) (c' : Cx o P' D) (L : Lw o F.X) (h : BOk Au N Sg D z) {A ck d sd R cd en ln own x r into} {M : List (Mean W)}
    (ru : Runs o P' F kd ys ck q) (pr : press o P' A ck d sd R ys cd en ln own q x = some r) (ap : DefaultFormat.approves (M.map (·.pg o P F)) into r.2 = true)
    (hm : ∀ m ∈ M, F.X.has m.j = true ∧ kind m.j = m.kd ∧ 0 < F.q m.kd) (k : devC N'.sc (cd.avk o d sd) q ++ calls o P F ys M ⊆ D) (e : r.1.1.1.1.txid = z.b.m o P) :
    Paid o P F (Gets o P F z.b) kd (cd.avk o d sd) (cd.view o sd) z.b r.1.1.1.1 r.2 M := by
  obtain ⟨p1, pp, p2, e2⟩ := press_inv pr
  obtain ⟨i, j⟩ := DefaultFormat.pages c'.ok.on p2
  have fc {a} (m : a ∈ ys.map (·.a) ++ M.map fun m => F.adr o P m.kd m.au m.vr m.j) : fpC o F.X a ⊆ D := fun _ u => k (mem_append_right _ (mem_flatMap.2 ⟨a, m, u⟩))
  obtain ⟨f3, f2, f1, mk⟩ := pressed c c' L h ru (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) p1).1).1 (append_subset.1 k).1
    (fun y m => fc (mem_append_left _ (mem_map_of_mem m))) e
  have ap := (Bool.and_eq_true_iff.1 ap).1
  have inf : pp.flatten <:+: r.2 := e2 ▸ ⟨[_], _, rfl⟩
  rw [e2, filterMap_append, filterMap_cons_none rfl, filterMap_map, (filterMap_eq_nil_iff (l := r.1.1.1.1.chg.toList)).2 (by intro _ _; rfl), append_nil] at ap
  let t (x : Note W × ChainCircuits.Shown W) := x.2.first && x.2.fp != zero o
  refine ⟨mk, fun n u => let ⟨g, a, b⟩ := f1 n u; ⟨g, (mem_scan c.ok.on).2 (.inr ⟨mk, a⟩), b⟩, ((r.1.1.1.1.outs.zip r.1.1.1.2.1).filter t).map fun x => (x.1, x.2.fp),
    ((r.1.1.1.1.outs.zip r.1.1.1.2.1).filter (!t ·)).map (·.1), ?_, forall_mem_map.2 fun x m => ?_, ?_, forall_mem_map.2 fun x m u mu e => ?_⟩
  · rw [map_map]; exact (map_append ..).symm ▸ ((filter_append_perm t _).map (·.1)).trans (by rw [map_fst_zip f2])
  · obtain ⟨m, g⟩ := mem_filter.1 m
    refine (f3 x m).imp (fun d => let ⟨g, a, b⟩ := d.1 ?_; ⟨g, (mem_scan c.ok.on).2 (.inr ⟨mk, a⟩), b⟩) fun v => ⟨v.1, v.2.1⟩
    exact d.2.elim (·.2) fun ⟨_, _, _, _, n, _⟩ => by simpa [t, n] using g
  · rw [map_map]; exact i ▸ isPerm_iff.1 ap
  · obtain ⟨m, g⟩ := mem_filter.1 m
    simp only [t, Bool.and_eq_true, bne_iff_ne] at g
    obtain ⟨h1, h2, h3⟩ := hm u mu
    obtain ⟨y, my, a1, a2, _, a3, w⟩ := ((f3 x m).resolve_right fun v => g.2 (congrArg (·.fp) v.2.2)).2.resolve_left (g.2 ·.1)
    exact ⟨⟨y, my, a1, a2, (j x m g.1 g.2).imp fun _ s => ⟨s.1.trans inf, s.2.trans a3.symm⟩⟩,
      ((w _ _ _ _ h1 h2 h3 (fc (mem_append_right _ (mem_map_of_mem mu))) e.symm).2 _ rfl).imp_left fun r => ⟨y, (mem_scan c.ok.on).2 (.inl r), a1⟩⟩
theorem paid_at {Fm : Fam o P Hs} (c : Cx o P D) (L : Lw o F.X) (h : Fm.B Sg D z) {t A ck d sd R cd en ln own x r into} {M : List (Mean W)}
    (ru : Runs o (Fm.at' t) F kd ys ck q) (pr : press o (Fm.at' t) A ck d sd R ys cd en ln own q x = some r) (ap : DefaultFormat.approves (M.map (·.pg o P F)) into r.2 = true)
    (hm : ∀ m ∈ M, F.X.has m.j = true ∧ kind m.j = m.kd ∧ 0 < F.q m.kd) (k : devC (Fm.N t).sc (cd.avk o d sd) q ++ calls o P F ys M ⊆ D) (e : r.1.1.1.1.txid = z.b.m o P) :
    Paid o P F (Gets o P F z.b) kd (cd.avk o d sd) (cd.view o sd) z.b r.1.1.1.1 r.2 M := paid_of (cx c z.t) (cx c t) L h ru pr ap hm k e
theorem rows_snd (ch : List (Blk W)) : (rows ch).map (·.2) = Safe.bodies ch := by
  induction ch with
  | nil => rfl
  | cons b r ih => simp [rows, ih, Safe.bodies, Function.comp_def]
variable {m : PS W} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)}
variable (o P Hs F m a ch ms) in
/-- credited by the scan of blocks, or found, a leaf, and the chain shows its nullifier -/
def Has (kd : Nat) (au vr : W) (n : Note W) : Prop := n ∈ F.credit o P Hs kd au vr m a ch ms ∨
  ∃ g ∈ F.found o P kd au vr m (rows ch) ms, g.nt = n ∧ n.cm o ∈ a.leaves.flatten ∧ a.live o P Hs ((pakV o au vr g.j).mkk o P n) = false
theorem Gets.has (on : ∀ c, P.off c = false) {n l} (mb : b ∈ Safe.bodies ch) (ml : l ∈ a.leaves) (s : b.leaves ⊆ l) (h : Gets o P F b kd au vr n) : Has o P Hs F m a ch ms kd au vr n := by
  obtain ⟨g, h, rfl⟩ := h
  obtain ⟨u, v⟩ := scan_sound on h
  obtain ⟨y, my, rfl⟩ := mem_map.1 (rows_snd ch ▸ mb)
  have f : g ∈ F.found o P kd au vr m (rows ch) ms := mem_append_left _ (mem_flatMap.2 ⟨y, my, h⟩)
  cases e : a.live o P Hs ((pakV o au vr g.j).mkk o P g.nt)
  · exact .inr ⟨g, f, rfl, mem_flatten.2 ⟨l, ml, s v⟩, e⟩
  · refine .inl (mem_eraseDups.2 (mem_map_of_mem (mem_filter.2 ⟨f, ?_⟩)))
    simp only [accept, on, e, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem]
    exact ⟨u, l, ml, s v⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES. APPROVED, MINED, FOUND: any host, any funding, any kinds of payer and payees, any finder. -/
theorem final {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {F : FL W4} (m : PS W4) (ms) {A : Tab W4} {kd t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ck ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4} {M : List (Mean W4)} (law : Lw oK F.X) (ru : Runs oK ((FF).at' t) F kd ys ck q)
    (pr : press oK ((FF).at' t) A ck d sd R ys cd en ln own q x = some r) {into} (ap : DefaultFormat.approves (M.map (·.pg oK P F)) into r.2 = true)
    (hm : ∀ m ∈ M, F.X.has m.j = true ∧ kind m.j = m.kd ∧ 0 < F.q m.kd) (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.1.txid = b.m oK P) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ calls oK P F ys M)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (Paid oK P F (fun kd au vr n => Gets oK P F b kd au vr n ∧ Has oK P H0 F m (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms kd au vr n)
        kd (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1.1 r.2 M)) := by
  intro C fr kn
  refine (bytesQuad k tr (Tg_app.2 ⟨hB, Tg_app.2 ⟨devC_tg (scQuad k t).a _ _, Tg_flat fun _ => by unfold fpC; tg⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun ⟨nc2, c, Z, zb, H, _⟩ => ?_)
  obtain ⟨z, mz, ez⟩ := mem_map.1 (zb ▸ hb)
  obtain ⟨bl, m1, m2⟩ := mem_flatMap.1 hb
  obtain ⟨y, my, ey⟩ := mem_map.1 m2
  obtain ⟨u, mu, eu⟩ := mem_map.1 (mem_reverse.1 m1)
  have a3 := h.split.1.toNode.split.1.arch.2.2
  subst ez eu
  exact (paid_at (Fm := (FF).split _ nc2) c law (H.body z mz).1 ru pr ap hm
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) e).imp fun _ _ _ _ g => ⟨g, Gets.has c.ok.on hb
      (by rw [a3]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu))) (fun _ w => mem_append_left _ (mem_flatMap.2 ⟨y, my, ey ▸ w⟩)) g⟩
theorem lawBytes (K E) : Lw oK (flBytes oK K E).X := have L : PS.Law oK (ps1 K) := lawGap K; ⟨L.xor, L.un, show 9 < 128 by decide⟩
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.pressed
#print axioms LedgerRules.ChainCircuits.FL.final
