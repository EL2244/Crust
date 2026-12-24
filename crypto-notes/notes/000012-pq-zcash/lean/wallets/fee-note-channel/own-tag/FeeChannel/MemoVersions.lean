import FeeChannel.OwnedHoldings
/-! Theorem 1 beside other memo versions. The versions together must meet three conditions: (1) two versions with one par word are one code; (2) every check ever live under avk leaves the fee note on a
    card address or on a blind H_fl(., fp) with fp under its own par; (3) readers run every version ever live. downV to found_anyV repeat the single-version proofs with one more case. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (X : FeePay W) (D : List (Safe.Call W))
/-- n lies on a link of another memo version -/
def Alien (n : Note W) : Prop := ∃ K : PK W, keyC o K ⊆ D ∧ n.pk = K.pk o P ∧
  ∃ k x xs, (DomainTagNumber.fl, [k, o.H DomainTagNumber.ff (x :: xs)]) ∈ D ∧ (DomainTagNumber.ff, x :: xs) ∈ D ∧ K.bl = o.H DomainTagNumber.fl [k, o.H DomainTagNumber.ff (x :: xs)] ∧ x ≠ X.par o
/-- E: anything more that is known of the press that made a baton -/
def FeeV (E : Body W → SReq W → W → GoF W → Prop) (au : W) (q : SReq W) (b : Body W) : Prop := ∀ n, q.chg o P = some n → (DomainTagNumber.k, [n.rcm, n.pk]) ∈ D ∧
  (Alien o P X D n ∨ Derived o P D n ∨ ∃ vr g w, (Paid o P X D au vr q b g ∧ E b q vr g) ∧ n = bat o g.l (X.cm o g) g.x (q.hd.A o) w)
def HonV (E : Body W → SReq W → W → GoF W → Prop) (Fm : Fam o P Hs) (Sg : W × W → Prop) (Z : List (WB W)) (au : W) : Prop := ∀ y ∈ Z, ∀ lo hi, Sg (au, msgOf (val o) P (y.b.m o P) lo hi) →
  ∃ au' q ks, Dev o P D au' q ks ∧ q.tau = none ∧ q.msg o P = msgOf (val o) P (y.b.m o P) lo hi ∧ (au' = au → q.hd = y.b.toHd → FeeV o P X D E au q y.b ∧ Sh Fm y q)
variable {o P X D} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {au vr : W} {q : SReq W} {g : GoF W} {b : Body W} {d : Nat} {E : Body W → SReq W → W → GoF W → Prop}
/-- the duty met under version X' serves version X -/
theorem Fee.ver (on : ∀ c, P.off c = false) {X' : FeePay W} (t : X' = X ∧ (∀ vr g, E b q vr g) ∨ X'.par o ≠ X.par o) (h : Fee o P X' D au q b) : FeeV o P X D E au q b := fun n e =>
  (h n e).imp_right fun h => h.elim (.inr <| .inl ·) fun ⟨vr, g, w, p, u⟩ => t.symm.imp (fun t => by
    obtain ⟨l, k, k'⟩ := p.lnk
    simp only [lnkC, batC, cons_subset] at k k'
    have l : g.l.h = (X'.batK o au vr g).hd o := congrArg Lnk.h l
    exact ⟨X'.batK o au vr g, cons_subset.2 ⟨k.2.2.2.2.1, cons_subset.2 ⟨k'.2.1, cons_subset.2 ⟨l ▸ k'.1, nil_subset _⟩⟩⟩,
      by rw [u, PK.pk, Safe.u_on on, ← l]; rfl, _, _, _, k.2.2.2.1, k.1, rfl, t⟩) fun (t : X' = X ∧ ∀ vr g, E b q vr g) => .inr (t.1 ▸ ⟨vr, g, w, ⟨p, t.2 _ _⟩, u⟩)
section
variable (c : Cx o P D) (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (hon : HonV o P X D E Fm Sg Z au)
include c L H hon
/-- one step down: a thin payment spends, in time, the baton of a shown payment on the same link in a lower body -/
theorem downV {z} (mz : z ∈ Z) (hd : q.hd = z.b.toHd) (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g) (f : g.fat = false) :
    ∃ y ∈ Z, y.t < z.t ∧ ∃ vr' q' g', q'.hd = y.b.toHd ∧ Sh Fm y q' ∧ Paid o P X D au vr' q' y.b g' ∧ E y.b q' vr' g' ∧ g'.l = g.l ∧
      ∀ j, X.hits o P Hs ((y.t, y.b), { g' with j }) (z.t, z.b) = true ∧ X.thin o P { g' with j } z.b = some { g with j } := by
  obtain ⟨gl, lc, _⟩ := h.lnk
  obtain ⟨m, p, y, pm, e, en, k, pr⟩ := h
  have fy : y.how.isLeft = false := (congrArg GoF.fat e).symm.trans f
  obtain ⟨ev, ey⟩ : ∃ ev, y.how = .inr ev := by cases u : y.how; simp [u] at fy; exact ⟨_, rfl⟩
  simp only [goC, ← e, ey, howC, append_subset, batC, cons_subset] at k
  simp only [ey, entry, cks_cons c.ok.on, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem, c.ok.on, Bool.false_eq_true, ite_false,
    Option.mem_toList] at en
  obtain ⟨⟨⟨e1, e2⟩, ⟨xl, cl, mc, e3⟩, e4, n3, _⟩, n, mn, e5, e6, _⟩ := en
  obtain ⟨a, ma, rfl, h0⟩ := s.2 n mn
  obtain ⟨hz, an⟩ := H.body z mz
  obtain ⟨y', my, lt, la, _, lo, hi, sg, r⟩ := H.baton c hz an ma k.2.2 e4 e6
  obtain ⟨au', q', ks, dv, t, u, fe⟩ := hon y' my lo hi sg
  obtain ⟨ea, hd', _, n', en', kk, _⟩ := r _ _ _ dv t u
  obtain ⟨fe, s'⟩ := fe ea hd'
  obtain ⟨tk, w⟩ := fe n' en'
  obtain ⟨ma', sp⟩ := mem_filter.1 ma
  obtain ⟨_, _, pa⟩ := hz.ap ma'
  have c' := cx (F := Fm) c z.t
  obtain ⟨r1, r2⟩ := c.two tk (c'.ap_note pa.pos sp (.tail _ (.head _))) kk
  have p1 := congrArg Note.pk e5; have p2 := congrArg Note.rcm e5
  have r2 := r2.trans p1; have r1 := r1.trans p2
  simp only [lnkC, cons_subset] at lc
  obtain ⟨K, kc, pk, u, x, xs, k1, k2, eb, nx⟩ | w := w
  · simp only [keyC, cons_subset] at kc
    rw [pk, PK.pk, Safe.u_on c.ok.on] at r2
    have := (c.two kc.1 lc.2.2.2.2.1 ((c.two kc.2.2.1 k.2.1.1 r2).1.trans (congrArg Lnk.h gl))).2
    exact (nx (cons.inj (c.nc.args k2 lc.1 (c.two k1 lc.2.2.2.1 (eb.symm.trans this)).2).2).1).elim
  obtain ⟨K, kc, pk, t, nt, tg⟩ | ⟨vr', g', w, ⟨pd, eE⟩, rfl⟩ := w
  · simp only [keyC, cons_subset] at kc
    rw [pk, PK.pk, Safe.u_on c.ok.on] at r2
    have := (c.two kc.1 lc.2.2.2.2.1 ((c.two kc.2.2.1 k.2.1.1 r2).1.trans (congrArg Lnk.h gl))).2
    exact (nt (c.tag tg ⟨_, lc.2.2.2.1, this⟩)).elim
  obtain ⟨gl', lc', bc⟩ := pd.lnk
  simp only [batC, cons_subset] at bc
  have a1 := (c.nc.args bc.2.2.1 k.2.1.2.2.1 r1).2
  simp only [cons.injEq, and_true, true_and] at a1
  obtain ⟨a1, a2, a3⟩ := a1
  have a3 := c.num _ _ (x_lt g') (by omega) a3
  obtain ⟨a4, a5, _⟩ := K_binds c lc' (by simpa only [lnkC, cons_subset] using lc) ((congrArg Lnk.K gl').symm.trans (a1.trans (congrArg Lnk.K gl)))
  have el : g'.l = g.l := by
    have := (c.two bc.1 k.2.1.1 r2).1
    show (⟨g'.l.pk, g'.l.dg, g'.l.K, g'.l.h⟩ : Lnk W) = _
    rw [a4, a5, a1, this]
  refine ⟨y', my, lt, vr', q', g', hd', s', pd, eE, el, fun j => ⟨?_, ?_⟩⟩
  · have ps := pa.pos
    obtain ⟨b1, _, _, b2⟩ := sp_eq (o := o) c'.ok.on sp a.rho
    simp only [Safe.posC, sp, ite_true, cons_subset] at ps
    obtain ⟨b3, b4⟩ := c.two ps.2.2.1 k.2.1.1 (b1.symm.trans p1)
    have b4 := (cons.inj (c.nc.args ps.2.1 k.2.1.2.1 b4).2).1
    have mk : a.mkk o (Fm.at' z.t) = X.mkB o P { g' with j } (y'.b.A o) := by
      show _ = mkOf (val o) P (nkB o g'.l (X.cm o g') g'.x) g'.l.h (bat o g'.l (X.cm o g') g'.x _ 0).rcm _
      rw [A_last la, el, a2, a3, ← b3, ← b4]; exact congrArg (mkOf (val o) P _ _ · _) p2
    have w := UInt64.le_iff_toNat_le.1 (s.1.win cl mc)
    have ep := H.epoch mz
    simp only [hits, leads, filed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, head?_map, h0, Option.map_some]
    exact ⟨.inr (show 0 < g'.x ∧ _ ≤ endE g'.x by rw [a3]; unfold endE at e3 ⊢; split at e3 <;> simp only [*, ite_true, ite_false] <;> omega), hd ▸ n3, congrArg some (mk ▸ (word_of c H mz ma).2)⟩
  · rw [thin_entry (g0 := { g' with j }) L pr (hd ▸ pm) e1 (hd ▸ e2) el, ← f]
/-- NO STRAND, for any reader of first contacts on link l: a shown, mined payment is in the record of the bodies up to its own. -/
theorem chainV {fat l j} {Bad : Prop}
    (hf : ∀ z ∈ Z, ∀ vr q g, q.hd = z.b.toHd → Paid o P X D au vr q z.b g → g.l = l → g.fat = true → { g with j } ∈ fat z.b ∨ Bad)
    {Z1 z Z2} (e : Z = Z1 ++ z :: Z2) (hd : q.hd = z.b.toHd) (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g) (el : g.l = l) :
    ((z.t, z.b), { g with j }) ∈ X.walk o P Hs fat ((Z1 ++ [z]).map fun y => (y.t, y.b)) ∨ Bad := by
  induction n : Z1.length using Nat.strongRecOn generalizing Z1 z Z2 vr q g with
  | _ n ih =>
    have mz : z ∈ Z := e ▸ mem_append_right _ (.head _)
    rw [map_append, map_singleton, walk_snoc, mem_step]
    cases f : g.fat
    · obtain ⟨y, my, lt, _, _, g', hd', s', pd, _, el', r⟩ := downV c L H hon mz hd s h f
      have so := H.sorted
      rw [e, pairwise_append, pairwise_cons] at so
      obtain ⟨Y1, Y2, rfl⟩ := append_of_mem ((mem_append.1 (e ▸ my)).resolve_right fun m => (mem_cons.1 m).elim (fun u => by subst u; omega)
        fun u => by have := so.2.1.1 y u; omega)
      refine (ih Y1.length (by simp [← n]) (Z1 := Y1) (Z2 := Y2 ++ z :: Z2) (by simp [e]) hd' s' pd (el'.trans el) rfl).imp_left fun m => .inr ⟨rfl, .inr ⟨_, ?_, f ▸ r j⟩⟩
      rw [append_cons, map_append]; exact walk_mono m
    · exact (hf z mz _ _ _ hd h el f).imp_left fun m => .inr ⟨rfl, .inl (f ▸ m)⟩
variable {z Z1 Z2} (e : Z = Z1 ++ z :: Z2) (hd : q.hd = z.b.toHd) (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g)
include e hd s h
theorem sentV : ((z.t, z.b), { g with j := 0 }) ∈ X.walk o P Hs (X.outgoing o P (X.ovk o vr)) ((Z1 ++ [z]).map fun y => (y.t, y.b)) :=
  (chainV c L H hon (Bad := False) (fun y _ vr' _ g' hd' h' el f => by
    obtain ⟨a, t, p, _, _, _, _, me, pr⟩ := h'.fat c hd' f
    rw [(K_binds c h.lnk.2.1 h'.lnk.2.1 ((congrArg Lnk.K h.lnk.1).symm.trans ((congrArg Lnk.K el).symm.trans (congrArg Lnk.K h'.lnk.1)))).2.2]
    exact .inl (mem_filterMap.2 ⟨_, me, f ▸ out_entry L pr (congrArg Lnk.K h'.lnk.1)⟩)) e hd s h rfl).resolve_right id
/-- Payee: whoever holds ik and pk of the address with the fingerprint shown credits the payment, unless decapsulation errs on that key and the coin of a mined word -/
theorem receivedV {ik pkOf j} (q0 : 0 < X.q ik) (jl : j < 2 ^ 128) (k : adrC o X (X.adr o ik (pkOf j) j) ⊆ D)
    (ef : X.fp o g.l.pk g.l.dg = X.fp o (pkOf j) (dg o (X.adr o ik (pkOf j) j))) :
    ((z.t, z.b), { g with j }) ∈ X.walk o P Hs (X.incoming o P ik pkOf) ((Z1 ++ [z]).map fun y => (y.t, y.b)) ∨
    ∃ y ∈ Z, ∃ u ∈ y.b.pairs, X.Fails (X.dk o ik j) (o.H DomainTagNumber.sm [X.ovk o vr, X.fp o g.l.pk g.l.dg, u.1]) :=
  chainV c L H hon (fun y my vr' _ g' hd' h' el f => by
    obtain ⟨a, t, p, e1, e2, e3, ka, me, pr⟩ := h'.fat c hd' f
    have u := (c.nc.args (h.lnk.2.1 (.head _)) (k (.tail _ (.tail _ (.head _)))) ef).2
    simp only [cons.injEq, and_true, true_and] at u
    rw [(K_binds c h.lnk.2.1 h'.lnk.2.1 ((congrArg Lnk.K h.lnk.1).symm.trans ((congrArg Lnk.K el).symm.trans (congrArg Lnk.K h'.lnk.1)))).2.2, ← el]
    exact (recv_entry L pr (congrArg Lnk.K h'.lnk.1) (adr_binds c ka k e3 jl (e1.trans (el ▸ u.1)) (e2.trans (el ▸ u.2))) e1 e2).imp
      (fun r => mem_flatMap.2 ⟨_, me, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ q0), f ▸ r⟩⟩) (⟨y, my, _, mem_of_getElem? pr, ·⟩)) e hd s h rfl
end
variable {z : WB W} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)}
theorem found_anyV (c : Cx o P D) (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch) (fl : Filed o a ch ms)
    {P' Hs' chk sd cd en ln dp ls ss ys as} {N' : Slot o P' Hs'} (c' : Cx o P' D) (ru : Runs o P' X ys chk) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (k : devC N'.sc (cd.avk o d sd) q ++ chkC o P X ys (cd.avk o d sd) (cd.view o sd) q ⊆ D) (ka : as.flatMap (fun y => adrC o X (full o P X y)) ⊆ D)
    (hon : HonV o P X D E Fm Sg Z (cd.avk o d sd)) (mz : z ∈ Z) (e : q.hd.m o P = z.b.m o P) :
    Found o P Hs X a ch ms (cd.avk o d sd) (cd.view o sd) (z.t, z.b) dp ls as := by
  obtain ⟨rfl, hd, s, l, m, v⟩ := pressed c c' (H.body z mz).1 ru pr (append_subset.1 k).1 (append_subset.1 k).2 e
  obtain ⟨Z1, Z2, eZ⟩ := append_of_mem mz
  have r : rows ch = (Z1 ++ [z]).map (fun y => (y.t, y.b)) ++ Z2.map fun y => (y.t, y.b) := by simp [← er, eZ]
  have st {g} (p : Paid o P X D _ (cd.view o sd) q z.b g) := r ▸ walk_mono (sentV c L H hon eZ hd s p)
  have kp {k n} (u : (k, n) ∈ X.kept o P _ _ z.b _) : Has o P Hs X a ch ms (cd.avk o d sd) (cd.view o sd) n := has_found c.ok.on fl
    (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨(z.t, z.b), er ▸ mem_map_of_mem mz, u⟩)))
  refine ⟨fun n u => ?_, l, fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg c.ok.on t; kp u) fun ⟨g, f, n, p⟩ =>
    ⟨g, f, f ▸ c.nc.ne (p.lnk.2.1 (.head _)), n, st p, fun y my q0 jl ef => ?_⟩⟩
  · obtain t | ⟨_, g, p, t⟩ := v.feeNote c.ok.on u (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm
    · exact let ⟨_, u⟩ := t _; kp u
    · exact kp (t _ 0 (mem_map.2 ⟨_, mem_filter.2 ⟨st p, beq_iff_eq.2 rfl⟩, rfl⟩))
  · rw [f] at ef ⊢
    refine (receivedV (pkOf := fun j => (X.pub o y.1 y.2.1 j).pk o P) c L H hon eZ hd s p q0 jl (fun _ u => ka (mem_flatMap.2 ⟨y, my, u⟩)) ef).imp
      (fun t => ⟨⟨_, _, by rw [r, map_append, append_assoc]; rfl, by rwa [map_append] at t⟩, has_found c.ok.on fl
        (mem_append_left _ (mem_append_left _ (mem_map.2 ⟨_, r ▸ walk_mono t, Prod.ext rfl n.symm⟩)))⟩) fun ⟨w, mw, u, mu, t⟩ =>
      ⟨u, mem_flatMap.2 ⟨_, by rw [← rows_snd, ← er, map_map]; exact mem_map_of_mem mw, mu⟩, t⟩
variable (X Fm d) in
def versC (ad : Nat) (x : Pf W) (Lg : List (FeePay W × Pf W)) (p : Quo W) (as : List (W × W × Nat)) : List (Safe.Call W) :=
  ((X, x) :: Lg).flatMap (fun x => x.2.calls x.1 Fm d) ++ polQ o ad 1 p ++ as.flatMap fun y => adrC o X (full o P X y)
theorem versC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {ad x Lg p as} : Tg (versC X Fm d ad x Lg p as) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => Pf.tg t _, by unfold polQ; tg⟩, Tg_flat fun _ => by unfold adrC; tg⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- versions with other numbers have other par words -/
theorem par_ne {W} [DecidableEq W] {o : Ops W} (num : NumInj o) {X X' : PS W} (a : X.ver < 2 ^ 64 ∧ X.g < 2 ^ 64 ∧ X.t < 2 ^ 64 ∧ X.len < 2 ^ 64)
    (b : X'.ver < 2 ^ 64 ∧ X'.g < 2 ^ 64 ∧ X'.t < 2 ^ 64 ∧ X'.len < 2 ^ 64) (n : X.ver ≠ X'.ver) : X.par o ≠ X'.par o := fun e => by
  have := num _ _ (by omega) (by omega) e; omega
end LedgerRules.ChainCircuits.FeePay
