import FeeChannel.RoundTrips
import FeeChannel.FeeChangeKey
import LedgerRules.StaticMemoCredit
/-! On the recursive design: NO STRAND on witnessed chains (any schedule, mints, hosts, provers, co-payers; any hash off the listed calls D). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (X : FeePay W) (D : List (Call W))
/-- calls of a check: link, baton, address, evidence, inner key of the fee note -/
def lnkC (au vr pk dg : W) : List (Call W) := let f := X.fp o pk dg
  [(DomainTagNumber.ff, [X.par o, pk, dg]), (DomainTagNumber.fword, [X.ovk o vr, o.num (1 : Nat), f]), (DomainTagNumber.fword, [chi o (X.ovk o vr) f, o.num (2 : Nat), f]), (DomainTagNumber.fl, [X.ck o vr, f]), (DomainTagNumber.ow, [au, X.bl o vr f])]
def batC (l : Lnk W) (cm : W) (x : Nat) : List (Call W) :=
  [(DomainTagNumber.pk, [l.h, o.H DomainTagNumber.nk [nkB o l cm x]]), (DomainTagNumber.nk, [nkB o l cm x]), (DomainTagNumber.fword, [l.K, o.num (5 : Nat), cm, o.num x])]
def adrC (a : AdF W) : List (Call W) := [(DomainTagNumber.fh, [o.num a.j, a.tagKey, o.H DomainTagNumber.se a.ek]), (DomainTagNumber.se, a.ek), (DomainTagNumber.ff, [X.par o, a.pk, dg o a])]
def howC (au : W) (l : Lnk W) : AdF W ⊕ Ev W → List (Call W)
  | .inl a => adrC o X a | .inr e => batC o l e.cm e.x ++ evC o P au e.bl e.al e.os e.rest
def goC (au vr : W) (y : PyF W) (psi : W) : List (Call W) := let g := X.go o au vr y psi
  lnkC o X au vr y.pk y.dg ++ batC o g.l (X.cm o g) g.x ++ howC o P X au g.l y.how
def derC (au vr : W) (j : Nat) : List (Call W) := (DomainTagNumber.key, [vr, o.num (1 : Nat), o.num j]) :: keyC o (pakV o au vr j)
def chkC (ys : List (PyF W)) (au vr : W) (q : SReq W) : List (Call W) :=
  (q.acts false).flatMap fun n => derC o au vr (X.inn (F o (X.ck o vr) 10 [n.psi])) ++ ys.flatMap (goC o P X au vr · n.psi)
/-- the blind of n's address is a listed word of another tag than a link's -/
def Derived (n : Note W) : Prop := ∃ K : PK W, keyC o K ⊆ D ∧ n.pk = K.pk o P ∧ ∃ t, t ≠ DomainTagNumber.fl ∧ Tag o D t K.bl
/-- g was shown for a mined output, and its entry passed -/
def Paid (au vr : W) (q : SReq W) (b : Body W) (g : GoF W) : Prop := ∃ m p y, X.prs q.hd = some m ∧ g = X.go o au vr y g.psi ∧
  X.entry o P au vr q m p g y.how = true ∧ goC o P X au vr y g.psi ⊆ D ∧ b.at p = some (X.cm o g, g.psi)
/-- the duty of every signer under au: the fee note is on a derived address, or the baton of a shown payment -/
def Fee (au : W) (q : SReq W) (b : Body W) : Prop := ∀ n, q.chg o P = some n → (DomainTagNumber.k, [n.rcm, n.pk]) ∈ D ∧
  (Derived o P D n ∨ ∃ vr g w, Paid o P X D au vr q b g ∧ n = bat o g.l (X.cm o g) g.x (q.hd.A o) w)
variable {o P} in
/-- display = effects, and the note shown at place 0 is spent there -/
def Sh (Fm : Fam o P Hs) (z : WB W) (q : SReq W) : Prop := Safe.Shown o (Fm.at' z.t) z q ∧
  ∀ n, q.first = some n → ∃ a ∈ Fm.sps z, a.note o (Fm.at' z.t) = n ∧ z.b.pairs.head? = some a.g
/-- each signature of au on a mined body comes from a device run that met the duty -/
def Hon (Fm : Fam o P Hs) (Sg : W × W → Prop) (Z : List (WB W)) (au : W) : Prop := ∀ y ∈ Z, ∀ lo hi, Sg (au, msgOf (val o) P (y.b.m o P) lo hi) →
  ∃ au' q ks, Dev o P D au' q ks ∧ q.tau = none ∧ q.msg o P = msgOf (val o) P (y.b.m o P) lo hi ∧ (au' = au → q.hd = y.b.toHd → Fee o P X D au q y.b ∧ Sh Fm y q)
variable {o P X D} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {au vr : W} {q : SReq W} {g : GoF W} {b : Body W}
theorem x_lt (g : GoF W) : g.x < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
theorem A_last {h : Hd W} {y} (e : h.As.getLast? = some y) : h.A o = y := by rw [Hd.A, getD_eq_getElem?_getD, ← getLast?_eq_getElem?, e]; rfl
theorem Paid.lnk (h : Paid o P X D au vr q b g) : g.l = X.lnk o au vr g.l.pk g.l.dg ∧ lnkC o X au vr g.l.pk g.l.dg ⊆ D ∧ batC o g.l (X.cm o g) g.x ⊆ D := by
  obtain ⟨_, _, y, _, e, _, k, _⟩ := h
  simp only [goC, append_subset, ← e] at k
  have a := congrArg GoF.l e
  have : g.l.pk = y.pk ∧ g.l.dg = y.dg := by rw [a]; exact ⟨rfl, rfl⟩
  rw [this.1, this.2]; exact ⟨a, k.1⟩
variable (c : Cx o P D)
include c
/-- K fixes the fingerprint, the compact address and the payer's ovk -/
theorem K_binds {au' vr' pk dg pk' dg'} (k : lnkC o X au vr pk dg ⊆ D) (k' : lnkC o X au' vr' pk' dg' ⊆ D)
    (e : (X.lnk o au vr pk dg).K = (X.lnk o au' vr' pk' dg').K) : pk = pk' ∧ dg = dg' ∧ X.ovk o vr = X.ovk o vr' := by
  simp only [lnkC, cons_subset] at k k'
  have a := (c.nc.args k.2.2.1 k'.2.2.1 e).2
  simp only [cons.injEq, and_true, true_and] at a
  have b := (c.nc.args k.1 k'.1 a.2).2
  simp only [cons.injEq, and_true, true_and] at b
  exact ⟨b.1, b.2, (cons.inj (c.nc.args k.2.1 k'.2.1 a.1).2).1⟩
variable (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (hon : Hon o P X D Fm Sg Z au)
include H in
/-- a spend files the nullifier of its block's epoch -/
theorem word_of {z a} (mz : z ∈ Z) (ma : a ∈ Fm.sps z) : a.g ∈ z.b.pairs ∧
    (if z.b.x.toNat = z.t / P.E then a.g.1 else a.g.2) = Hs.Nf (val o) (a.mkk o (Fm.at' z.t)) (.ofNat (z.t / P.E)) := by
  obtain ⟨m, sp⟩ := mem_filter.1 ma
  have hz := (H.body z mz).1
  obtain ⟨_, _, pa⟩ := hz.ap m
  obtain ⟨s0, s1⟩ := pa.shows (cx c _) sp
  have ep := H.epoch mz
  refine ⟨hz.aps_pairs (cx c _) ▸ mem_map_of_mem m, ?_⟩
  split
  · next e => exact e ▸ s0
  · rw [show z.t / P.E = z.b.x.toNat + 1 by omega, UInt64.ofNat_add]; exact s1
include H in
theorem files_of {z a} (mz : z ∈ Z) (ma : a ∈ Fm.sps z) : files o P Hs (a.mkk o (Fm.at' z.t)) (z.t, z.b) = true :=
  contains_iff_mem.2 (mem_map.2 ⟨_, word_of c H mz ma⟩)
include L H hon
/-- one step down: a thin payment spends, in time, the baton of a shown payment on the same link in a lower body -/
theorem down {z} (mz : z ∈ Z) (hd : q.hd = z.b.toHd) (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g) (f : g.fat = false) :
    ∃ y ∈ Z, y.t < z.t ∧ ∃ vr' q' g', q'.hd = y.b.toHd ∧ Sh Fm y q' ∧ Paid o P X D au vr' q' y.b g' ∧ g'.l = g.l ∧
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
  obtain ⟨K, kc, pk, t, nt, tg⟩ | ⟨vr', g', w, pd, rfl⟩ := w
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
  refine ⟨y', my, lt, vr', q', g', hd', s', pd, el, fun j => ⟨?_, ?_⟩⟩
  · have ps := pa.pos
    obtain ⟨b1, _, _, b2⟩ := sp_eq (o := o) c'.ok.on sp a.rho
    simp only [posC, sp, ite_true, cons_subset] at ps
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
theorem chain {fat l j} {Bad : Prop}
    (hf : ∀ z ∈ Z, ∀ vr q g, q.hd = z.b.toHd → Paid o P X D au vr q z.b g → g.l = l → g.fat = true → { g with j } ∈ fat z.b ∨ Bad)
    {Z1 z Z2} (e : Z = Z1 ++ z :: Z2) (hd : q.hd = z.b.toHd) (s : Sh Fm z q) (h : Paid o P X D au vr q z.b g) (el : g.l = l) :
    ((z.t, z.b), { g with j }) ∈ X.walk o P Hs fat ((Z1 ++ [z]).map fun y => (y.t, y.b)) ∨ Bad := by
  induction n : Z1.length using Nat.strongRecOn generalizing Z1 z Z2 vr q g with
  | _ n ih =>
    have mz : z ∈ Z := e ▸ mem_append_right _ (.head _)
    rw [map_append, map_singleton, walk_snoc, mem_step]
    cases f : g.fat
    · obtain ⟨y, my, lt, _, _, g', hd', s', pd, el', r⟩ := down c L H hon mz hd s h f
      have so := H.sorted
      rw [e, pairwise_append, pairwise_cons] at so
      obtain ⟨Y1, Y2, rfl⟩ := append_of_mem ((mem_append.1 (e ▸ my)).resolve_right fun m => (mem_cons.1 m).elim (fun u => by subst u; omega)
        fun u => by have := so.2.1.1 y u; omega)
      refine (ih Y1.length (by simp [← n]) (Z1 := Y1) (Z2 := Y2 ++ z :: Z2) (by simp [e]) hd' s' pd (el'.trans el) rfl).imp_left fun m => .inr ⟨rfl, .inr ⟨_, ?_, f ▸ r j⟩⟩
      rw [append_cons, map_append]; exact walk_mono m
    · exact (hf z mz _ _ _ hd h el f).imp_left fun m => .inr ⟨rfl, .inl (f ▸ m)⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.chain
