import SharedAccounts.FoundingQuorums
import LedgerRules.CoFundingDevice
/-! FOUND, once, restore. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {m : Mask W} {KL : W → W × W}
  {Sg : W × W → Prop} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W}
/-- a found press at the rules of height t -/
structure Fp (W : Type) where
  t : Nat
  sd : W
  q : SReq W
  (b nk : W)
variable (F d KL) in
def Fp.calls (f : Fp W) (y : Op W) : List (Call W) := devC (F.N f.t).sc (y.pak o P d f.b f.nk).au f.q ++ opC o d y ++
  cardC o d f.sd (y.card o KL d f.sd) ++ keyC o (y.pak o P d f.b f.nk)
variable (F D d m KL) in
def Fp.Ok (f : Fp W) (ss : List (W × W)) : Prop := (∃ chk, pressFd o (F.at' f.t) KL d f.sd m chk f.q f.b f.nk = some ss) ∧
  ∀ y, opn o d m (findKey o f.sd) f.q.hd = some y → f.calls F d KL y ⊆ D ∧ Small (y.card o KL d f.sd)
theorem opn_len {f h y} (e : opn o d m f h = some y) : y.lv.length < 256 := by
  obtain ⟨i, _, e⟩ := exists_of_findSome?_eq_some e
  cases (Option.ite_none_right_eq_some.1 e).2
  simpa using Nat.mod_lt _ (by decide)
theorem found_inv (h : P.Ok) {sd chk q b nk ss} (e : pressFd o P KL d sd m chk q b nk = some ss) : ∃ y, opn o d m (findKey o sd) q.hd = some y ∧
    y.tag o = (y.card o KL d sd).tag o d sd ∧ (q.acts true).length = 1 ∧
    (∀ n ∈ q.acts true, n.pk = (y.pak o P d b nk).pk o P ∧ (y.pak o P d b nk).mkk o P n = y.mk0) ∧
    (q.lo = 0 ∧ q.hi = q.hd.As.length ∧ q.hd.coin = 0 ∧ q.hd.vbal = 0 ∧ ∃ ls, chk (y.avk o d) (y.vr o) q = some ls ∧ ls.length = (q.paid o P).length ∧ ∀ l ∈ ls, l.kept = true) ∧
    ∃ dp s0, sign o P byWord (fun _ _ => true) (y.pak o P d b nk).au q = some (dp, s0) ∧ ss = s0.map fun s => ((y.card o KL d sd).key, s.2) := by
  obtain ⟨y, a, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨⟨dp, s0⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  simp only [h.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, all_eq_true, Option.any_eq_true] at g
  obtain ⟨⟨g1, g2, g3⟩, ⟨⟨⟨⟨g4, g5⟩, _⟩, g6⟩, g7⟩, ls, g8, g9⟩ := g
  exact ⟨y, a, g1, g2, g3, ⟨g4, g5, g6, g7, ls, g8, g9⟩, dp, s0, e1, e2.symm⟩
theorem Fp.Ok.dev (c : Cx o P D) {f : Fp W} {ss x} (h : f.Ok F D d m KL ss) (mx : x ∈ ss) : ∃ y, opn o d m (findKey o f.sd) f.q.hd = some y ∧
    y.tag o = (y.card o KL d f.sd).tag o d f.sd ∧ x = ((y.card o KL d f.sd).key, f.q.msg o P) ∧ f.q.tau = none ∧
    (∀ n ∈ f.q.acts true, n.pk = (y.pak o P d f.b f.nk).pk o P ∧ (y.pak o P d f.b f.nk).mkk o P n = y.mk0) ∧
    ∃ ks, Dev o P D (y.pak o P d f.b f.nk).au f.q ks := by
  obtain ⟨⟨_, e⟩, k⟩ := h
  obtain ⟨y, a, g, _, i, _, _, _, e1, e2⟩ := found_inv (F.ok f.t) e
  obtain ⟨_, u, v⟩ := (cx (F := F) c f.t).sign (N := F.N f.t) e1 fun _ w => (k y a).1 (mem_append_left _ (mem_append_left _ (mem_append_left _ w)))
  rw [e2] at mx
  obtain ⟨x', mx', rfl⟩ := mem_map.1 mx
  obtain ⟨t, rfl⟩ := u x' mx'
  rw [t] at v
  exact ⟨y, a, g, rfl, t, i, _, c.dev (cx c f.t) v⟩
variable (o P D d) in
/-- ANY press under a tagged card that rebuilds the cells of its range: whole presses (Dev), parts of joint bundles (DevF) -/
def Pr.Any (p : Pr W) (ss : List (W × W)) : Prop := (cardC o d p.sd p.c ⊆ D ∧ Small p.c) ∧ ∀ y ∈ ss, p.en = p.c.tag o d p.sd ∧ p.q.tau = none ∧
  y = (p.c.key, p.q.msg o P) ∧ ∃ ks, Dev o P D (p.c.avk o d p.sd) p.q ks ∨ DevF o P D (p.c.avk o d p.sd) p.q ks
theorem Pr.Ok.any (c : Cx o P D) {p : Pr W} {ss} (h : p.Ok F D d ss) : p.Any o P D d ss :=
  ⟨h.2.2, fun _ m => let ⟨a, b, e, _, v⟩ := h.dev c m; ⟨a, b, e, _, .inl v⟩⟩
theorem authorityKey (c : Cx o P D) {a} {K : PK W} (h : F.B Sg D z) (m : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ msg, Sg (K.au, msg) ∧ ∀ au q ks, Dev o P D au q ks ∨ DevF o P D au q ks → q.tau = none → q.msg o P = msg →
      au = K.au ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ (Shown o (F.at' z.t) z q ∨ ShownF o (F.at' z.t) z q) := by
  have c' := cx (F := F) c z.t
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨k, m, y⟩ := h.ap m
  refine ⟨_, c'.owner h y.lt m s kc pk ▸ (h.s k y.lt).2.2, fun au q ks v t e => v.elim (fun v => ?_) fun v => ?_⟩
  · have v := c'.dev c v
    obtain ⟨hd, g⟩ := c'.press_range h v y.lt t e
    exact ⟨c'.press_owner h v hd g m s kc pk, hd, (c'.shown h v hd).spend g m s, .inl (c'.shown h v hd)⟩
  · have v := c'.devF c v
    obtain ⟨hd, g⟩ := c'.press_rangeF h v y.lt t e
    exact ⟨c'.press_ownerF h v hd g m s kc pk, hd, (c'.shownF h v hd).spend g m s, .inr (c'.shownF h v hd)⟩
variable (o d) in
/-- a valid tag that the device never issued -/
def TagForged (iss : W → List (Card W)) (sd : W) (x : Card W) : Prop := x.tag o d sd ∉ (iss sd).map (·.tag o d sd)
theorem asRead_avk {sd} {x y : Card W} (e : asRead o sd x = asRead o sd y) : x.avk o d sd = y.avk o d sd := by
  have a : x.t = y.t := congrArg (·.t) e
  have b : x.root = y.root := congrArg (·.root) e
  have v : x.view o sd = y.view o sd := congrArg (·.vr) e
  simp only [Card.avk, a, b, v]
variable {iss : W → List (Card W)} (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x)
include c is
theorem issued {sd x} (k : cardC o d sd x ⊆ D ∧ Small x) : TagForged o d iss sd x ∨ ∃ y ∈ iss sd, asRead o sd x = asRead o sd y :=
  (Decidable.em _).symm.imp_right fun u => let ⟨y, a, b⟩ := mem_map.1 u; ⟨y, a, c.card k.1 (is sd y a).1 k.2 (is sd y a).2.1 b.symm⟩
/-- a shared card with a valid tag was joined -/
theorem joined {sd x} (k : cardC o d sd x ⊆ D ∧ Small x) (s : x.single = false) : TagForged o d iss sd x ∨
    x ∈ iss sd ∧ ∃ J, join o P KL r d sd J = some (x, x.tag o d sd) ∧ jnC o P d (J.fill o P KL sd) ⊆ D :=
  (issued c is k).imp_right fun ⟨y, a, e⟩ => by
    have s' : y.single = false := (congrArg (·.single) e).symm.trans s
    have id : ∀ x : Card W, x.single = false → asRead o sd x = x := fun x s => by cases x; simp only at s; simp [asRead, Card.view, s]
    rw [id x s, id y s'] at e; subst e
    obtain ⟨u, _⟩ | ⟨J, _, j, b⟩ := (is sd x a).2.2
    · cases s.symm.trans u
    · exact ⟨a, J, (join_ok c.ok j).2.1 ▸ j, b⟩
omit is in
/-- a leaf that is a nullifier of an opened key is shown by a spend with that opening -/
theorem nf_leaf (H : F.Ok Sg D lv vs Z M) {i l nk h rcm psi e} (el : lv[i]? = some l) (ml : Hs.Nf (val o) (o.H DomainTagNumber.mk [nk, h, rcm, psi]) e ∈ l)
    (mc : (DomainTagNumber.mk, [nk, h, rcm, psi]) ∈ D) (q : (F.N 0).nfC (o.H DomainTagNumber.mk [nk, h, rcm, psi]) e ⊆ D) :
    ∃ y ∈ Z, y.t = i ∧ ∃ a ∈ F.sps y, a.p.x = nk ∧ a.p.o = h ∧ a.p.t = rcm ∧ a.p.f = psi := by
  rcases H.leaf i l el _ ml with ⟨y, my, rfl, w⟩ | ⟨n, mn, w⟩
  · have hy := (H.body y my).1
    simp only [Body.leaves, mem_append, mem_map, mem_cons, not_mem_nil, or_false] at w
    rcases w with ⟨g, mg, w⟩ | w
    · obtain ⟨a, ma, rfl⟩ := hy.pair (cx c _) mg
      rcases hy.word (cx c _) ma (.inl rfl) with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, v⟩
      · have sp := (mem_filter.1 s).2
        obtain ⟨_, _, p⟩ := hy.ap ma
        have := (c.nc.args mc (p.pos (by simp [posC, sp])) ((nf_eq c q q' (w.symm.trans e')).trans (sp_eq c.ok.on sp a.rho).2.2.2)).2
        simp only [cons.injEq, and_true] at this
        exact ⟨y, my, rfl, a, s, this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
      · exact absurd (nf_t c q w t) (by decide)
      · exact absurd (nf_t c q w t) (by decide)
      · exact (nf_v c ⟨_, mc, rfl⟩ q w v).elim
    · exact absurd (nf_t c q rfl ⟨_, (hy.chg (cx c _)).2.1, w.trans (hy.chg (cx c _)).1⟩) (by decide)
  · exact absurd (nf_t c q rfl ⟨_, (H.mint _ mn).1, w.symm⟩) (by decide)
omit c is in
theorem all_places {s : List Nat} {n i} (a : s.Nodup) (b : ∀ i ∈ s, i < n) (l : n ≤ s.length) (h : i < n) : i ∈ s :=
  ((subperm_of_subset a fun x mx => mem_range.2 (b x mx)).perm_of_length_le (by simpa using l)).symm.subset (mem_range.2 h)
omit c is in
theorem ofNat_len {n} (h : n < 256) : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega
variable (o P d m KL iss) in
/-- seed sd finds in the signed part h the roster R, its own place i and a tag that its device takes, on a card that it issued -/
def Finds (sd : W) (h : Hd W) (R : Jn W) (i : Nat) : Prop := ∃ u, opn o d m (findKey o sd) h = some u ∧ u = { R.op o P d u.tags with p := i } ∧
  (u.card o KL d sd).ok o P d sd (u.tag o) = true ∧ u.card o KL d sd ∈ iss sd ∧ R.lv[i]? = some (leafOf o KL sd R.label)
abbrev VerLists (bad : W → Prop) (Lg : List (Pr W × List (W × W))) (Lf : List (Fp W × List (W × W))) (y : W × W) : Prop :=
  bad y.1 ∨ (∃ x ∈ Lg, y ∈ x.2) ∨ ∃ x ∈ Lf, y ∈ x.2
variable (o P D d m KL iss) in
/-- place i of R on body y: its key is bad, or a tag was forged, or a found press by its key read this roster in y -/
def Place (bad : W → Prop) (Lg : List (Pr W × List (W × W))) (Lf : List (Fp W × List (W × W))) (y : WB W) (R : Jn W) (i : Nat) : Prop :=
  ∃ ws, (DomainTagNumber.kl, ws) ∈ D ∧ R.lv[i]? = some (o.H DomainTagNumber.kl ws) ∧ let key := ws.headD (zero o)
    (bad key ∨ (∃ p ∈ Lg, p.1.c.key = key ∧ p.1.en = p.1.c.tag o d p.1.sd ∧ TagForged o d iss p.1.sd p.1.c) ∨
     ∃ f ∈ Lf, f.1.q.hd = y.b.toHd ∧ ∃ u, opn o d m (findKey o f.1.sd) y.b.toHd = some u ∧ (u.card o KL d f.1.sd).key = key ∧
       (u.tag o = (u.card o KL d f.1.sd).tag o d f.1.sd ∧ TagForged o d iss f.1.sd (u.card o KL d f.1.sd) ∨ Finds o P d m KL iss f.1.sd y.b.toHd R u.p))
/-- every place signed a spend of the seed key -/
theorem places {bad Lg Lf} (lg : ∀ x ∈ Lg, x.1.Any o P D d x.2) (lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2) {y a} {R : Jn W} (rc : jnC o P d R ⊆ D)
    (fr : R.fits d = true) (rl : R.lv.length < 256) (hy : F.B (SgL o d (VerLists bad Lg Lf) D) D y) (s : a ∈ F.sps y)
    (e : a.p.x = R.nk ∧ a.p.o = (R.pak o P d).hd o ∧ a.p.t = R.rcm ∧ a.p.f = R.psi) : ∀ i < R.lv.length, Place o P D d m KL iss bad Lg Lf y R i := fun i il => by
  obtain ⟨oc, kc⟩ := jn_op rc
  have pk : (a.note o P).pk = (R.pak o P d).pk o P := by
    rw [AP.note, (sp_eq c.ok.on (mem_filter.1 s).2 a.rho).1, e.1, e.2.1, PK.pk, u_on c.ok.on]; rfl
  obtain ⟨_, sg, G⟩ := authorityKey c hy s kc pk
  obtain ⟨s', nd, le, al⟩ := sg _ R.lv (R.vf o P) (op_pol oc).2 (avkF_on c.ok ..).symm
  obtain ⟨ws, w1, w2, w3⟩ := al i (all_places nd (fun j mj => let ⟨_, _, q, _⟩ := al j mj; (List.getElem?_eq_some_iff.1 q).1) (ofNat_len rl ▸ le) il)
  refine ⟨ws, w1, w2, w3.imp_right (Or.imp ?_ ?_)⟩
  · rintro ⟨p, mp, y⟩
    obtain ⟨en, t, q, ks, v⟩ := (lg p mp).2 _ y
    refine ⟨p, mp, (congrArg Prod.fst q).symm, en, (issued c is (lg p mp).1).resolve_right fun ⟨x, mx, u⟩ => ?_⟩
    exact wall c (is _ x mx) rc ((asRead_avk u).symm.trans (G _ _ _ v t (congrArg Prod.snd q).symm).1)
  · rintro ⟨f, mf, y⟩
    obtain ⟨u, ou, tg, q, t, ins, ks, v⟩ := (lf f mf).dev c y
    obtain ⟨e1, e2, e3, _⟩ := G _ _ _ (.inl v) t (congrArg Prod.snd q).symm
    obtain ⟨k, sm⟩ := (lf f mf).2 u ou
    simp only [Fp.calls, append_subset] at k
    refine ⟨f, mf, e2, u, e2 ▸ ou, (congrArg Prod.fst q).symm, (joined c is ⟨k.1.2, sm⟩ rfl).imp (⟨tg, ·⟩) fun ⟨mi, J, j, jc⟩ => ?_⟩
    obtain ⟨n, rt, vf, l⟩ := c.pol (op_pol oc).2 (op_pol k.1.1.2).2 ((avkF_on c.ok ..).symm.trans (e1.symm.trans (avkF_on c.ok ..)))
    simp only [Jn.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fr
    have l : R.lv = u.lv := l (by have := congrArg UInt64.toNat n; rwa [ofNat_len (opn_len ou), ofNat_len (n := (R.op o P d []).lv.length) rl] at this) fr.2
    have vf : R.vf o P = u.vf := vf
    have mk : R.mk0 o P d = u.mk0 := by
      obtain ⟨i1, i2⟩ := ins _ e3
      have := pk.symm.trans i1
      simp only [PK.pk, u_on c.ok.on] at this
      obtain ⟨h1, h2⟩ := c.two (kc (by simp [keyC])) (k.2 (by simp [keyC])) this
      have h2 := (cons.inj (c.nc.args (kc (by simp [keyC])) (k.2 (by simp [keyC])) h2).2).1
      rw [← i2, Jn.mk0, PK.mkk, ← h1, ← h2, AP.note, e.2.2.1, e.2.2.2]; rfl
    obtain ⟨jx, _, jf, _⟩ := join_ok c.ok j
    have v2 := (c.two (k.1.1.2 (.head _)) ((jn_op jc).1 (.head _)) (congrArg Card.vr jx)).1
    obtain ⟨f1, f2, f3, _⟩ := c.vf rc jc (vf.trans v2)
    have g1 : u.label = R.label := (congrArg Card.label jx).trans f1.symm
    have g2 : u.lz = R.lz := (congrArg Card.lz jx).trans f2.symm
    have g3 : u.t = R.t := (congrArg Card.t jx).trans f3.symm
    have eu : u = { R.op o P d u.tags with p := u.p } := by cases u; simp only [Jn.op] at *; simp [*]
    have av : ((J.fill o P KL f.1.sd).op o P d []).avk o d = (R.op o P d []).avk o d := by
      have := congrArg (Card.avk o d f.1.sd) jx
      rw [Jn.card, card_avk, card_avk, eu] at this; exact this.symm
    have sj := c.sameJ jc rc ((fill_fits c.ok ..).trans jf) (by simp [Jn.fits, fr]) av
    have ow := (fill_own (o := o) c.ok KL f.1.sd jf).1
    have pp : (J.fill o P KL f.1.sd).p = u.p := (congrArg Card.place jx).symm
    rw [sj, pp] at ow
    exact ⟨u, e2 ▸ ou, eu, by simp [Card.ok, tg], mi, ow⟩
variable (F d) in
omit c is in
def shwC (sd : W) (x : Card W) (vf mk0 : W) (e : U) (pt : Path W Bool) : List (Call W) :=
  (DomainTagNumber.vr, [vf, mk0]) :: (cardC o d sd x ++ (F.N 0).nfC mk0 e ++ climbC o DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt)
/-- FOUND. On any witnessed chain: if SHOW gave (pk, X) and a mined cell was proved on a root that passes the host's test on X, then a tag
    was forged, or the card was joined on a roster R, and a lower block spends R's seed key in a body that EVERY place of R signed. -/
theorem found_chain (rl : r < 256) {bad Lg Lf} (lg : ∀ x ∈ Lg, x.1.Any o P D d x.2) (lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2)
    (H : F.Ok (SgL o d (VerLists bad Lg Lf) D) D lv vs Z M) {sd x en j vf mk0 e pt pk X} (h : shw o P Hs d sd x en j vf mk0 e pt = some (pk, X))
    (sc : shwC F d sd x vf mk0 e pt ⊆ D ∧ Small x) (mz : z ∈ Z) {k L n g} (lt : k < z.c) (ho : hostOk o P X (z.vw k).rt L n g = true) (hc : hostC o P L n g ⊆ D) :
    (en = x.tag o d sd ∧ TagForged o d iss sd x) ∨ x ∈ iss sd ∧ ∃ J, join o P KL r d sd J = some (x, en) ∧ let R := J.fill o P KL sd
      jnC o P d R ⊆ D ∧ pk = (pakV o ((R.op o P d []).avk o d) ((R.op o P d []).vr o) j).pk o P ∧
      ∃ y ∈ Z, y.t < z.t ∧ (∃ a ∈ F.sps y, a.mkk o P = R.mk0 o P d) ∧ ∀ i < R.lv.length, Place o P D d m KL iss bad Lg Lf y R i := by
  simp only [shw, c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨rfl, s⟩, v⟩, pl⟩, rfl, rfl⟩ := h
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨⟨s1, ⟨s2, s3⟩, s4⟩, sm⟩ := sc
  refine (joined c is ⟨s2, sm⟩ s).imp (⟨rfl, ·⟩) fun ⟨mi, J, jj, jc⟩ => ⟨mi, J, jj, jc, ?_⟩
  obtain ⟨rfl, _, jf, _, _, jl, _⟩ := join_ok c.ok jj
  obtain rfl : (J.fill o P KL sd).mk0 o P d = mk0 := (c.two ((jn_op jc).1 (.head _)) s1 v).2
  have nz : Hs.Nf (val o) ((J.fill o P KL sd).mk0 o P d) e ≠ zero o := let ⟨_, _, t⟩ := nf_tag (F.N 0) s3; c.nz t
  obtain ⟨q, ql, qc, qe⟩ := c.prefix ho nz pl s4 hc
  obtain ⟨i, l, el, ml, _, _, l1, l2, _⟩ := H.under c (H.body z mz).2 (p := ⟨false, false, false, 0, vf, vf, vf, vf, vf, q, ⟨[], [], [], []⟩⟩) lt qc ql qe nz
  rw [mk_on c.ok] at ml s3
  obtain ⟨y, my, rfl, a, sa, ea⟩ := nf_leaf c H el ml (jc (.tail _ (.head _))) s3
  refine ⟨rfl, y, my, by omega, ⟨a, sa, ?_⟩, places c is lg lf jc ((fill_fits c.ok ..).trans jf) (by simp [fill_on c.ok]; omega) (H.body y my).1 sa ea⟩
  rw [AP.mkk, (sp_eq c.ok.on (mem_filter.1 sa).2 a.rho).2.2.2, ea.1, ea.2.1, ea.2.2.1, ea.2.2.2, mk_on c.ok]
omit is in
/-- an honest member: own leaf at place i, key not bad, no other seed in the log makes this key, no forged tag -/
theorem Place.member {bad Lg Lf y i sd} {R : Jn W} (h : Place o P D d m KL iss bad Lg Lf y R i) (nd : R.lv.Nodup) (l : R.lv[i]? = some (leafOf o KL sd R.label))
    (kc : (DomainTagNumber.kl, [(myLeaf o KL sd R.label).1, (myLeaf o KL sd R.label).2]) ∈ D) (nb : ¬ bad (myLeaf o KL sd R.label).1)
    (n1 : ∀ p ∈ Lg, ¬ TagForged o d iss p.1.sd p.1.c) (n2 : ∀ f ∈ Lf, ∀ u, opn o d m (findKey o f.1.sd) f.1.q.hd = some u → ¬ TagForged o d iss f.1.sd (u.card o KL d f.1.sd))
    (n3 : ∀ f ∈ Lf, (myLeaf o KL f.1.sd R.label).1 = (myLeaf o KL sd R.label).1 → f.1.sd = sd) :
    (∃ f ∈ Lf, f.1.sd = sd ∧ f.1.q.hd = y.b.toHd) ∧ Finds o P d m KL iss sd y.b.toHd R i := by
  obtain ⟨ws, w1, w2, w⟩ := h
  obtain rfl := (c.nc.args w1 kc (Option.some.inj (w2.symm.trans l))).2
  obtain w | ⟨p, mp, _, _, w⟩ | ⟨f, mf, e, u, ou, ky, ⟨_, w⟩ | w⟩ := w
  · exact (nb w).elim
  · exact (n1 p mp w).elim
  · exact (n2 f mf u (e ▸ ou) w).elim
  · obtain ⟨u', ou', eu, a, b, g⟩ := w
    cases ou.symm.trans ou'
    have lb : u.label = R.label := congrArg Op.label eu
    obtain rfl := n3 f mf ((congrArg (fun l => (myLeaf o KL f.1.sd l).1) lb).symm.trans ky)
    obtain rfl : u.p = i := (Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 g).1 nd).1 (g.trans l.symm)
    exact ⟨⟨f, mf, rfl, e⟩, u, ou, eu, a, b, g⟩
omit is in
/-- A key is spent by one body of a chain. -/
theorem once (H : F.Ok Sg D lv vs Z M) : Z.Pairwise fun y y' => ∀ a ∈ F.sps y, ∀ a' ∈ F.sps y', a.mkk o P ≠ a'.mkk o P := by
  have u := (H.lawsM c).unique.2.2
  replace u := pairwise_reverse.1 (pairwise_map.1 (pairwise_append.1 u).1)
  refine u.imp_of_mem fun {y y'} my my' u a s a' s' e => ?_
  have := congrArg (Note.cm o) (H.same_note c (H.body y my).1 (H.body y my).2 (H.body y' my').1 (H.body y' my').2 s s' (.inr e))
  rw [note_cm (mem_filter.1 s).2, note_cm (mem_filter.1 s').2] at this
  exact u _ (mem_append_left _ (mem_map.2 ⟨a', s', rfl⟩)) (mem_append_left _ (mem_map.2 ⟨a, s, this⟩))
end LedgerRules.Safe
#print axioms LedgerRules.Safe.found_chain
#print axioms LedgerRules.Safe.Place.member
#print axioms LedgerRules.Safe.once
