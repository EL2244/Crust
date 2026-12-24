import SeedRecovery.RecordLog
/-! The theorem found. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)} {rt : Nat → W}
  {au vr au' vr' : W} {q : SReq W} {ev : Evd W β γ} {ls : List (Line W)} {t i j : Nat} {b : Body W} {a : Line W}
variable (o P Hs X B D bc nfC ch) in
/-- the chain mines the txid of a press, in any form -/
structure Mn (au vr : W) (q : SReq W) (ev : Evd W β γ) (ls : List (Line W)) (t i : Nat) (b : Body W) : Prop where
  pr : Press o P Hs X B D bc nfC au vr q ev ls
  at' : At ch t i b
  id : q.hd.m o P = b.m o P
variable (o X) in
def lfp (a : Line W) : W := X.fp o a.nt.pk a.hr
variable (o X) in
def lcr (a : Line W) (j t : Nat) : Cr W := ⟨a.nt, j, lfp o X a, a.text, some a.ch, t⟩
variable (o P Hs X B D bc nfC) in
structure LnOk (au vr : W) (q : SReq W) (R : W) (ρ : Rw W) (a : Line W) (p : Pay W γ) : Prop where
  ok : PayOk o P Hs X B au vr q R a.nt p (a.nt.pk, a.hr, a.ch, a.text)
  face : Pay.face o X vr a.nt.psi p = (a.nt.pk, a.hr, a.ch, a.text)
  e : ρ.e = X.payE o vr (X.w o ρ) ρ.A a.nt p
  fat : a.fat = ρ.e.d.isSome
  calls : payC o P X bc nfC au vr a.nt p ⊆ D
  opn : (a.nt, a.text) ∈ ρ.prs.filterMap (X.opn o a.nt.pk (lfp o X a) a.ch ρ.e.box)
theorem acts_cell {n} : n ∈ q.acts false ↔ ∃ x ∈ q.cells, n ∈ outsOfCell x := by
  simp only [SReq.acts, outsOfCell, filter_flatMap, map_flatMap, mem_flatMap]
variable (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins)
section
variable (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b)
include c L F m
theorem Mn.hd : q.hd = b.toHd := F.hd m.at' m.pr.run m.id
theorem Mn.chk : Chk o P Hs X B au vr q ev ls := check_ok L c.num m.pr.chk
theorem Mn.shp : Shp o X b := ⟨⟨(F.len m.at').1.trans (m.hd c L F ▸ (m.chk c L F).n :), (m.hd c L F ▸ (m.chk c L F).fit :)⟩, (m.hd c L F ▸ (m.chk c L F).shape :)⟩
theorem Mn.len : q.cells.length = b.As.length := (m.hd c L F ▸ (m.chk c L F).c :)
theorem Mn.pay {r x y l} (ex : q.cells[r]? = some x) (z : (x, y) ∈ q.cells.zip ev.ys)
    (k : CellOk o P Hs X B au vr q ev.X x y r (X.ent o q.hd.As.length q.hd.memo r, l)) : ((outsOfCell x).filter (!isVoid o ·) = [] ∧ l = [] ∧
      (X.row o t i b r).e.d = none ∧ ((X.row o t i b r).e.n, (X.row o t i b r).e.box) = X.blank o (X.chg o vr) (X.row o t i b r).A) ∨
    ∃ a p, l = [a] ∧ a.r = r ∧ (outsOfCell x).filter (!isVoid o ·) = [a.nt] ∧ LnOk o P Hs X B D bc nfC au vr q ev.X (X.row o t i b r) a p := by
  have hd := m.hd c L F
  obtain ⟨u, v, w⟩ | ⟨p, n, rfl, u, v, w, el⟩ := k
  · rw [hd] at w; exact .inl ⟨u, v, congrArg (·.d) w, congrArg (fun e => (e.n, e.box)) w⟩
  dsimp only at w el; subst el
  have k := pay_ok L v; have pk : n.pk = (Pay.face o X vr n.psi p).1 := congrArg Note.pk k.nt
  have mn : n ∈ outsOfCell x := (mem_filter.1 (u ▸ mem_singleton.2 rfl)).1
  obtain ⟨g1, g2, _⟩ := F.out m.at' m.pr.run hd (m.chk c L F).lo ex mn
  rw [((m.chk c L F).cell r x ex).1] at g1
  have w' : (X.row o t i b r).e = X.payE o vr (X.w o (X.row o t i b r)) (X.row o t i b r).A n p := by
    rw [hd] at w; have : (X.row o t i b r).e.d.isSome = p.isFat := (congrArg (·.d.isSome) w).trans (by cases p <;> rfl)
    rw [Ver.w, this]; exact w
  refine .inr ⟨_, p, rfl, rfl, u, by simpa only [pk] using k, by simp only [pk], w', by rw [hd]; rfl, fun _ s => m.pr.calls (mem_append_right _
    (mem_flatMap.2 ⟨_, z, mem_flatMap.2 ⟨p, .head _, mem_flatMap.2 ⟨n, mn, s⟩⟩⟩)), mem_filterMap.2 ⟨_, g1, ?_⟩⟩
  have : (X.payE o vr (X.w o (X.row o t i b r)) (X.row o t i b r).A n p).box = X.box o (Pay.face o X vr n.psi p).2.2.1 n (Pay.face o X vr n.psi p).2.2.2 := by cases p <;> rfl
  rw [w', this]; exact opn_box L (by simpa only [lfp, pk] using k.nt) k.pos g2
theorem Mn.line (h : a ∈ ls) : a.r < b.As.length ∧ ∃ p, LnOk o P Hs X B D bc nfC au vr q ev.X (X.row o t i b a.r) a p := by
  obtain ⟨r, x, y, ex, z, k⟩ := (m.chk c L F).line a h
  obtain ⟨_, ⟨⟩, _⟩ | ⟨_, p, ⟨⟩, rfl, _, k⟩ := m.pay c L F ex z k
  exact ⟨m.len c L F ▸ (List.getElem?_eq_some_iff.1 ex).1, p, k⟩
/-- every output of a press that is no void has a line -/
theorem Mn.lined {n} (h : n ∈ q.acts false) (nv : isVoid o n = false) : ∃ a ∈ ls, a.nt = n := by
  obtain ⟨x, mx, h⟩ := acts_cell.1 h; obtain ⟨r, ex⟩ := getElem?_of_mem mx
  obtain ⟨_, y, l, z, s, k⟩ := (m.chk c L F).cell r x ex
  have h : n ∈ (outsOfCell x).filter (!isVoid o ·) := mem_filter.2 ⟨h, by simp [nv]⟩
  obtain ⟨e, _⟩ | ⟨a, _, rfl, _, e, _⟩ := m.pay c L F ex z k <;> rw [e] at h
  · cases h
  · exact ⟨a, s (.head _), (mem_singleton.1 h).symm⟩
theorem Mn.oOk {r} (l : r < b.As.length) : X.oOk o vr (X.row o t i b r) = true := by
  obtain ⟨_, _, _, _, _, k⟩ := (m.chk c L F).cell r _ (getElem?_eq_getElem (m.len c L F ▸ l))
  have := (k.wf L).2; rw [m.hd c L F] at this; exact beq_iff_eq.2 this
end
include c L
theorem lnk_inj {pk fp k psi v ht pk' fp' k' psi' v' ht'} (x : lnkC o X pk fp k psi v ht ⊆ D) (y : lnkC o X pk' fp' k' psi' v' ht' ⊆ D)
    (e : X.note o pk fp k psi v ht = X.note o pk' fp' k' psi' v' ht') : fp = fp' ∧ k = k' ∧ ht = ht' := by
  simp only [lnkC, append_subset, cons_subset] at x y
  have := (c.nc.args x.2.2.1 y.2.2.1 (c.two x.2.1 y.2.1 (congrArg Note.rcm e)).1).2
  simp only [sdIn, L.on, Bool.false_eq_true, ite_false, cons.injEq, true_and, and_true] at this
  have k := (c.nc.args x.2.2.2.1 y.2.2.2.1 this.1).2
  simp only [cons.injEq, true_and, and_true] at k
  exact ⟨this.2.1, k.1, this.2.2.2⟩
omit L in
theorem fp_inj {pk hr pk' hr'} (x : (tfp, [X.par, pk, hr]) ∈ D) (y : (tfp, [X.par, pk', hr']) ∈ D) (e : X.fp o pk hr = X.fp o pk' hr') : pk = pk' ∧ hr = hr' := by
  simpa using (c.nc.args x y e).2
omit c L in
theorem LnOk.cs {ρ R p} (k : LnOk o P Hs X B D bc nfC au vr q R ρ a p) : (tfp, [X.par, a.nt.pk, a.hr]) ∈ D ∧
    lnkC o X a.nt.pk (lfp o X a) a.ch a.nt.psi a.nt.v (X.ht o a.text) ⊆ D := by
  have := k.calls; simp only [payC, k.face, cons_append, cons_subset, append_subset] at this; exact ⟨this.1, this.2.1⟩
omit c L in
variable (o X) in
/-- Decaps errs on the coin of an opening of a's link -/
def ErrsAt (vr vr' : W) (j : Nat) (a : Line W) (psi : W) : Prop := let s := X.dk o (X.ik o vr') j; let m := X.coin o (X.ovk o vr) (lfp o X a) psi
  a.ch = X.chOf o (X.enc (X.ek s) m) ∧ Fails X s m
omit c L in
variable (o X) in
def Errs (vr vr' : W) (j : Nat) (a : Line W) : Prop := ∃ psi, let s := X.dk o (X.ik o vr') j; let m := X.coin o (X.ovk o vr) (lfp o X a) psi
  a.ch = X.chOf o (X.enc (X.ek s) m) ∧ Fails X s m
theorem LnOk.recv' {ρ R s k tx} (h : LnOk o P Hs X B D bc nfC au vr q R ρ a (.fat s k tx)) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) :
    lcr o X a j ρ.t ∈ X.fat o P au' vr' ρ ∨ ErrsAt o X vr vr' j a a.nt.psi := by
  simp only [shw, Option.ite_none_right_eq_some, Option.some.injEq] at sh
  obtain ⟨e1, e2⟩ := fp_inj c (sc (.head _)) h.cs.1 sh.2
  obtain ⟨f1, f2, f3, f4⟩ : s.pk = a.nt.pk ∧ X.hr o s = a.hr ∧ _ = a.ch ∧ tx = a.text := by simpa only [Pay.face, Prod.mk.injEq] using h.face
  obtain ⟨_, g2, g3, g4⟩ := h.ok.fat _ _ _ rfl
  have es : s = X.adr o P au' vr' j := by
    have := (c.nc.args (h.calls (by simp [payC])) (sc (.tail _ (.head _))) (f2.trans e2.symm)).2
    simp only [hrIn, cons.injEq, true_and] at this
    obtain ⟨u, v⟩ := append_inj this.2.2 (by simp [g2, adr, strOf, labs])
    obtain ⟨v, w⟩ := append_inj v (by simp [g3, adr, strOf, labs])
    have p : s.pk = (X.adr o P au' vr' j).pk := f1.trans e1.symm
    generalize X.adr o P au' vr' j = s' at *; cases s; cases s'; simp_all
  have sa : s.sa = X.sa o (X.ik o vr') j := by rw [es]; rfl
  have ek : s.ek = X.ek (X.dk o (X.ik o vr') j) := by rw [es]; rfl
  rw [f1, f2, ek] at f3
  refine (Decidable.em _).imp (fun g => ?_) fun g => ⟨f3.symm, g⟩
  obtain ⟨x, ex⟩ := length_eq_one_iff.1 (mask_len (o := o) (X := X) (r := 19) (ks := [X.ovk o vr, ρ.A]) (l := [a.ch]))
  obtain ⟨y, z, ey⟩ := length_eq_two.1 (mask_len (o := o) (X := X) (r := 20) (ks := [a.ch, ρ.A]) (l := [a.nt.pk, a.hr]))
  have e := h.e
  have l1 : s.es.getD k (zero o) = X.eK o (X.ik o vr') (X.lab o s.sa k) := by rw [es]; simp [adr, strOf, labs, g4]
  have l2 : s.ts.getD k (zero o) = X.xor (o.num j) (X.tP o (X.ik o vr') (X.lab o s.sa k)) := by rw [es]; simp [adr, strOf, labs, g4]
  simp only [payE, h.face, f1, ex, ey, l1, l2, sa, ek, cons_append, nil_append] at e
  have en := congrArg (·.n) e; have ed := congrArg (·.d) e; have ep := congrArg (·.part) e
  have lb : X.lab o (X.sa o (X.ik o vr') j) k ∈ X.labs o (X.sa o (X.ik o vr') j) := mem_map_of_mem (mem_range.2 g4)
  have g1 := g.1; have g2 := g.2; simp only [lfp] at g1 g2; simp only [e1, adr] at e2
  simp only [Ver.fat, ep, en, dOk, ed, L.xor, L.un j (by omega), Nat.mod_eq_of_lt sh.1, mask_mask L, g1, g2, f3, ← ey, getD_cons_zero, getD_cons_succ,
    e1, e2, beq_self_eq_true, Bool.or_true, contains_iff_mem.2 lb, Bool.and_self, ite_true]
  exact mem_map.2 ⟨_, h.opn, rfl⟩
theorem LnOk.recv {ρ R s k tx} (h : LnOk o P Hs X B D bc nfC au vr q R ρ a (.fat s k tx)) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) :
    lcr o X a j ρ.t ∈ X.fat o P au' vr' ρ ∨ Errs o X vr vr' j a := (h.recv' c L sh sc).imp_right (⟨_, ·⟩)
include F
/-- found, fat lines: any payer that ran Check; Base is not a premise -/
theorem found_fat (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) (h : a ∈ ls) (f : a.fat = true) (sh : X.shw o P au' vr' j = some (lfp o X a))
    (sc : shwC o P X au' vr' j ⊆ D) : .cr (lcr o X a j t) ∈ X.Rec o P Hs au' vr' (ch.take (t + 1)) ∨ Errs o X vr vr' j a := by
  obtain ⟨l, p, k⟩ := m.line c L F h; obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at' (m.shp c L F)
  cases p with
  | thin => rw [k.fat, k.e] at f; cases f
  | fat => exact (k.recv c L sh sc).imp_left fun g => s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ g))))
variable (G : H1 o P Hs X B D bc nfC Sg au vr)
include G
/-- a bundle that shows a nullifier under au is a press -/
theorem pressed {k : PK W} {n e} (h : At ch t i b) (ka : k.au = au) (x : mkC o k n ⊆ D) (y : nfC (k.mkk o P n) e ⊆ D) (s : Hs.Nf (val o) (k.mkk o P n) e ∈ fsts b) :
    ∃ q ev ls, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b :=
  let ⟨_, u, v⟩ := F.sig h x y s; let ⟨q, ev, ls, p, r, w⟩ := G _ (ka ▸ u); ⟨q, ev, ls, p, h, congrArg _ (v _ q p.run r w)⟩
variable (A : Base o B D bc ch rt)
include A
/-- a thin line has a parent line on its link, pressed and mined in the Lam blocks below -/
theorem Mn.parent (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) {ρ pk hr k y tx} (h : LnOk o P Hs X B D bc nfC au vr q ev.X ρ a (.thin pk hr k y tx)) :
    X.nOk o a.ch ρ = true ∧ ρ.e.part = [] ∧ ∃ t' < t, t ≤ t' + X.Lam ∧ ∃ q' ev' ls' i' b', Mn o P Hs X B D bc nfC ch au vr q' ev' ls' t' i' b' ∧
      ∃ a' ∈ ls', a'.nt.pk = a.nt.pk ∧ a'.hr = a.hr ∧ a'.ch = a.ch := by
  obtain ⟨rfl, rfl, rfl, _⟩ : pk = a.nt.pk ∧ hr = a.hr ∧ k = a.ch ∧ _ := by simpa only [Pay.face, Prod.mk.injEq] using h.face
  obtain ⟨t', s, e⟩ := h.ok.thin _ _ _ _ _ rfl
  have cs := h.calls; simp only [payC, cons_append, cons_subset, append_subset] at cs
  obtain ⟨u, lu, eu⟩ := A.bind m.at' m.pr.run (m.hd c L F) (m.chk c L F).lo (m.len c L F) (m.chk c L F).opn (append_subset.1 m.pr.calls).1
  obtain ⟨lt, i', b', a1, a2, a3⟩ := A.climb (eu ▸ s) cs.2.2.2
  obtain ⟨q', ev', ls', m'⟩ := pressed c L F G a1 rfl cs.2.2.1.1.2 cs.2.2.1.2 a3
  obtain ⟨a', ma, ea⟩ := m'.lined c L F (F.all a1 m'.pr.run (m'.hd c L F) (m'.chk c L F).lo (m'.len c L F) (append_subset.1 cs.2.2.1.1.1).1 a2)
    (by simp [isVoid, note, h.ok.pk])
  obtain ⟨_, p', k'⟩ := m'.line c L F ma
  obtain ⟨f1, f2, _⟩ := lnk_inj c L k'.cs.2 cs.2.2.1.1.1 (k'.ok.nt.symm.trans ea)
  exact ⟨by simp [nOk, h.e, payE], by rw [h.e]; rfl, t', by omega, F.life m.at' m.pr.run (m.hd c L F) e, q', ev', ls', i', b', m', a', ma,
    (fp_inj c k'.cs.1 h.cs.1 f1).1, (fp_inj c k'.cs.1 h.cs.1 f1).2, f2⟩
/-- found, payee lines; the error is at a pressed and mined opening of the link -/
theorem found' (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) (h : a ∈ ls) (sh : X.shw o P au' vr' j = some (lfp o X a))
    (sc : shwC o P X au' vr' j ⊆ D) : .cr (lcr o X a j t) ∈ X.Rec o P Hs au' vr' (ch.take (t + 1)) ∨ ∃ t' ≤ t, ∃ q' ev' ls' i' b',
      Mn o P Hs X B D bc nfC ch au vr q' ev' ls' t' i' b' ∧ ∃ a' ∈ ls', a'.fat = true ∧ lfp o X a' = lfp o X a ∧ a'.ch = a.ch ∧ ErrsAt o X vr vr' j a' a'.nt.psi := by
  induction t using Nat.strongRecOn generalizing q ev ls i b a with | _ t ih =>
  obtain ⟨l, p, k⟩ := m.line c L F h
  cases p with
  | fat =>
    obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at' (m.shp c L F)
    exact (k.recv' c L sh sc).imp (fun g => s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ g)))))
      fun g => ⟨t, Nat.le_refl _, _, _, _, _, _, m, a, h, by rw [k.fat, k.e]; rfl, rfl, rfl, g⟩
  | thin =>
    obtain ⟨n, _, t', lt, le, _, _, _, _, _, m', a', ma, e1, e2, e3⟩ := m.parent c L F G A k
    have e : lfp o X a' = lfp o X a := by rw [lfp, e1, e2]; rfl
    obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at' (m.shp c L F)
    refine (ih t' lt m' ma (e ▸ sh)).imp (fun g => ?_) fun ⟨u, lu, g⟩ => ⟨u, by omega, e ▸ e3 ▸ g⟩
    refine s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_right _ (mem_eraseDups.2 (mem_flatMap.2 ⟨(lcr o X a' j t', a.ch),
      mem_filter.2 ⟨mem_filterMap.2 ⟨_, mem_crs.2 (s.lo _ (Rec_le lt g)), by simp [lcr, row, lt, le, e3]⟩, n⟩, ?_⟩))))))
    simp only [lcr, e, e1]; exact mem_map.2 ⟨_, k.opn, rfl⟩
theorem found (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) (h : a ∈ ls) (sh : X.shw o P au' vr' j = some (lfp o X a))
    (sc : shwC o P X au' vr' j ⊆ D) : .cr (lcr o X a j t) ∈ X.Rec o P Hs au' vr' (ch.take (t + 1)) ∨ Errs o X vr vr' j a :=
  (found' c L F G A m h sh sc).imp_right fun ⟨_, _, _, _, _, _, _, _, a', _, _, u, v, g⟩ => ⟨a'.nt.psi, by rwa [ErrsAt, u, v] at g⟩
/-- the payer reads each of its lines back -/
theorem Mn.reads (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) (h : a ∈ ls) {S} (s : In o P Hs X au vr ch t i b S) :
    ⟨a.nt, a.hr, a.ch, a.text, t, i⟩ ∈ X.reads o vr (S a.r) (X.row o t i b a.r) := by
  induction t using Nat.strongRecOn generalizing q ev ls i b a S with | _ t ih =>
  obtain ⟨l, p, k⟩ := m.line c L F h
  refine mem_eraseDups.2 (mem_flatMap.2 ⟨(a.nt.pk, a.hr, a.ch), ?_, mem_map.2 ⟨_, k.opn, rfl⟩⟩)
  cases p with
  | fat =>
    generalize X.row o t i b a.r = ρ at k
    obtain ⟨x, ex⟩ := length_eq_one_iff.1 (mask_len (o := o) (X := X) (r := 19) (ks := [X.ovk o vr, ρ.A]) (l := [a.ch]))
    obtain ⟨y, z, ey⟩ := length_eq_two.1 (mask_len (o := o) (X := X) (r := 20) (ks := [a.ch, ρ.A]) (l := [a.nt.pk, a.hr]))
    have e := congrArg (·.part) k.e; have f := congrArg (·.1) k.face
    simp only [Pay.face] at f; simp only [payE, k.face, f, ex, ey, cons_append, nil_append] at e
    simp only [tries, e, ← ex, mask_mask L, getD_cons_zero, ← ey, getD_cons_succ, mem_singleton]
  | thin =>
    obtain ⟨n, e, t', lt, _, _, _, _, i', b', m', a', ma, e1, e2, e3⟩ := m.parent c L F G A k
    obtain ⟨S', s'⟩ := inside (P := P) (Hs := Hs) (au := au) (vr := vr) m'.at' (m'.shp c L F)
    have l' := (m'.line c L F ma).1
    simp only [tries, e]
    refine mem_map.2 ⟨⟨a'.nt, a'.hr, a'.ch, a'.text, t', i'⟩, mem_filter.2 ⟨mem_outs.2 (s.lo _ (Rec_le lt (s'.hi _ l' (s'.ev _ ?_)))), Bool.and_eq_true_iff.2 ⟨decide_eq_true lt, e3 ▸ n⟩⟩, by simp only [e1, e2, e3]⟩
    simp [Ver.evs, m'.oOk c L F l', Ver.own, own1, ih t' lt m' ma s']
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.found'
#print axioms LedgerRules.Safe.SeedWalletLaws.found_fat
