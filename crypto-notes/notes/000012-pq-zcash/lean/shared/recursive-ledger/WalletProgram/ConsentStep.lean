import WalletProgram.ConsentProgramSide
/-! CONSENT: one program step. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {g : Cfg N}
variable (Λ : Laws L S U G) {w : World L.prog} {e : HE L.prog} {h0 b b' : Host L g} {V V' : List E.I} {x co i hs sg c} {A : Arms N}
def Pays (x : GIn L) (i : Nat) : Prop := ∃ p a b c d f, x = .act i (.pay p a b c) d f
def QC (w : World L.prog) (A : Arms N) (x : GIn L) (t : Host L g) (V : List E.I) : Prop := ((∃ i, Pays x i) → ∀ p ∈ t.s.sig.pl, ∀ q ∈ t.s.sig.pl, nameOf p = nameOf q → p = q) →
  ∃ τ, Core w A w.now t V t.out τ (fun i => i ∈ A.map (·.1) ∧ (Pays x i → ∃ p ∈ t.s.sig.pl, p.2.1 = L.aid i)) (x = .drop ·) fun a => ∃ i, Pays x i ∧ a = L.aid i
theorem Al.pay (a : Al h0 nw b x i hs sg) {n} : Pays x n → ¬i.chain = true ∧ ((∀ o ∈ b.out, Dull o) ∨ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid n) := by
  rintro ⟨_, _, _, _, _, _, rfl⟩; cases a
  case lost => exact ⟨nofun, .inl ‹_›⟩
  case word => exact ⟨nofun, ‹_›⟩
  case doubt d => exact ⟨nofun, .inr fun p u => by obtain ⟨t, v, rfl⟩ := mem_map.1 u; exact d t v⟩
  case plain => have t := ‹(∀ _, _ ≠ _) ∧ _›; exact absurd rfl (t.2.1 _ _ _ _ _ _ _)
  simp_all
theorem Al.dr {j} (a : Al h0 nw b (.drop j) i hs sg) : ∃ r, i = .user (.drop r) := by cases a; exact ⟨_, rfl⟩; simp_all; have t := ‹(∀ _, _ ≠ _) ∧ _›; exact absurd rfl (t.1 _)
theorem Al.is {y} (a : Al h0 nw b x (.user (.issue y)) hs sg) : ∃ s j ag hd, x = .act b.id (.addr s j) ag hd ∧ b.out = [] := by cases a <;> simp_all
include Λ
theorem M.idb (m : M S U G w e b V) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {p} (u : p ∈ b.s.sig.pl) : p.2.1 = L.aid (idp L p) ∧ ∃ y a d f, w.acts[idp L p]? = some (.pay y a d f) := by
  obtain ⟨q, t, rfl⟩ := mem_map.1 u; cases z : b.s.core; simp [(m.nil z).2.1] at t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, x, -, -, y, -⟩ := ((m.inv.pend q t).2 _ (kv_mem z)).1; rw [idp, y, Λ.C.aid (ua _ _ x)]; exact ⟨rfl, _, _, _, _, x⟩
omit Λ in
theorem Al.ng (a : Al h0 nw b x i hs sg) (j) : ¬(i = .user (.go .plan j) ∨ i = .user (.go .press j)) := by rintro (rfl | rfl) <;> cases a <;> simp_all
theorem Al.wd (a : Al h0 nw b x (.user u) hs sg) (t : (∃ y, u = .pay y) ∨ ∃ j, u = .go .redo j) : ∃ n, Pays x n ∧ ((∀ o ∈ b.out, Dull o) ∨ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid n) ∧
    (∀ y, u = .pay y → E.aid y = L.aid n) ∧ ∀ j, u = .go .redo j → ∃ q ∈ b.s.pend, q.aid = L.aid n ∧ q.rid = j := by
  cases a
  case word =>
    have z := ‹_ = User.pay _ ∨ _›; refine ⟨_, ⟨_, _, _, _, _, _, rfl⟩, ‹_›, ?_⟩
    rcases z with rfl | ⟨q, z, y, rfl⟩; exact ⟨fun _ v => by cases v; exact (Λ.P.aid (.act ‹_›)).1, nofun⟩; exact ⟨nofun, fun _ v => by cases v; exact ⟨q, z, y, rfl⟩⟩
  all_goals rcases t with ⟨_, t⟩ | ⟨_, t⟩ <;> simp_all
attribute [local irreducible] step wk user TU World.asked
set_option maxHeartbeats 400000 in
theorem core_run (sa : ∀ p x, E.aid (E.same p x) = E.aid x) (cx : Cx U G w e h0 x co) (hA : ∀ n a ag hd, x = .act n a ag hd → (∀ s, a ≠ .serv s) → n ∈ A.map (·.1) ∧ ∀ r ∈ A, r.1 = n → r.2.1 = none ∧ r.2.2.2 = [])
    (m : M S U G w e b V) (f : ∀ y ∈ b.out, Fact U G w e x b y) (q : QC w A x b V) (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (m' : M S U G w e b' V') : QC w A x b' V' := fun ni => by
  have pl : (wk c b.s).sig.pl = b.s.sig.pl := wk_pl.1; have pm {z} (v : z ∈ (wk c b.s).pend) : z.id ∈ b.s.sig.pl := pl ▸ (mem_map_of_mem v : z.id ∈ (wk c b.s).sig.pl)
  have fn := m'.inv.sig.fn; have un {n} : Pays x n → L.unaid (L.aid n) = n := fun ⟨_, _, _, _, _, _, z⟩ => Λ.C.aid (cx.ua _ _ (cx.act z))
  have sub : (∃ n, Pays x n) → b.s.sig.pl ⊆ b'.s.sig.pl := fun ⟨_, z⟩ p u => by
    obtain ⟨y, t, rfl⟩ := mem_map.1 (pl ▸ u); exact μ.sig ▸ (μ.st.keeps (fun n => by simp [(μ.nil m n).2] at t) y t).resolve_right ((a.pay z).1 ·.1)
  obtain ⟨τ, k⟩ := q fun z p u y v => ni z p (sub z u) y (sub z v)
  have old {p} (t : Act (wk c b.s).sig (if slept c b.s then [] else V) p) := k.act (by have := t.2.2; split at this; cases this; exact μ.now ▸ Nat.le_of_not_lt fun y => ‹¬slept c b.s› (.inr y)) p
    ⟨pl ▸ t.1, wk_pl.2 ▸ t.2.1, by have := t.2.2; split at this; cases this; exact this⟩
  have np : ∀ p ∈ b.s.sig.pl, w.asked (idp L p) (txp L p) = true := fun p u => (k.ask p u).resolve_right fun ⟨⟨n, z, y⟩, _, _, o, _⟩ => (a.pay z).2.elim (· _ o) (· p u y)
  obtain ⟨-, sm, l, eo, gn, pr⟩ := μ.em; obtain ⟨_, _, _, eq⟩ := μ.eq; obtain ⟨l', e', s1, s2⟩ := emits_asks (step c b.s i).2 { b with s := (step c b.s i).1 }; rw [← eq] at e'; cases append_cancel_left (eo.symm.trans e'); clear eq
  have tr := step_tri (c := c) (s := b.s) i; have t0 : (wk c b.s).tried = b.s.tried := by unfold wk; split <;> rfl
  have ap := (m.cd.wk (c := c)).apart; have eo : b'.out = b.out ++ l := eo
  have says {y n co t} (u : Out.planned y n co t ∈ (step c b.s i).2) : ∃ v, i = .user v ∧ ((∃ y, v = .pay y) ∨ ∃ j, v = .go .redo j) := by
    rcases ((μ.st.outs _ u).resolve_left id).2.1 with ⟨_, rfl, -⟩ | ⟨_, -, rfl, -⟩; exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩; exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩
  have emp {n p j} (z : Pays x n) (d : (∀ o ∈ b.out, Dull o) ∨ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid n) (u : p ∈ b'.s.sig.pl) (v : p.2.1 = L.aid n) : ¬((∃ r ∈ A, r.1 = idp L p ∧ j ∈ r.2.2.2) ∨ (p.1, j) ∈ prG b.out) := by
    rintro (⟨r, r1, r2, r3⟩ | t)
    · rw [idp, v, un z] at r2; obtain ⟨_, _, _, _, _, _, z⟩ := z; rw [((hA _ _ _ _ z nofun).2 r r1 r2).2] at r3; cases r3
    · obtain ⟨_, _, _, t⟩ := mem_prG.1 t; rcases d with d | d; exact d _ t; have := f _ t; generalize hj : p.1 = j at this
      cases this; contradiction; contradiction; rename_i y _ _ _ _ s _ _; cases fn _ u _ (sub ⟨_, z⟩ s) hj; exact d _ s v
  have pa {y n co t} (u : Out.planned y n co t ∈ (step c b.s i).2) (ut : t.id ∈ b'.s.sig.pl) : ∃ n, Pays x n ∧ ((∀ o ∈ b.out, Dull o) ∨ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid n) ∧ t.aid = L.aid n := by
    obtain ⟨_, rfl, z⟩ := says u; obtain ⟨n, n1, n2, n3, n4⟩ := a.wd Λ z; clear z; refine ⟨n, n1, n2, ?_⟩; obtain ⟨-, sy, -, k0, op, pn⟩ := (μ.st.outs _ u).resolve_left id; obtain ⟨_, -, -, ai, -⟩ := plan_spec (TU_truth Λ) op.1 pn
    have j := wk_inv (c := c) m.inv; have bl (z) (v : z ∈ (wk c b.s).pend) : Blt S U w k0.k z.id := ((j.pend z v).2 _ op.2.1).1; rw [ai]
    rcases sy with ⟨_, ⟨⟩, rfl | ⟨z, v, r, rfl⟩⟩ | ⟨z, v, ⟨⟩, -, r⟩; exact n3 _ rfl
    · exact (sa ..).trans (n3 _ rfl)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, o2, o3, o4, -⟩ := bl z v; obtain ⟨y, y1, y2, y3⟩ := n4 _ rfl
      exact (Λ.P.aid (.redo o2 o3 r)).1.trans (o4.symm.trans ((congrArg (·.2.1) (m.inv.sig.fn _ (pm v) _ (mem_map_of_mem y1) y3.symm)).trans y2))
  have nw {p j} (u : p ∈ b'.s.sig.pl) (t : (∃ r ∈ A, r.1 = idp L p ∧ j ∈ r.2.2.2) ∨ (p.1, j) ∈ prG b.out) : ¬Wd (wk c b.s) i p.1 := by
    rintro (⟨y, z, z1, rfl, z2, z3⟩ | rfl | rfl); rotate_left; exact (a.ng _ (.inl rfl)).elim; exact (a.ng _ (.inr rfl)).elim
    obtain ⟨n, n1, n2, n3, -⟩ := a.wd Λ (.inl ⟨_, rfl⟩); exact emp n1 n2 u ((congrArg (·.2.1) (fn _ u _ (sub ⟨_, n1⟩ (pm z1)) z2.symm)).trans (z3.trans (n3 _ rfl))) t
  obtain ⟨τ', h1, h2, h3⟩ : ∃ τ' : Nat → E.I × N.I, ((∀ y ∈ b.out, Dull y) ∨ ∀ n, (Pays x n → ∃ p ∈ b.s.sig.pl, p.2.1 = L.aid n) → τ' n = τ n) ∧ (∀ r ∈ A, ∀ y ∈ r.2.1, y = (τ' r.1).2) ∧
      ∀ p, Act b'.s.sig V' p → x = .drop (idp L p) ∨ idp L p ∈ A.map (·.1) ∧ τ' (idp L p) = (p.1, txp L p) ∧ ∀ j, (∃ r ∈ A, r.1 = idp L p ∧ j ∈ r.2.2.2) ∨ (p.1, j) ∈ prG b.out → (p.1, j) ∈ b.s.tried := by
    have ac {p} (t : Act b'.s.sig V' p) := μ.st.act (fun n => (μ.nil m n).1) (μ.sig ▸ t)
    rcases μ.st.word with ⟨z, -⟩ | ⟨-, z⟩ | ⟨t, z, y, ut, -⟩
    · exact ⟨τ, .inr fun _ _ => rfl, k.a1, fun p u => (ac u).elim (old ·.2.1) fun ⟨_, v, _⟩ => absurd (v.symm.trans z) (cons_ne_self _ _)⟩
    · exact ⟨τ, .inr fun _ _ => rfl, k.a1, fun p u => by have := u.2.2; simp [z] at this⟩
    rw [← μ.sig] at ut
    have wd (t : E.Q) (ut : t.id ∈ b'.s.sig.pl) (y : t ∈ (wk c b.s).pend ∧ ((i = .user (.go .plan t.rid) ∨ i = .user (.go .press t.rid)) ∨ ∃ x, i = .user (.pay x) ∧ t.aid = E.aid x) ∨ ∃ x ins, .planned x ins c.co t ∈ (step c b.s i).2) :
        ∃ n, Pays x n ∧ ((∀ o ∈ b.out, Dull o) ∨ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid n) ∧ t.aid = L.aid n := by
      rcases y with ⟨-, (rfl | rfl) | ⟨_, rfl, y'⟩⟩ | ⟨_, _, y⟩; exact (a.ng _ (.inl rfl)).elim; exact (a.ng _ (.inr rfl)).elim; rotate_left; exact pa y ut
      obtain ⟨n, n1, n2, n3, -⟩ := a.wd Λ (.inl ⟨_, rfl⟩); exact ⟨n, n1, n2, y'.trans (n3 _ rfl)⟩
    obtain ⟨n, n1, n2, n3⟩ := wd t ut y; have ⟨_, _, _, _, _, _, xe⟩ := n1; have ha := hA _ _ _ _ xe nofun
    refine ⟨fun j => if j = n then (t.rid, txp L t.id) else τ j, n2.imp_right fun d j v => if_neg fun s : j = n => let ⟨p, u, v⟩ := v (s ▸ n1); d p u (s ▸ v), fun r u y v => ?_, fun p u => ?_⟩
    · dsimp only; rw [if_neg fun s => by rw [(ha.2 r u s).1] at v; cases v]; exact k.a1 r u y v
    rcases ac u with ⟨v, -⟩ | ⟨t', v, ut', -, s⟩; exact absurd (z.symm.trans v) (cons_ne_self _ _)
    have et := ni ⟨_, n1⟩ _ (μ.sig ▸ ut') _ ut (head_eq_of_cons_eq (v.symm.trans z)); rcases s with s | ⟨s, s'⟩
    · cases (ni ⟨_, n1⟩ _ u.1 _ (μ.sig ▸ ut') s).trans et; have : idp L t.id = n := (congrArg _ n3).trans (un n1)
      exact .inr ⟨this ▸ ha.1, if_pos this, fun j y => absurd y (emp n1 n2 ut n3)⟩
    · dsimp only; rw [if_neg fun y : idp L p = n => s' ((m'.idb Λ cx.ua u.1).1.trans (y ▸ ((congrArg (·.2.1) et).trans n3).symm))]; exact old s
  have nd {o} (u : o ∈ (step c b.s i).2) (n : ∀ t, o ≠ .timer t) (j) : x ≠ .drop j := fun z => by
    subst z; obtain ⟨_, rfl⟩ := a.dr; obtain ⟨_, t⟩ := drop_pend.1 o u; exact n _ t
  have ak : ∀ p ∈ b'.s.sig.pl, w.asked (idp L p) (txp L p) = true ∨ ∃ y n t, .planned y n c.co t ∈ (step c b.s i).2 ∧ p = t.id ∧ ∃ j y z, .press j t.rid y z ∈ (step c b.s i).2 := fun p u => by
    cases z : (wk c b.s).core; rotate_left; exact (μ.st.news (by simp [z]) p (μ.sig ▸ u)).imp_left fun v => np p (pl ▸ v)
    cases y : (step c b.s i).1.core; (have := (m'.nil (kv_none.1 (μ.sig ▸ kv_none.2 y))).2.1; simp [State.sig, this] at u)
    obtain ⟨-, v, -, -, r⟩ := μ.st.boot z _ y; rw [μ.sig, State.sig, v, shut_id, show (wk c b.s).load = _ from (congrArg Sig.load μ.wk.1 :).trans (m.nil (kv_none.1 (μ.kv ▸ kv_none.2 z))).2.2] at u
    cases d : L.load g b.fs _ <;> rw [d] at u; cases u; obtain ⟨-, t, t1, -, t2, -⟩ := load_ok Λ m.fs (cx.ci.sfx _ cx.ci.best [] nil_suffix) r _ d
    obtain ⟨s, u', rfl⟩ := mem_map.1 u; exact .inl (k.fs t t1 s (t2 ▸ u'))
  have ak' {o p} (u : o ∈ (step c b.s i).2) (n : ¬o.nj) (v : p ∈ b'.s.sig.pl) : w.asked (idp L p) (txp L p) = true := (ak p v).resolve_right fun ⟨_, _, _, t, _⟩ => by
    obtain ⟨_, rfl, z⟩ := says t; exact (word_out z).elim (· _ ((step_out t).resolve_right nofun)) fun y => n (y _ ((step_out u).resolve_right fun ⟨_, s⟩ => n (s ▸ trivial)))
  have ps {j r y z} (u : .press j r y z ∈ (step c b.s i).2) : ∃ p, p.1 = r ∧ Act b'.s.sig V' p ∧ L.about y = txp L p ∧ ¬((∃ r ∈ A, r.1 = idp L p ∧ j ∈ r.2.2.2) ∨ (p.1, j) ∈ prG b.out) := by
    obtain ⟨k0, t, d, rd, op, hq, rfl, ns, at', -, -, -, rfl⟩ := (μ.st.outs _ u).resolve_right id
    have ac : Act b'.s.sig V' t.id := μ.sig ▸ ⟨hq.1.1, ns ▸ hq.1.2, (heard (Tk_truth (TU_truth Λ) _) op.1 at').1⟩
    exact ⟨_, rfl, ac, (Λ.P.about ..).1, fun v => (tr.new _ (mem_prs.2 ⟨_, _, u⟩)).2.elim (· (t0 ▸ ((h3 _ ac).resolve_left (nd u nofun _)).2.2 _ v)) (nw ac.1 v)⟩
  have it {o p} (u : o ∈ (step c b.s i).2) (n : ∀ t, o ≠ .timer t) (ac : Act b'.s.sig V' p) : (idp L p ∈ A.map (·.1) ∧ (Pays x (idp L p) → ∃ y ∈ b'.s.sig.pl, y.2.1 = L.aid (idp L p))) ∧ τ' (idp L p) = (p.1, txp L p) :=
    have := (h3 _ ac).resolve_left (nd u n _); ⟨⟨this.1, fun _ => ⟨p, ac.1, (m'.idb Λ cx.ua ac.1).1⟩⟩, this.2.1⟩
  refine ⟨τ', sm.rest.1 ▸ k.fs, fun p u => (ak p u).imp_right fun v => ?_, h2, fun _ p u => (h3 p u).imp_right (.imp_right (.imp_right fun v j y => ?_)), fun y u => (mem_append.1 (eo ▸ u)).elim (fun u => ?_) fun u => ?_, ?_, ?_⟩
  · obtain ⟨_, _, t, t1, rfl, j, y, z, t3⟩ := v; obtain ⟨n, n1, -, n3⟩ := pa t1 u; obtain ⟨p, p1, p2, p3, -⟩ := ps t3; cases fn _ p2.1 _ u p1; exact ⟨⟨n, n1, n3⟩, j, y, eo ▸ mem_append_right _ (pr j y z t.id (μ.sig ▸ u) t3), p3⟩
  · rw [sm.tr.1]; rw [eo, prG, filterMap_append, mem_append, ← or_assoc] at y; rcases y with y | y; rotate_left; exact (tr.new _ (s1.subset y)).1
    refine (tr.keep _ (t0 ▸ v j y)).resolve_right (·.elim (nw u.1 y) (· ?_)); obtain ⟨t, s, rfl⟩ := mem_map.1 (μ.sig ▸ u.1); exact mem_map_of_mem s
  · exact h1.elim (fun d => (dull_n d).2.2 y u) fun d => (k.item y u).mono (.refl w) (fun n v => ⟨⟨v.1, fun z => let ⟨p, s, t⟩ := v.2 z; ⟨p, sub ⟨_, z⟩ s, t⟩⟩, d n v.2⟩) fun _ _ _ _ _ => id
  · obtain ⟨o, mo, gn⟩ := gn y u
    cases gn with
    | dull d => exact (dull_n (one d)).2.2 y mem_cons_self
    | press v => obtain ⟨p, p1, p2, p3, p4⟩ := ps mo; cases fn _ p2.1 _ v p1; exact ⟨(it mo nofun p2).1, p3 ▸ (it mo nofun p2).2, (m'.idb Λ cx.ua v).2, fun r s t y => p4 (.inl ⟨r, s, t, y⟩)⟩
    | pack =>
      obtain ⟨_, _, _, _, -, -, ac, is, -, -, -, -, -, -, _, _, _, _, _, -, pv, -⟩ := pack_spec (TU_truth Λ) ((μ.st.outs _ mo).resolve_right id); rw [← μ.sig] at ac
      exact ⟨_, (it mo nofun ac).1, by rw [(it mo nofun ac).2]; exact ⟨(Λ.P.form pv is).symm, ak' mo id ac.1⟩⟩
    | job ac v =>
      obtain ⟨n, _, _, _, v1, v2⟩ := m'.via _ (look v); refine ⟨_, (it mo nofun ac).1, ?_⟩; rw [(it mo nofun ac).2]
      exact ⟨rfl, ak' mo id ac.1, _, _, _, by rw [idp, show _ = L.aid n from v2, Λ.C.aid (cx.ua _ _ v1)]; exact v1⟩
    | shw =>
      obtain ⟨-, -, _, _, rfl, -⟩ := (μ.st.outs _ mo).resolve_left id; obtain ⟨_, _, _, _, rfl, -⟩ := a.is
      rw [show b'.id = b.id from sm.rest.2.2.1]; have ha := hA _ _ _ _ rfl nofun; exact ⟨⟨ha.1, nofun⟩, ⟨_, _, cx.act rfl⟩, fun r s t => (ha.2 r s t).2 ▸ nofun⟩
    | _ => trivial
  · rw [eo, prG, filterMap_append]; refine nodup_append.2 ⟨k.nd.1, (tr.nd ap).sublist s1, fun y u _ v z => ?_⟩; subst z
    obtain ⟨_, _, v⟩ := mem_prs.1 (s1.subset v); obtain ⟨p, p1, -, -, p4⟩ := ps v; exact p4 (.inr (p1 ▸ u))
  · rw [eo, shG, filterMap_append, length_append]; unfold shG at s2; rcases tr.sh with z | ⟨⟨_, rfl⟩, z⟩; rw [z] at s2; rw [sublist_nil.1 s2]; exact k.nd.2
    obtain ⟨_, _, _, _, -, y⟩ := a.is; rw [z ap] at s2; rw [y]; exact (Nat.zero_add _).symm ▸ s2.length_le
end LedgerRules.ConsentProgram
