import Proofs.CheckGives
import Proofs.Found
import Proofs.UnblockedKeysDated
/-! Seen, Boots, Keyed. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenSeen
variable {Q : Kem} {c : Cfg} {E : Env} {L : List Ev} {N r Bk P} {g : Page} {a : Ask} {z : Shown × Screen} {y ks n cs u es key}
theorem pair_or {x w} (hx : .call x ∈ L) (hy : .call w ∈ L) (e : E.H x = E.H w) : Pair E L ∨ x = w :=
  (Classical.em (x = w)).symm.imp_left fun n => ⟨x, hx, .inr ⟨w, hy, n, e⟩⟩
theorem all3 {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} : ∀ {l m k}, All2 R l m → All2 S l k → All2 (fun x b => R x.1 x.2 ∧ S x.1 b) (l.zip m) k
  | _, _, _, .nil, .nil => .nil | _, _, _, .cons a b, .cons d e => .cons ⟨a, d⟩ (all3 b e)
theorem zip3 {α β γ δ : Type} {R : α → β → Prop} {S : α → γ → Prop} {f : α × β → δ} : ∀ {l m k}, All2 R l m → All2 S l k →
    ∀ v ∈ (((l.zip m).map f).zip k).zip l, ∃ e, (v.2, e) ∈ l.zip m ∧ R v.2 e ∧ S v.2 v.1.2 ∧ f (v.2, e) = v.1.1
  | _, _, _, .nil, .nil, _, h => nomatch h
  | _, _, _, .cons a b, .cons d e, v, h => (List.mem_cons.mp h).elim (fun h => h ▸ ⟨_, List.mem_cons_self, a, d, rfl⟩) fun h =>
    (zip3 b e v h).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
theorem fee (X : Ctx c E (· ∈ L) N r Bk P) (K : Kept c E r P) (H : Ck Q c E (· ∈ L) a z y ks n cs u es key) (hp : z.1 ∈ r.shown) (hg : g ∈ P) (e : a.x = g.b.eff) :
    (∃ i ∈ a.items, i.role = .fee ∧ i.o.at g.t = g.cap) ∧ ((g.made c).tail.map (·.1)).Perm ((a.items.filter (·.role = .out)).map (·.o.at g.t)) ∧
    z.2.away = g.fm + g.b.eff.vb - ((g.b.eff.outs.map (·.2)).sum : Nat) + amts g.b.eff.ins := by
  obtain ⟨_, f2, f3, f4, _⟩ := press_flds H.press
  obtain ⟨_, w2, w3, w4⟩ := K.whole _ hp g hg f2 (f4.trans e)
  have R := AuthorityProofs.pr X hp
  have al := R.all
  rw [List.map_map] at w2 w3
  rw [f3] at w2 w3 w4 al
  obtain ⟨i, h1, h2⟩ := List.map_eq_singleton_iff.mp w3
  obtain ⟨m1, m2⟩ := List.mem_filter.mp (h1 ▸ List.mem_cons_self : i ∈ _)
  replace m2 := of_decide_eq_true m2
  obtain ⟨w, b1, b2, _⟩ := al.left i m1
  have b3 := b2.has X.good (X.pf hg)
  have b4 := R.sub b1
  rw [if_pos m2] at b3
  simp only [f4, e, Eff.links, (X.all hg).2, ite_true, List.mem_cons, List.mem_map] at b4
  refine ⟨⟨i, m1, m2, h2⟩, w2, ?_⟩
  rcases b4 with rfl | ⟨_, _, rfl⟩
  · rw [H.away, e, ← w4, show a.items.filter _ = [i] from h1, (b3 rfl).2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · cases b2.kind.mpr m2
theorem tells (X : Ctx c E (· ∈ L) N r Bk P) (K : Kept c E r P) (H : Ck Q c E (· ∈ L) a z y ks n cs u es key) (hp : z.1 ∈ r.shown) {b} (hb : b ∈ r.ch.all)
    (e : a.x = b.2.eff) (d : b.1 ≤ n) : z.2.Tells E b := by
  obtain ⟨_, _, f3, f4, _⟩ := press_flds H.press
  refine ⟨e ▸ H.tx.1, e ▸ H.clear.1.symm, ?_, ?_⟩
  · have := (X.dated b hb).2; rw [H.till, e]; split <;> omega
  cases on : b.2.eff.on
  · have off : z.1.eff.on = false := by rw [f4, e, on]
    have h1 := ((K.seen _ hp).2 off).2
    have h2 := (AuthorityProofs.pr X hp).off off
    have h3 := (AuthorityProofs.pr X hp).pick off
    obtain ⟨t, id, ht, ho⟩ := X.txok b hb
    obtain ⟨f0, _, _, _, f1, _⟩ := tx_facts ho
    rw [ht] at f0 f1
    have := (txid_wf f0).2.1 ((txid_wf f0).2.2.2.2 on).1
    have := f1 on
    rw [f3] at h1 h2 h3; rw [f4] at h1 h3
    rw [H.away, h1, show a.x.pick a.ins = _ from h3, Body.surplus, e]; omega
  · obtain ⟨g, hg, rfl⟩ := X.page (List.mem_filter.mpr ⟨hb, on⟩)
    have := (X.pf hg).fm.1
    rw [(fee X K H hp hg e).2.2, Body.surplus]; dsimp only; omega
theorem worth_perm {l m : List (Note × Nat)} (h : l.Perm m) : worth l = worth m := congrArg Int.ofNat (h.map _).sum_nat
theorem pays (X : Ctx c E (· ∈ L) N r Bk P) (K : Kept c E r P) (H : Ck Q c E (· ∈ L) a z y ks n cs u es key) (hp : z.1 ∈ r.shown) (hg : g ∈ P) (e : a.x = g.b.eff) :
    z.2.Pays Q c E L y.2 a.l g := by
  obtain ⟨⟨f, f1, f2, f3⟩, w2, aw⟩ := fee X K H hp hg e
  have F := X.pf hg
  obtain ⟨es', n0, n1, b1, b2, b3, b4, b5, b6, b7⟩ := ScanRecords.built_open (H.built (e ▸ (X.all hg).2))
  cases ((b1.flip.comp H.hes.flip).imp fun _ _ ⟨_, p, q⟩ => p.fn q).eq
  have pm := H.perm.map (·.at g.t)
  have adr : ∀ i ∈ a.items, i.role ≠ .spend → i.own ≠ none → ∃ j : W, ∃ q ∈ (y.2.addr j).run E, 2 ^ 128 ≤ j.toNat ∧ q.2.2 = i.o.pk ∧ (y.2.addr j).log E ⊆ L :=
    fun i hi ro ow => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp ow
    obtain ⟨_, _, k, _⟩ := (press_links H.press).left i hi
    obtain ⟨_, _, k, _⟩ := AuthorityProofs.link_open k
    obtain ⟨_, _, ⟨q, k1, k2, _⟩, _⟩ := k.left j (Option.mem_toList.mpr hj)
    have := (H.range i hi).2.resolve_left ro
    rw [hj] at this
    exact ⟨j, q, k1.1, of_decide_eq_true this, k2, k1.2⟩
  rw [e] at b1 b2 b3 b4 b5
  have own := fun {o} => ScanRecords.own_has (Q := Q) X hg b2 b3 b4 (by rw [← (b7 f f1).1 f2]; exact f3) (o := o)
  let kp := ((a.items.filter (·.role = .out)).filter (·.own ≠ none)).map (·.o.at g.t)
  have p1 : ((g.made c).tail.map (·.1)).Perm (kp ++ (a.l.zip es).map fun v => ⟨v.1.pk, v.1.v, g.t, v.2.2⟩) := by
    rw [List.map_map, List.map_map] at pm
    refine w2.trans (((List.filter_append_perm (·.own ≠ none) _).symm.map _).trans ?_)
    rw [List.map_append]
    refine .append_left _ (.trans (.of_eq ?_) pm)
    rw [List.filter_filter]; congr 2; funext i; by_cases h : i.own = none <;> simp [h]
  have p2 : (g.made c).Perm ((g.chg :: kp).map (·, c.ep g.ht) ++ (a.l.zip es).map fun v => (⟨v.1.pk, v.1.v, g.t, v.2.2⟩, c.ep g.ht)) := by
    have := (p1.cons g.chg).map (·, c.ep g.ht)
    simpa [Page.made, Function.comp_def] using this
  have kk : ∀ o ∈ kp, (o.v = 0 ∨ n0.at g.t = o) ∧ ∃ i ∈ a.items, i.role ≠ .spend ∧ i.own ≠ none ∧ o.pk = i.o.pk := fun o ho => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    exact ⟨((b7 i hi.1.1).2 hi.1.2).imp_right fun h => by rw [← h.resolve_right fun h => hi.2 h.1]; rfl, i, hi.1.1, by rw [hi.1.2]; nofun, hi.2, rfl⟩
  have A3 := all3 b1 H.paid
  refine ⟨H.avk.1, _, _, p2, ?_, ?_, ?_, by rw [List.length_map, List.length_zip, ← b1.len, Nat.min_self], fun o ho => ?_, fun ⟨⟨_, _⟩, v⟩ hv => ?_⟩
  · have : (kp.filter (0 < ·.v)).length ≤ 1 := AuthorityProofs.le_one <| (((List.nodup_append.mp (p1.nodup_iff.mp (AuthorityProofs.out_nodup X hg))).1).sublist List.filter_sublist).imp_of_mem
      fun {o o'} h h' n => by
        simp only [List.mem_filter, decide_eq_true_eq] at h h'
        exact n (((kk o h.1).1.resolve_left (by omega)).symm.trans ((kk o' h'.1).1.resolve_left (by omega)))
    rw [List.filter_map, List.length_map, List.filter_cons]
    split
    · exact Nat.succ_le_succ this
    · exact Nat.le_succ_of_le this
  · rw [List.map_map]; exact All2.map_eq.mp (A3.imp fun _ _ ⟨_, _, _, h⟩ => h ▸ rfl)
  · have := F.bal; have := F.fm.1; have := worth_perm p2
    rw [worth_append] at this; rw [aw, H.clear.1, e]; omega
  · obtain ⟨o, h, rfl⟩ := List.mem_map.mp ho
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.inr (own List.mem_cons_self (.inl rfl)), by rw [F.pk, ← f3]; exact adr f f1 (by rw [f2]; nofun) ((H.range f f1).1 f2)⟩
    · obtain ⟨k, i, k1, k2, k3, k4⟩ := kk o h
      exact ⟨k.imp_right fun k => own (List.mem_cons_of_mem _ (p1.symm.subset (List.mem_append_left _ h))) (.inr k), k4 ▸ adr i k1 k2 k3⟩
  obtain ⟨en, m, d1, ⟨fp, d2, d3⟩, d0⟩ := zip3 b1 H.paid _ hv
  dsimp only at m d0 d1 d2 d3
  subst d0 d3
  have m2 := b5 (List.mem_map_of_mem (List.of_mem_zip m).2)
  have d := d1
  simp only [Payee.entry, ok_bind, ok_pure] at d
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d4, d5⟩ := d
  refine ⟨by subst d5; exact d4.spelled, fun b j k hk => ?_⟩
  intro _ ek
  replace hk := ok_self hk
  generalize (page Q b j).log E = M at hk ⊢
  simp only [page, PrimeDesign.F, ok_bind, ok_pure, ok_need, ok_h] at hk d2
  obtain ⟨_, ⟨_, rfl⟩, k, g1, q, g2, _, g3, _, g4, rfl⟩ := hk
  refine (pair_or (List.mem_append_right _ g4.1) (List.mem_append_left _ d2.1) (g4.2.trans (ek.trans d2.2.symm))).imp_right fun s => ?_
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at s
  obtain ⟨rfl, s1, s2⟩ := s
  obtain ⟨k1, k2⟩ := k
  cases s2
  exact ⟨s1.symm, ScanRecords.line_has F d1 m2 g3.2 (p2.symm.subset (List.mem_append_right _ (List.mem_map_of_mem m))) rfl g3.1 g2.1 s1 g1.1⟩
/-- The coin named is used wherever the txid is mined. -/
theorem coin (X : Ctx c E (· ∈ L) N r Bk P) (H : Ck Q c E (· ∈ L) a z y ks n cs u es key) (hp : z.1 ∈ r.shown) {b} (hb : b ∈ r.ch.all)
    (e : b.2.eff.txid.run E = some z.2.tx) : (∃ i ∈ b.2.eff.ins.map (·.id), [0, i] = u) ∨ b.2.eff.on ∧ ∃ o cm, o.v ≤ MAX ∧ Ok E (· ∈ L) o.cm cm ∧ [1, cm] = u ∧
      ∀ g ∈ P, g.b = b.2 → o ∈ g.spent.map (·.1) := by
  obtain ⟨_, _, f3, f4, _⟩ := press_flds H.press
  obtain ⟨t, ht⟩ := X.txid hb
  cases ht.1.symm.trans e
  obtain ⟨e1, e2⟩ := txid_inj X.good H.tx ht
  have R := AuthorityProofs.pr X hp
  rcases List.mem_append.mp (List.mem_of_getElem? H.coin) with h | h
  · obtain ⟨i, hi, ⟨cm, h1, h2⟩, _⟩ := H.cms.right u h
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨w, hw, k, _⟩ := R.all.left i (f3 ▸ hi.1)
    have l : w ∈ b.2.eff.links := (show a.x.links = b.2.eff.links from (congrArg Eff.links e1 :)) ▸ f4 ▸ R.sub hw
    refine .inr ⟨by cases on : b.2.eff.on <;> simp [Eff.links, on] at l ⊢, i.o, cm, k.v, h1, h2, fun g hg e => ?_⟩
    obtain ⟨v, h2, _, h3, h4⟩ := k.line X hg (e ▸ l) (by rw [hi.2]; nofun)
    exact List.mem_map.mpr ⟨_, mem_spent.mpr ⟨v, (List.of_mem_zip h2).2, by simp [h3, hi.2], rfl⟩, by rw [h4, hi.2]; rfl⟩
  · obtain ⟨i, hi, h⟩ := List.mem_map.mp h
    exact .inl ⟨i, e2 ▸ f4 ▸ R.ids (f3 ▸ hi), h⟩
theorem single (G : Good E (· ∈ L)) (H : Ck Q c E (· ∈ L) a z y ks n cs u es key) (e : y.2 = y.1.acct) : z.2.index ≠ none := by
  have h := H.load
  rw [H.index, Dev.index]
  cases o : a.d.copy
  · nofun
  simp only [load, o, PrimeDesign.F, ok_bind, ok_pure, ok_need, ok_h] at h
  obtain ⟨_, _, _, h1, _, _, _, _, _, _, _, h2, rfl⟩ := h
  cases (congrArg Acct.vr e :)
  exact absurd (List.cons.inj (List.cons.inj (G.hs h1 h2).2).2).1 (by decide)
theorem seen : Seen := fun Q c E acc bs D N r as ss hc hw hx hs sh => by
  intro L
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => Classical.or_iff_not_imp_left.mpr fun n3 => ?_
  have dt := ((dated_of histFile_ok c E acc bs D N r hc hw hx).resolve_left fun ⟨x, a, b⟩ => n1 ⟨x, List.mem_append_left _ a,
    b.imp_right fun ⟨w, d, e⟩ => ⟨w, List.mem_append_left _ d, e⟩⟩).resolve_left fun ⟨l, m, a, b⟩ => n2 ⟨l, m, List.mem_append_left _ a, b⟩
  replace hw : Ok E (· ∈ L) _ r := (ok_self hw).mono fun _ => List.mem_append_left _
  replace hs : Ok E (· ∈ L) _ ss := (ok_self hs).mono fun _ => List.mem_append_right _
  clear_value L
  obtain ⟨Bk, P, X⟩ := ctx_of (histFile_ok c hc) (step_ok c _ hc) (good_of n1 n2) hw hx
  have f := funds_ok c _ _ _ _ _ _ X
  have K := AuthorityProofs.kept_ok c _ _ _ _ _ _ X f
  have U := AuthorityProofs.auth_ok c _ _ _ _ _ _ X f K n3
  have ck : ∀ z ∈ ss, z.1 ∈ r.shown ∧ ∃ a y ks n cs u es key, Ck Q c E (· ∈ L) a z y ks n cs u es key := fun z hz =>
    let ⟨a, _, h, _⟩ := (ok_mapM.mp hs).right z hz; ⟨sh (List.mem_map_of_mem hz), a, check_open h⟩
  refine ⟨P, f, fun z hz b hb e => ?_, fun g hg a w so ow => ?_, fun b hb i hi sf => ?_, fun y hy z hz e => AuthorityProofs.le_one ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, H⟩ := check_open ((ok_mapM.mp hs).zip z hz)
    have h1 := (ck _ (List.of_mem_zip hz).2).1
    obtain ⟨_, _, f3, f4, _⟩ := press_flds H.press
    exact ⟨tells X K H h1 hb e (dt _ h1 _ H.last _ hb (f4.trans e)), fun g hg k => by subst k; rw [f3]; exact pays X K H h1 hg e⟩
  · obtain ⟨_, al, _, ⟨M, s, _, b1, b2, _, _, b3⟩, _⟩ := (U.used g hg a).1 w ow
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ s, (a.alg, k.1) ∈ N.safe := Classical.byContradiction fun n => by
      have := (b1.filter fun k => (a.alg, k.1) ∉ N.safe).length_le
      rw [List.filter_eq_self.mpr fun k hk => decide_eq_true (p := (a.alg, k.1) ∉ N.safe) fun h => n ⟨k, hk, h⟩] at this
      unfold Sound at so; omega
    obtain ⟨p, hp, _, rfl, d1, d2, rfl⟩ := (b3 k hk).2 hk'
    exact ⟨p, hp, d2, d1, al w ow, hk'⟩
  · obtain ⟨p, h1, h3, h2, h4, h5, _⟩ := U.inputs b hb i hi sf
    refine ⟨p, h1, h3, h2, h4, fun z hz e => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, H⟩ := ck z hz
    obtain ⟨f1, _, f3, _⟩ := press_flds H.press
    exact single X.good H (by rw [← e, f1, f3] at h5; exact h5)
  obtain ⟨h1, _, _, _, _, _, u, _, _, H⟩ := ck y hy
  obtain ⟨h2, _, _, _, _, _, _, _, _, J⟩ := ck z hz
  cases (List.cons.inj (List.cons.inj (X.good.hs (ok_h.mp H.name) (e ▸ ok_h.mp J.name)).2).2).2
  have s : r.ch.bodies.Pairwise fun b b' => ∀ o, (∀ g ∈ P, g.b = b.2 → o ∈ g.spent.map (·.1)) → ¬ ∀ g ∈ P, g.b = b'.2 → o ∈ g.spent.map (·.1) :=
    X.pages.mpr ((List.pairwise_flatMap.mp (List.map_flatMap ▸ f.once.2.1 :)).2.imp_of_mem fun hg hg' h o p q => h _ (p _ hg rfl) _ (q _ hg' rfl) rfl)
  refine (((List.pairwise_filter.mp s).and (List.pairwise_flatMap.mp X.ids).2).sublist List.filter_sublist).imp_of_mem fun {b b'} hb hb' ⟨s1, s2⟩ => ?_
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
  rcases hb.2.elim (coin X H h1 hb.1) (coin X J h2 hb.1) with ⟨i, a, rfl⟩ | ⟨a, o, cm, a1, a2, rfl, a3⟩ <;>
    rcases hb'.2.elim (coin X H h1 hb'.1) (coin X J h2 hb'.1) with ⟨i', a', q⟩ | ⟨a', o', cm', d1, d2, q, d3⟩
  · cases q; exact s2 _ a _ a' rfl
  · exact absurd (List.cons.inj q).1 (by decide)
  · exact absurd (List.cons.inj q).1 (by decide)
  · cases q; cases AuthorityProofs.note_inj X.good a1 d1 a2 d2; exact s1 a a' _ a3 d3
theorem boots : Boots := fun E d => by
  intro g h1 h2
  suffices h : ∃ y, Ok E ScanRecords.A (load d) y from let ⟨_, h⟩ := h; Option.isSome_iff_exists.mpr ⟨_, h.1⟩
  cases o : d.copy with
  | none => simp only [load, o, PrimeDesign.F, ok_bind, ok_pure, ok_need, ok_h, ScanRecords.hsA]; exact ⟨_, _, rfl, _, rfl, (), h1 o, rfl⟩
  | some y =>
    obtain ⟨ls, hl⟩ := All2.of_forall (l := y.2.1) (R := fun k w => Ok E ScanRecords.A (leaf k) w) fun _ _ => ⟨_, ok_h.mpr (ScanRecords.hsA.mpr rfl)⟩
    simp only [load, o, PrimeDesign.F, ok_bind, ok_pure, ok_need, ok_h, ScanRecords.hsA, ok_mapM]; exact ⟨_, _, rfl, _, rfl, _, rfl, (), h2 y o, ls, hl, _, rfl, rfl⟩
theorem no_lines {C : Ev → Prop} (H : Ck Q c E C a z y ks n cs u es key) (off : a.x.on = false) : z.2.paid = [] := by
  obtain ⟨_, _, f3, f4, _⟩ := press_flds H.press
  have h : a.items = [] := by have := (AuthorityProofs.press_ok H.press).off (f4 ▸ off); rwa [f3] at this
  have := H.perm.length_eq
  rw [h, List.length_map, List.length_map, List.length_zip, ← H.hes.len, Nat.min_self, H.paid.len] at this
  exact List.eq_nil_of_length_eq_zero this.symm
theorem keyed : Keyed := ⟨fun E d y h => by
    have h := ScanRecords.okA h
    cases o : d.copy <;> simp only [load, o, PrimeDesign.F, ok_bind, ok_pure, ok_need, ok_h, ScanRecords.hsA] at h
    · obtain ⟨_, rfl, _, _, _, _, rfl⟩ := h; exact ⟨rfl, nofun⟩
    · obtain ⟨_, rfl, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, fun _ e => by cases e; exact ⟨rfl, rfl, rfl⟩⟩,
  fun Q c E a z h => let ⟨_, _, _, _, _, _, _, H⟩ := check_open (ScanRecords.okA h)
    ⟨(press_flds H.press).2.2.1 ▸ H.avk.1, (Bool.eq_false_or_eq_true _).imp_right (no_lines H)⟩⟩
end PrimeDesign.ScreenSeen
#print axioms PrimeDesign.ScreenSeen.seen
#print axioms PrimeDesign.ScanRecords.finds
#print axioms PrimeDesign.ScanRecords.found_of
#print axioms PrimeDesign.ScreenSeen.boots
#print axioms PrimeDesign.ScreenSeen.keyed
