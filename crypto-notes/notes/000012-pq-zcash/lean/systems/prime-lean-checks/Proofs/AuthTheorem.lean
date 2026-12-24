import Proofs.AuthKept
/-! Auth. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PrimeDesign.AuthorityProofs
variable {c : Cfg} {E : Env} {C : Ev → Prop} {L : List Ev} {N : Named} {r : Res} {Bk : List Blk} {P : List Page} {g : Page}
theorem pk_addr (X : Ctx c E C N r Bk P) {x : Acct × W} (hx : x ∈ r.pks) : ∃ i q, Ok E C (x.1.addr i) q ∧ q.2.2 = x.2 := by
  rcases X.pks x hx with h | ⟨p, hp, y, hy, ho, rfl⟩
  · exact h
  · obtain ⟨_, _, h, _⟩ := (pr X hp).all.left y hy
    exact h.own ho
theorem owns_open (X : Ctx c E C N r Bk P) (hg : g ∈ P) {a : Acct} {w : Link} (h1 : Owns r a g w) : w ∈ g.b.eff.links ∧ ∃ avk, Ok E C a.avk avk ∧ Opn E C avk w := by
  rcases h1 with ⟨y, hy, hs, hk, rfl⟩ | ⟨p, hp, rfl, h1, h2⟩
  · refine ⟨by simp [Eff.links, (X.all hg).2, (List.of_mem_zip hy).1], ?_⟩
    obtain ⟨i, q, h2, h3⟩ := pk_addr X hk
    obtain ⟨avk, beta, h4, h5, h6⟩ := addr_open h2
    obtain ⟨_, h7⟩ := (X.pf hg).pair (List.of_mem_zip hy).2
    obtain ⟨_, h7, _⟩ := (pair_spend hs).mp h7
    have e := (X.good.hs (h3 ▸ h6) (master_open h7).1).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨x, h8⟩ := act_au ((X.pf hg).rks.flip.zip y hy)
    exact ⟨avk, h4, beta, _, x, e.1 ▸ h5, h8⟩
  · obtain ⟨y, _, h, _⟩ := (pr X hp).all.right w h1
    exact ⟨h2, h.acct⟩
theorem pressed (hF : ¬ Forge L r N.safe) {a k M} (h1 : .sig a k M ∈ L) (h2 : (a, k) ∈ N.safe) : ∃ p ∈ r.shown, (a, k, M) ∈ p.signed :=
  Classical.byContradiction fun n => hF ⟨a, k, M, h1, h2, fun p hp h => n ⟨p, hp, h⟩⟩
/-- The whole lists of a page; each is signed by the account that owns a word of it. -/
theorem lists (X : Ctx c E (· ∈ L) N r Bk P) (hF : ¬ Forge L r N.safe) (hg : g ∈ P) : ∀ a w, Owns r a g w →
    ∃ l, (∀ w, Owns r a g w → w ∈ l) ∧ l ⊆ g.b.eff.links ∧ Signed E L r N.safe a g.b.eff l := fun a w h1 => by
  obtain ⟨m, hm, cs, k1, k0, k2⟩ := X.appr g hg
  replace k2 : (cs.flatMap (·.2)).Perm g.b.eff.links := by simpa only [Eff.links, (X.all hg).2, ite_true] using k2
  have find : ∀ w, Owns r a g w → ∃ x ∈ cs, w ∈ x.2 ∧ Ok E (· ∈ L) a.avk x.1 := fun w h1 => by
    obtain ⟨hw, avk, h2, h3⟩ := owns_open X hg h1
    obtain ⟨x, k3, hw⟩ := List.mem_flatMap.mp (k2.symm.subset hw)
    obtain ⟨_, _, _, _, _, _, _, k4⟩ := k1 _ k3
    exact ⟨x, k3, hw, opn_inj X.good h3 (k4 w hw) ▸ h2⟩
  obtain ⟨⟨avk, l⟩, k3, _, h2⟩ := find w h1
  obtain ⟨_, c0, hz, cl, nx, a4, a5, _⟩ := k1 _ k3
  refine ⟨l, fun w' h' => ?_, fun w' h' => k2.subset (List.mem_flatMap.mpr ⟨_, k3, h'⟩), ?_⟩
  · obtain ⟨x, k4, k5, k6⟩ := find w' h'
    cases inj_of_nodup k0 k4 k3 (k6.fn h2); exact k5
  obtain ⟨M, s, b1, b2, b3, b4⟩ := keys_of X.good h2 a5
  refine ⟨M, s, (ok_bind.mpr ⟨c0, ok_h.mpr hz, approval_open.mpr ⟨m, hm, cl, a4, _, h2, b1⟩⟩).spelled, b2, b3,
    List.length_pos_iff.mp (b3 ▸ (avk_wf h2).1), (avk_wf h2).2.sublist (b2.map _), fun k hk => ⟨b4 k hk, fun hs => ?_⟩⟩
  obtain ⟨p, hp, hu⟩ := pressed hF (b4 k hk) hs
  obtain ⟨m', z, M', d1, d2, d3, d4⟩ := (pr X hp).sig
  cases hz.fn d2
  rcases d4 _ hu with ⟨rfl, d6⟩ | ⟨i, _, d5⟩
  · obtain ⟨m'', f1, cl', f2, avk', f3, f4⟩ := approval_open.mp d3
    have e := (X.good.hs b1 f4).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨p, hp, hu, inj_of_nodup (avk_wf h2).2 (b2.subset hk) (avk_inj X.good f3 h2 ▸ (pr X hp).key) d6, avk_inj X.good f3 h2,
      m_inj X.good f1 hm, links_eq X.good hz f2 a4⟩
  · cases (X.good.hs b1 d5).1
theorem consent {safe} {a : Acct} {x : Eff} {l : List Link} (ha : Sound safe a) (h1 : Signed E L r safe a x l) :
    ∃ p ∈ r.shown, p.grp.acct = a ∧ p.eff = x ∧ p.words = l := by
  obtain ⟨M, s, _, b1, b2, _, _, b3⟩ := h1
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ s, (a.alg, k.1) ∈ safe := Classical.byContradiction fun n => by
    have := (b1.filter fun k => (a.alg, k.1) ∉ safe).length_le
    rw [List.filter_eq_self.mpr fun k hk => decide_eq_true (p := (a.alg, k.1) ∉ safe) fun h => n ⟨k, hk, h⟩] at this
    unfold Sound at ha; omega
  obtain ⟨p, hp, _, _, d⟩ := (b3 k hk).2 hk'
  exact ⟨p, hp, d⟩
theorem inputs (X : Ctx c E (· ∈ L) N r Bk P) (hF : ¬ Forge L r N.safe) {b : Nat × Body} (hb : b ∈ r.ch.all) {i : TIn} (hi : i ∈ b.2.eff.ins)
    (hs : (i.alg, i.key) ∈ N.safe) : ∃ p ∈ r.shown, p.eff = b.2.eff ∧ i.id ∈ p.grp.ins := by
  obtain ⟨t, id, ht, ho⟩ := X.txok b hb
  obtain ⟨m, hm, h1⟩ : ∃ m, Ok E (· ∈ L) t.body.eff.m m ∧ ∀ i ∈ t.body.eff.ins, ∃ M, Hs E (· ∈ L) .tsig [m, i.id] M ∧ .sig i.alg i.key M ∈ L := by
    have := tx_facts ho; simp only [← and_assoc] at this; exact this.2
  rw [ht] at hm h1
  obtain ⟨M, h2, h3⟩ := h1 i hi
  obtain ⟨p, hp, hu⟩ := pressed hF h3 hs
  obtain ⟨m', z, M', d1, d2, d3, d4⟩ := (pr X hp).sig
  rcases d4 _ hu with ⟨rfl, _⟩ | ⟨j, hj, d5⟩
  · obtain ⟨_, _, _, _, _, _, f4⟩ := approval_open.mp d3
    cases (X.good.hs h2 f4).1
  · have e := (X.good.hs h2 d5).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨p, hp, m_inj X.good d1 hm, hj⟩
theorem outs_sum (x : Eff) (on : x.on = true) : ∀ U : List Shown, (U.map (·.grp.out x)).sum =
    vs (((U.flatMap (·.grp.items)).filter (·.role = .spend)).map (·.o)) + (((U.flatMap fun p => x.pick p.grp.ins).map (·.amt)).sum : Nat) -
      (((U.flatMap (·.grp.items)).map (·.kept)).sum : Nat)
  | [] => rfl
  | p :: U => by
    rw [List.map_cons, List.sum_cons, outs_sum x on U]
    simp only [Group.out, on, ite_true, vs, List.map_map, Function.comp_def, List.flatMap_cons, List.filter_append, List.map_append, List.sum_append_nat]
    omega
theorem vs_le {l m : List Note} (h1 : l.Nodup) (h2 : l ⊆ m) : vs l ≤ vs m := Int.ofNat_le.mpr (sum_le _ h1 h2)
theorem ins_nodup (X : Ctx c E C N r Bk P) (hg : g ∈ P) : g.b.eff.ins.Nodup :=
  nodup_of_map _ ((List.pairwise_flatMap.mp X.ids).1 _ (X.all hg).1)
theorem loss (X : Ctx c E C N r Bk P) (hg : g ∈ P) {a : Acct} {U : List Shown} (hn : (U.flatMap (·.words)).Nodup)
    (hs : ∀ p ∈ U, p ∈ r.shown ∧ p.grp.acct = a ∧ p.eff = g.b.eff) (hw : ∀ w, Owns r a g w → w ∈ U.flatMap (·.words)) :
    lost c r a g ⟨a, U.flatMap (·.grp.items), []⟩ ≤ (U.map (·.grp.out g.b.eff)).sum := by
  obtain ⟨z1, z2, z3, z4⟩ := zs_ok X hg hn fun p h => ⟨(hs p h).1, (hs p h).2.2⟩
  obtain ⟨u, a1, a2⟩ := sel_sub .out z2 z3
  rw [sel_tri, z1] at a1
  rw [(sel_pt (X.pf hg)).2.1] at a2
  have o1 := a1.nodup_iff.mp ((out_nodup X hg).sublist a2)
  have s1 : worth (g.spent.filter fun x => (a, x.1.pk) ∈ r.pks) ≤ vs (((U.flatMap (·.grp.items)).filter (·.role = .spend)).map (nk g.t .spend ·.o)) := by
    have e : (g.spent.filter fun x => (a, x.1.pk) ∈ r.pks).map (·.1) = ((((pt g).filter (·.2.1 = .spend)).filter fun t => (a, t.2.2.pk) ∈ r.pks)).map (·.2.2) := by
      have := congrArg (List.filter fun o : Note => decide ((a, o.pk) ∈ r.pks)) (sel_pt (X.pf hg)).1
      rw [sel, List.filter_map, List.filter_map] at this; exact this.symm
    rw [worth_vs, e, ← z1, ← sel_tri, sel, vs, vs, List.map_map, List.map_map]
    refine Int.ofNat_le.mpr (sum_le _ ((nodup_of_map (·.1) ((pt_fst X hg).1 ▸ (pt_fst X hg).2)).sublist (List.filter_sublist.trans List.filter_sublist)) fun t ht => ?_)
    obtain ⟨ht, h1⟩ := List.mem_filter.mp ht
    obtain ⟨ht, h2⟩ := List.mem_filter.mp ht
    refine List.mem_filter.mpr ⟨(z4 t ht).mp (hw _ ?_), h2⟩
    rcases List.mem_cons.mp ht with rfl | h3
    · cases h2
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h3
    exact .inl ⟨y, hy, by revert h2; cases h : y.2.spend <;> simp [lt, h], of_decide_eq_true h1, rfl⟩
  have s2 : ((g.b.eff.pick ((r.shown.filter fun p => p.grp.acct = a ∧ p.eff = g.b.eff).flatMap (·.grp.ins))).map (·.amt)).sum ≤
      ((U.flatMap fun p => g.b.eff.pick p.grp.ins).map (·.amt)).sum :=
    sum_le _ ((ins_nodup X hg).sublist List.filter_sublist) fun i hi => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
      obtain ⟨p, h3, h4⟩ := List.mem_flatMap.mp (of_decide_eq_true h2)
      obtain ⟨hp, h3⟩ := List.mem_filter.mp h3
      obtain ⟨h5, h6⟩ := of_decide_eq_true h3
      have h7 := (pr X hp).fcw (List.ne_nil_of_mem h4) (h6 ▸ (X.all hg).2)
      obtain ⟨q, hq, h8⟩ := List.mem_flatMap.mp (hw _ (.inr ⟨p, hp, h5, h7, h6 ▸ (pr X hp).sub h7⟩))
      exact List.mem_flatMap.mpr ⟨q, hq, List.mem_filter.mpr ⟨h1, decide_eq_true ((apart X.good (pr X hp) (pr X (hs q hq).1) h7 h8).2 rfl ▸ h4)⟩⟩
  have s3 : vs (((U.flatMap (·.grp.items)).filter fun y => y.role = .out ∧ y.own ≠ none).map (nk g.t .out ·.o)) ≤
      worth ((g.made c).tail.filter fun x => ∃ y ∈ U.flatMap (·.grp.items), y.role = .out ∧ y.own ≠ none ∧ y.o.at g.t = x.1) := by
    have sub : ((U.flatMap (·.grp.items)).filter fun y => y.role = .out ∧ y.own ≠ none).Sublist ((U.flatMap (·.grp.items)).filter (·.role = .out)) := by
      have : ((U.flatMap (·.grp.items)).filter fun y => y.role = .out ∧ y.own ≠ none) = ((U.flatMap (·.grp.items)).filter (·.role = .out)).filter (·.own ≠ none) := by
        rw [List.filter_filter]; congr 1; funext y; simp [Bool.and_comm]
      exact this ▸ List.filter_sublist
    rw [worth_vs]
    refine vs_le (o1.sublist (sub.map _)) fun o ho => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (a2.subset (a1.mem_iff.mpr ((sub.map _).subset ho)))
    obtain ⟨y, hy, e⟩ := List.mem_map.mp ho
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨y, h1, (of_decide_eq_true h2).1, (of_decide_eq_true h2).2, e⟩⟩)
  have s4 : (((((U.flatMap (·.grp.items)).filter (·.role = .fee)).map (·.kept)).sum : Nat) : Int) ≤
      if ∃ y ∈ U.flatMap (·.grp.items), y.role = .fee ∧ y.own ≠ none ∧ y.o.at g.t = g.cap then (g.chg.v : Int) else 0 := by
    obtain ⟨u, a1, a2⟩ := sel_sub .fee z2 z3
    have l1 := a1.length_eq; have l2 := a2.length_le
    rw [sel_tri, z1, List.length_map] at l1; rw [(sel_pt (X.pf hg)).2.2, l1] at l2
    clear l1
    generalize e : (U.flatMap (·.grp.items)).filter (·.role = .fee) = q at l2 ⊢
    match q, e, l2 with
    | [], _, _ => split <;> simp
    | _ :: _ :: _, _, l2 => simp at l2
    | [y], e, _ =>
      obtain ⟨m, hf⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : y ∈ _)
      have hf : y.role = .fee := of_decide_eq_true hf
      obtain ⟨p, hp, hy⟩ := List.mem_flatMap.mp m
      obtain ⟨w, hw, k, _⟩ := (pr X (hs p hp).1).all.left y hy
      have j := k.has X.good (X.pf hg)
      have i := (pr X (hs p hp).1).sub hw
      have b := k.kind.mpr hf
      simp only [(hs p hp).2.2, Eff.links, (X.all hg).2, ite_true, List.mem_cons, List.mem_map] at i
      obtain ⟨j1, j2⟩ := (if_pos hf ▸ j :) (i.elim (· ▸ rfl) fun ⟨_, _, i⟩ => by rw [← i] at b; cases b)
      have := (X.pf hg).fm; have := (X.pf hg).chg'.1; have : g.cap.v = y.o.v := by rw [j1]; rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.kept, hf]
      split
      · split <;> omega
      · rw [if_pos ⟨y, m, hf, ‹_›, j1.symm⟩]; omega
  have := (kept_sum (U.flatMap (·.grp.items))).2
  rw [sum_nk] at s1 s3
  rw [outs_sum _ (X.all hg).2, ← sum_vs, lost, amts]; simp only []
  split at s4 <;> rename_i h <;> first | (rw [if_pos h]; omega) | (rw [if_neg h]; omega)
/-- A word of a sound account is mined under a screen that holds it. -/
theorem twin (X : Ctx c E (· ∈ L) N r Bk P) (hF : ¬ Forge L r N.safe) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (ha : Sound N.safe p.grp.acct) {y w}
    (hw : w ∈ p.words) (h1 : Lk E (· ∈ L) p.grp y w) (h2 : w ∈ g.b.eff.links) :
    ∃ q ∈ r.shown, q.grp.acct = p.grp.acct ∧ q.eff = g.b.eff ∧ w ∈ q.words ∧ ∀ u, Lk E (· ∈ L) q.grp u w → u.role = y.role ∧ nk g.t u.role u.o = nk g.t y.role y.o := by
  obtain ⟨l, h3, _, h4⟩ := lists X hF hg _ w (.inr ⟨p, hp, rfl, hw, h2⟩)
  have h6 := h3 w (.inr ⟨p, hp, rfl, hw, h2⟩)
  obtain ⟨q, hq, h7, h8, rfl⟩ := consent ha h4
  exact ⟨q, hq, h7, h8, h6, fun u h9 => Prod.mk.inj (Prod.mk.inj
    (inj_of_nodup (f := (·.1)) ((pt_fst X hg).1 ▸ (pt_fst X hg).2) (h9.mem X hg h2) (h1.mem X hg h2) rfl)).2⟩
theorem tight (X : Ctx c E C N r Bk P) (K : Kept c E r P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (hw : p.whole = true) (he : p.eff = g.b.eff) :
    p.grp.out p.eff = lost c r p.grp.acct g p.grp + if ∃ y ∈ p.grp.items, y.role = .fee ∧ y.own ≠ none then (g.fm - g.b.fee : Int) else 0 := by
  obtain ⟨w1, w2, w3, _⟩ := K.whole p hp g hg hw he
  have Q := pr X hp
  have fw : (true, g.b.eff.fcw) ∈ p.words := Q.whole.1 hw (by simp [he, Eff.links, (X.all hg).2])
  have s1 : worth (g.spent.filter fun x => (p.grp.acct, x.1.pk) ∈ r.pks) = (((p.grp.items.filter (·.role = .spend)).map (·.o.v)).sum : Nat) := by
    rw [List.filter_eq_self.mpr fun x hx => ?_, worth_vs, sum_vs, vs, vs, (w1.map _).sum_nat]
    obtain ⟨y, hy, e⟩ := List.mem_map.mp (w1.subset (List.mem_map_of_mem hx))
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    obtain ⟨_, _, k, _⟩ := Q.all.left y h1
    exact decide_eq_true (e ▸ X.pks' p hp y h1 (k.sp (of_decide_eq_true h2)))
  have s2 : g.b.eff.pick ((r.shown.filter fun q => q.grp.acct = p.grp.acct ∧ q.eff = g.b.eff).flatMap (·.grp.ins)) = g.b.eff.pick p.grp.ins :=
    List.filter_congr fun i _ => decide_eq_decide.mpr ⟨fun h => by
      obtain ⟨q, h3, h4⟩ := List.mem_flatMap.mp h
      obtain ⟨hq, h3⟩ := List.mem_filter.mp h3
      have h6 := (of_decide_eq_true h3).2
      exact (apart X.good (pr X hq) Q (h6 ▸ (pr X hq).fcw (List.ne_nil_of_mem h4) (h6 ▸ (X.all hg).2)) fw).2 rfl ▸ h4,
      fun h => List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ⟨rfl, he⟩⟩, h⟩⟩
  have s3 : worth ((g.made c).tail.filter fun x => ∃ y ∈ p.grp.items, y.role = .out ∧ y.own ≠ none ∧ y.o.at g.t = x.1) =
      vs ((p.grp.items.filter fun y => y.role = .out ∧ y.own ≠ none).map (nk g.t .out ·.o)) := by
    have sub : (p.grp.items.filter fun y => y.role = .out ∧ y.own ≠ none).Sublist (p.grp.items.filter (·.role = .out)) := by
      have : (p.grp.items.filter fun y => y.role = .out ∧ y.own ≠ none) = (p.grp.items.filter (·.role = .out)).filter (·.own ≠ none) := by
        rw [List.filter_filter]; congr 1; funext y; simp [Bool.and_comm]
      exact this ▸ List.filter_sublist
    rw [List.map_map] at w2
    rw [worth_vs]
    refine Int.le_antisymm (vs_le ((out_nodup X hg).sublist (List.filter_sublist.map _)) fun o ho => ?_)
      (vs_le ((w2.nodup_iff.mp (out_nodup X hg)).sublist (sub.map _)) fun o ho => ?_)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      obtain ⟨y, h1, h2, h3, h4⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨h1, decide_eq_true ⟨h2, h3⟩⟩, h4⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (w2.symm.subset ((sub.map _).subset ho))
      obtain ⟨y, hy, e⟩ := List.mem_map.mp ho
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨y, h1, (of_decide_eq_true h2).1, (of_decide_eq_true h2).2, e⟩⟩)
  obtain ⟨y, hy⟩ := zip_mem (Nat.le_of_eq Q.lk.1.symm) fw
  have hf : y.role = .fee := (Q.lk.2 _ hy).kind.mp rfl
  have m := (List.of_mem_zip hy).2
  obtain ⟨z, e⟩ : ∃ z, p.grp.items.filter (·.role = .fee) = [z] := List.length_eq_one_iff.mp (by simpa using congrArg List.length w3)
  have u : ∀ y' ∈ p.grp.items, y'.role = .fee → y' = z := fun y' a b => List.mem_singleton.mp (e ▸ List.mem_filter.mpr ⟨a, decide_eq_true b⟩)
  cases u y m hf
  have j := (Q.lk.2 _ hy).has X.good (X.pf hg)
  rw [if_pos hf] at j
  obtain ⟨j1, j2⟩ := j rfl
  have f := (fold X hg hp _ hy rfl).2.2
  have k := (kept_sum p.grp.items).2
  rw [e] at k
  rw [lost, s1, s2, s3, sum_nk, he, Group.out, amts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k f j2
  by_cases o : y.own = none
  · have : y.kept = 0 := if_pos o
    rw [if_neg fun ⟨y', a, b, d, _⟩ => d (u y' a b ▸ o), if_neg fun ⟨y', a, b, d⟩ => d (u y' a b ▸ o)]; omega
  · rw [if_pos ⟨y, m, hf, o, j1.symm⟩, if_pos ⟨y, m, hf, o⟩]; omega
theorem auth_ok (c : Cfg) : AuthOK c := fun E L N r Bk P X _ K hF => by
  refine ⟨fun g hg a => ⟨fun w hw => ?_, fun p hp hw => ?_⟩, fun b hb i hi hs => ?_, fun g hg p hp => tight X K hg hp⟩
  · obtain ⟨l, h1, h2, h3⟩ := lists X hF hg a w hw
    exact ⟨l, h1, h2, h3, fun ha => let ⟨p, h4, h5, h6, h7⟩ := consent ha h3; ⟨p, ⟨h4, h5, h6⟩, h7⟩⟩
  · have := loss X hg (U := [p]) (by simpa using (pr X hp.1).nd) (fun q h => List.mem_singleton.mp h ▸ hp) (by simpa using hw)
    rw [hp.2.2]
    simpa only [lost, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] using this
  · obtain ⟨p, hp, h1, h2⟩ := inputs X hF hb hi hs
    refine ⟨p, hp, h1, h2, (pr X hp).tks i (List.mem_filter.mpr ⟨h1 ▸ hi, decide_eq_true h2⟩), ((pr X hp).mine (List.ne_nil_of_mem h2)).1,
      (pr X hp).fcw (List.ne_nil_of_mem h2), fun q hq e hw => ?_⟩
    cases on : q.eff.on
    · have : i ∈ q.eff.pick q.grp.ins := by rw [(pr X hq).pick on, e, h1]; exact hi
      exact of_decide_eq_true (List.mem_filter.mp this).2
    · exact (apart X.good (pr X hp) (pr X hq) (e ▸ (pr X hp).fcw (List.ne_nil_of_mem h2) (e ▸ on)) (hw on)).2 rfl ▸ h2
end PrimeDesign.AuthorityProofs
