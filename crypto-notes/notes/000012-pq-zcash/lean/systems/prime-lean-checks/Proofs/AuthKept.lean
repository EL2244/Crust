import Proofs.AuthPages
/-! Kept. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PrimeDesign.AuthorityProofs
variable {c : Cfg} {E : Env} {C : Ev → Prop} {N : Named} {r : Res} {Bk : List Blk} {P : List Page} {g : Page}
theorem rest (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) (hw : (true, g.b.eff.fcw) ∈ p.words) :
    p.grp.rest g.b.eff = (((g.b.eff.rks.zip g.lines).filter fun y => (false, y.1) ∉ p.words).map fun y => if y.2.spend then -(y.2.o.v : Int) else y.2.o.v).sum +
      g.b.eff.vb + (((g.b.eff.pick p.grp.ins).map (·.amt)).sum : Nat) - ((g.b.eff.outs.map (·.2)).sum : Nat) := by
  obtain ⟨l, h1, h2⟩ := one_perm X hg hp he
  have fee : ∃ y ∈ p.grp.items, y.role = .fee := by
    obtain ⟨y, hy⟩ := zip_mem (Nat.le_of_eq (pr X hp).lk.1.symm) hw
    exact ⟨y, (List.of_mem_zip hy).2, ((pr X hp).lk.2 _ hy).kind.mp rfl⟩
  have s1 := perm_sum (h1.map sgn)
  have s2 := perm_sum ((List.filter_append_perm (fun t : Tr => decide (t.1 ∈ p.words)) (pt g)).map sgn)
  rw [List.map_append, List.sum_append_int, sgn_pt (X.pf hg), s1, sgn_sum, h2, h2, h2, sum_nk, sum_nk, sum_nk] at s2
  have s3 : ((pt g).filter fun t => !decide (t.1 ∈ p.words)).map sgn =
      ((g.b.eff.rks.zip g.lines).filter fun y => (false, y.1) ∉ p.words).map fun y => if y.2.spend then -(y.2.o.v : Int) else y.2.o.v := by
    rw [pt, List.filter_cons_of_neg (by simpa using hw), List.filter_map, List.map_map]
    congr 1
    · funext y; cases h : y.2.spend <;> simp [sgn, lt, h]
    · congr 1; funext y; by_cases h : (false, y.1) ∈ p.words <;> simp [lt, h]
  rw [s3] at s2
  have := (kept_sum p.grp.items).1
  simp only [Group.rest, Group.out, (X.all hg).2, ite_true]
  rw [if_pos fun _ => fee]
  omega
theorem spent_of (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) {y : Item}
    (hy : y ∈ p.grp.items) (hs : y.role = .spend) : y.o ∈ g.spent.map (·.1) := by
  obtain ⟨w, hw, h1, _⟩ := (pr X hp).all.left y hy
  obtain ⟨u, h2, _, h3, h4⟩ := h1.line X hg (he ▸ (pr X hp).sub hw) (by rw [hs]; nofun)
  exact List.mem_map.mpr ⟨_, mem_spent.mpr ⟨u, (List.of_mem_zip h2).2, by simp [h3, hs], rfl⟩, by rw [h4, hs]; rfl⟩
theorem seen (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) :
    let o := p.seen.map (·.1.o.at g.t) ++ (p.grp.items.filter (·.role = .out)).map (·.o.at g.t); o.Nodup ∧ o ⊆ (g.made c).tail.map (·.1) := by
  obtain ⟨h1, _, h3, _⟩ := zs_one X hg hp he
  obtain ⟨u, a1, a2⟩ := sel_sub (l := (p.seen.map fun x => (((false, x.2), .out, x.1.o.at g.t) : Tr)) ++ (p.words.zip p.grp.items).map (tri g.t)) (m := pt g) .out
    (nodup_of_map (·.1) (by
      rw [List.map_append, List.map_map, List.map_map, show (p.words.zip p.grp.items).map ((·.1) ∘ tri g.t) = p.words from List.map_fst_zip (Nat.le_of_eq (pr X hp).lk.1.symm)]
      exact List.perm_append_comm.nodup_iff.mp (pr X hp).nd2))
    (List.append_subset.mpr ⟨fun t ht => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨b1, b2⟩ := (pr X hp).seen x hx
      have := (pr X hp).sub2 (List.mem_append_right _ (List.mem_map_of_mem hx))
      obtain ⟨y, hy⟩ := zip_mem (a := x.2) (Nat.le_of_eq (X.pf hg).rks.len.symm) (by simpa [he, Eff.links, (X.all hg).2] using this)
      obtain ⟨b3, b4⟩ := has_of X.good (X.pf hg) b1 _ hy rfl
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hy, ?_⟩)
      simp only [lt, show y.spend = false from b3.trans b2, show y.o = _ from b4, b2]; rfl, h3⟩)
  rw [(sel_pt (X.pf hg)).2.1] at a2
  rw [sel, List.filter_append, List.map_append, ← sel, ← sel, sel_tri, h1, sel, List.filter_eq_self.mpr fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; rfl,
    List.map_map] at a1
  exact ⟨a1.nodup_iff.mp ((out_nodup X hg).sublist a2), fun x hx => a2.subset (a1.mem_iff.mpr hx)⟩
theorem far_open {p : Shown} (h1 : Pr E C p) {y : Far × Link} (hy : y ∈ p.far) : y.2.1 = y.1.fee ∧
    ((y.1.fee = true ∧ y.1.w ≤ MAX ∧ Ok E C (Note.fcw ⟨y.1.a, y.1.w, 0, y.1.b⟩ y.1.au y.1.em y.1.fm) y.2.2) ∨
      (¬ y.1.fee = true ∧ ∃ x, Hs E C .sp [y.1.a, y.1.b] x ∧ Hs E C .rk [x, y.1.au] y.2.2)) := by
  have := (h1.far y hy).1
  obtain ⟨f, l⟩ := y
  simp only [Far.link, Note.fcw, rkIn, ok_bind, ok_need, ok_ite, ok_h, ok_pure] at this ⊢
  obtain ⟨_, k, ⟨b, x, h2, z, h4, w, h3, rfl⟩ | ⟨b, w, ⟨x, h2, h3⟩, rfl⟩⟩ := this
  · exact ⟨rfl, .inl ⟨b, (k b).2.1, (), ⟨(k b).2.2, (k b).1⟩, x, h2, z, h4, h3⟩⟩
  · exact ⟨rfl, .inr ⟨b, x, h2, h3⟩⟩
theorem far (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) :
    (∀ y ∈ p.far, y.1.fee → g.cap = ⟨y.1.a, y.1.w, g.t, y.1.b⟩ ∧ g.fm = y.1.fm) ∧
    (p.eff.links ⊆ p.words ++ p.seen.map (false, ·.2) ++ p.far.map (·.2) → ((∃ y ∈ p.grp.items, y.role = .fee) ∨ ∃ y ∈ p.far, y.1.fee) ∧
      ((g.made c).tail.map (·.1)).Perm (p.seen.map (·.1.o.at g.t) ++ (p.grp.items.filter (·.role = .out)).map (·.o.at g.t))) := by
  refine ⟨fun y hy b => ?_, fun hs => ⟨?_, ?_⟩⟩
  · obtain ⟨k, ⟨_, h1, h2⟩ | ⟨n, _⟩⟩ := far_open (pr X hp) hy
    · have m := ((pr X hp).far y hy).2
      simp only [he, Eff.links, (X.all hg).2, ite_true, List.mem_cons, List.mem_map] at m
      rcases m with m | ⟨_, _, m⟩
      · rw [m] at h2; exact (fcw_inj X.good (X.pf hg).fee.2 h1 (X.pf hg).fcw h2).imp (cap_t (X.pf hg) ▸ ·) (·.2.2)
      · rw [← m, b] at k; cases k
    · exact absurd b n
  · have m := hs (a := (true, g.b.eff.fcw)) (by simp [he, Eff.links, (X.all hg).2])
    simp only [List.mem_append, List.mem_map] at m
    rcases m with (m | ⟨_, _, m⟩) | ⟨y, hy, m⟩
    · obtain ⟨y, hy, k, _⟩ := (pr X hp).all.right _ m; exact .inl ⟨y, hy, k.kind.mp rfl⟩
    · cases m
    · exact .inr ⟨y, hy, by rw [← (far_open (pr X hp) hy).1, m]⟩
  obtain ⟨s1, s2⟩ := seen X hg hp he
  refine (List.perm_ext_iff_of_nodup (out_nodup X hg) s1).mpr fun o => ⟨fun ho => ?_, fun ho => s2 ho⟩
  rw [← (sel_pt (X.pf hg)).2.1] at ho
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
  obtain ⟨ht, k⟩ := List.mem_filter.mp ht
  obtain ⟨z1, _, _, z4⟩ := zs_one X hg hp he
  have m := hs (he ▸ (pt_fst X hg).1 ▸ List.mem_map_of_mem ht)
  rw [List.append_assoc] at m
  rcases List.mem_append.mp m with m | m
  · have : t.2.2 ∈ sel .out _ := List.mem_map_of_mem (List.mem_filter.mpr ⟨(z4 t ht).mp m, k⟩)
    rw [sel_tri, z1] at this
    exact List.mem_append_right _ this
  rcases List.mem_cons.mp ht with rfl | ht
  · cases k
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp m with m | m <;> obtain ⟨x, hx, e⟩ := List.mem_map.mp m
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, ((has_of X.good (X.pf hg) ((pr X hp).seen x hx).1 u hu (Prod.mk.inj e).2.symm).2.trans (by rw [((pr X hp).seen x hx).2]; rfl)).symm⟩)
  · obtain ⟨_, al, h1, ⟨h2, _⟩ | ⟨_, h2⟩⟩ := act_open ((X.pf hg).rks.flip.zip u hu)
    · simp [lt, show u.2.spend = true from h2] at k
    obtain ⟨j, ⟨b, _⟩ | ⟨_, _, h3, h4⟩⟩ := far_open (pr X hp) hx
    · rw [e, b] at j; cases j
    · rw [e] at h4
      cases (List.cons.inj (X.good.hs h4 h1).2).1
      cases (X.good.hs h3 h2).1
theorem cancel (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) :
    (∀ x ∈ p.words.zip p.grp.items, x.1 = (true, g.b.eff.fcw) → c.ep g.ht ≤ x.2.em + 1) ∧
    (∀ y ∈ p.far, y.2 = (true, g.b.eff.fcw) → c.ep g.ht ≤ y.1.em + 1) := by
  have := (X.pf hg).em; have := (X.pf hg).cg.2.2
  refine ⟨fun x hx e => ?_, fun y hy e => ?_⟩
  · obtain ⟨_, _, _, _, _, ⟨_, _, h, _⟩ | ⟨_, h, _⟩⟩ := ((pr X hp).lk.2 x hx).au <;> rw [e] at h
    · have := (fcw_inj X.good ((pr X hp).lk.2 x hx).v (X.pf hg).fee.2 h (X.pf hg).fcw).2.2.1; omega
    · cases h
  · obtain ⟨k, ⟨_, h1, h2⟩ | ⟨n, _⟩⟩ := far_open (pr X hp) hy
    · rw [e] at h2; have := (fcw_inj X.good h1 (X.pf hg).fee.2 h2 (X.pf hg).fcw).2.2.1; omega
    · rw [e] at k; exact absurd k.symm n
theorem fold (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) : ∀ x ∈ p.words.zip p.grp.items, x.1 = (true, g.b.eff.fcw) →
    g.chg.pk = x.2.o.pk ∧ g.b.fee ≤ x.2.fm ∧ g.chg.v + g.b.fee = x.2.kept + x.2.fm := fun x hx e => by
  have k := (pr X hp).lk.2 x hx
  have hf := k.kind.mp (by rw [e])
  have j := k.has X.good (X.pf hg)
  rw [if_pos hf, e] at j
  obtain ⟨j1, j2⟩ := j rfl
  have := (X.pf hg).fm; have := (X.pf hg).chg'.1; have a := k.fm hf
  have j3 : g.cap.v = x.2.o.v := by rw [j1]; rfl
  refine ⟨(X.pf hg).pk.trans (by rw [j1]; rfl), by omega, ?_⟩
  simp only [Item.kept, hf]
  split
  · have := a ‹_›; omega
  · omega
theorem le_one {α : Type} : ∀ {l : List α}, l.Pairwise (fun _ _ => False) → l.length ≤ 1
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.le_refl _
  | _ :: b :: _, h => ((List.pairwise_cons.mp h).1 b List.mem_cons_self).elim
theorem rival {L} (X : Ctx c E C N r Bk P) (Fu : Funds c E L r P) {p q : Shown} (hp : p ∈ r.shown) (hq : q ∈ r.shown)
    (h : (∃ i ∈ p.grp.ins, i ∈ q.grp.ins) ∨ ∃ y ∈ p.grp.items, ∃ u ∈ q.grp.items, y.role = .spend ∧ u.role = .spend ∧ y.o = u.o) :
    (r.ch.all.filter fun b => b.2.eff = p.eff ∨ b.2.eff = q.eff).length ≤ 1 := le_one <| by
  rcases h with ⟨i, h1, h2⟩ | ⟨y, hy, u, hu, s1, s2, e1⟩
  · have k : ∀ {b}, b ∈ (r.ch.all.filter fun b => b.2.eff = p.eff ∨ b.2.eff = q.eff) → i ∈ b.2.eff.ins.map (·.id) := fun hb =>
      (of_decide_eq_true (List.mem_filter.mp hb).2).elim (fun e => e ▸ (pr X hp).ids h1) fun e => e ▸ (pr X hq).ids h2
    exact ((List.pairwise_flatMap.mp X.ids).2.sublist List.filter_sublist).imp_of_mem fun hb hb' h => h _ (k hb) _ (k hb') rfl
  · have on : ∀ {p : Shown} {y}, p ∈ r.shown → y ∈ p.grp.items → p.eff.on = true := fun {p _} hp hy => by
      cases h : p.eff.on
      · rw [(pr X hp).off h] at hy; cases hy
      · rfl
    have : (r.ch.all.filter fun b => b.2.eff = p.eff ∨ b.2.eff = q.eff) = r.ch.bodies.filter fun b => b.2.eff = p.eff ∨ b.2.eff = q.eff := by
      rw [Chain.bodies, List.filter_filter]; congr 1; funext b
      by_cases h : b.2.eff = p.eff
      · simp [h, on hp hy]
      · by_cases h' : b.2.eff = q.eff <;> simp [h, h', on hq hu]
    rw [this, ← X.map, List.filter_map, List.pairwise_map]
    have k : ∀ {g}, g ∈ P → g.b.eff = p.eff ∨ g.b.eff = q.eff → y.o ∈ g.spent.map (·.1) := fun hg e =>
      e.elim (fun e => spent_of X hg hp e.symm hy s1) fun e => e1 ▸ spent_of X hg hq e.symm hu s2
    exact ((List.pairwise_flatMap.mp (List.map_flatMap ▸ Fu.once.2.1 :)).2.sublist List.filter_sublist).imp_of_mem fun hg hg' h =>
      h _ (k (List.mem_filter.mp hg).1 (of_decide_eq_true (List.mem_filter.mp hg).2)) _ (k (List.mem_filter.mp hg').1 (of_decide_eq_true (List.mem_filter.mp hg').2)) rfl
theorem kept_ok (c : Cfg) : KeptOK c := fun E L N r Bk P X Fu => by
  refine ⟨fun p hp g hg => ⟨fun x hx => ((pr X hp).lk.2 x hx).has X.good (X.pf hg), fun x hx => has_of X.good (X.pf hg) ((pr X hp).seen x hx).1⟩,
    fun p hp b hb e => ?_, fun p hp y hy => let ⟨_, _, h, _⟩ := (pr X hp).all.left y hy; h.own',
    fun p hp q hq w h1 h2 => apart X.good (pr X hp) (pr X hq) h1 h2, fun p hp pos => le_one ?_,
    fun p hp q hq => rival X Fu hp hq, fun p hp g hg he hw => rest X hg hp he hw,
    fun p hp => ⟨fun g hg he => seen X hg hp he, fun off => ?_⟩, fun p hp g hg he => far X hg hp he,
    fun p hp g hg => cancel X hg hp, fun p hp g hg hw he => ?_, fun p hp g hg => fold X hg hp⟩
  · obtain ⟨m, _, _, hm, _⟩ := (pr X hp).sig
    obtain ⟨i, h1⟩ := m_txid hm
    obtain ⟨j, h2⟩ := X.txid hb
    rw [h1.1, h2.1] at e; cases e
    exact txid_inj X.good h1 h2
  · refine (Fu.fresh.sublist List.filter_sublist).imp_of_mem fun {b b'} hb hb' h => ?_
    have e : b.2.eff = p.eff := of_decide_eq_true (List.mem_filter.mp hb).2
    have e' : b'.2.eff = p.eff := of_decide_eq_true (List.mem_filter.mp hb').2
    have := h (by rw [e, e'])
    rw [e] at this
    exact pos.elim (· this.1) (·.elim (· this.2.1) (· this.2.2))
  · simp [Group.rest, Group.out, (pr X hp).off off, (pr X hp).pick off, off, amts]
  · obtain ⟨l, h1, h2⟩ := one_perm X hg hp he
    have w1 := (pr X hp).whole.1 hw
    rw [he] at w1
    have on : g.b.eff.links = (true, g.b.eff.fcw) :: g.b.eff.rks.map (false, ·) := by simp [Eff.links, (X.all hg).2]
    rw [List.filter_eq_self.mpr fun t ht => decide_eq_true (w1 ((pt_fst X hg).1 ▸ List.mem_map_of_mem ht))] at h1
    have h3 : ∀ k, (sel k (pt g)).Perm ((p.grp.items.filter (·.role = k)).map (nk g.t k ·.o)) := fun k => h2 k ▸ (h1.filter _).map _
    obtain ⟨s1, s2, s3⟩ := sel_pt (X.pf hg)
    refine ⟨s1 ▸ h3 .spend, by rw [List.map_map]; exact s2 ▸ h3 .out, by rw [List.map_map]; exact List.perm_singleton.mp (s3 ▸ h3 .fee).symm, ?_⟩
    rw [rest X hg hp he (w1 (on ▸ List.mem_cons_self)), List.filter_eq_nil_iff.mpr fun y hy => by
      simpa using w1 (on ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem (List.of_mem_zip hy).1))]
    simp only [List.map_nil, List.sum_nil, amts]; omega
end PrimeDesign.AuthorityProofs
