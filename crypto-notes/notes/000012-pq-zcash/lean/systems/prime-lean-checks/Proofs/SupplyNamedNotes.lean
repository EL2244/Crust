import Proofs.WorldRunContext
/-! Single spend, supply, named notes. -/
namespace PrimeDesign
variable {c : Cfg} {E : Env} {C : Ev → Prop} {N : Named} {r : Res} {Bk : List Blk} {P : List Page}
/-- All lines, with their pages. -/
def allLines (P : List Page) : List (Page × Line) := P.flatMap fun g => g.lines.map (g, ·)
theorem mem_lines {x : Page × Line} : x ∈ allLines P ↔ x.1 ∈ P ∧ x.2 ∈ x.1.lines := by
  simp only [allLines, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, h1, _, h2, e⟩ => e ▸ ⟨h1, h2⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
theorem Ctx.near (X : Ctx c E C N r Bk P) : (allLines P).Pairwise fun a b => a.1.ht ≤ b.1.ht ∧
    (c.ep b.1.ht ≤ c.ep a.1.ht + 1 → ∀ w, Wd c E C a.2 w → ¬ Wd c E C b.2 w) := by
  refine List.pairwise_flatMap.mpr ⟨fun g hg => List.pairwise_map.mpr (((X.pf hg).apart (X.nodup hg)).2.imp fun h => ⟨Nat.le_refl _, fun _ => h⟩),
    X.order.imp_of_mem fun {g g'} hg hg' h a ha b hb => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hb
  exact ⟨h.1, fun n w h1 h2 => h.2 n w ((X.pf hg).words.mpr (.inr ⟨y, hy, h1⟩)) ((X.pf hg').words.mpr (.inr ⟨y', hy', h2⟩))⟩
/-- No two lines spend one filing. -/
theorem Ctx.single (X : Ctx c E C N r Bk P) : (allLines P).Pairwise fun a b => a.2.spend = true → b.2.spend = true → (a.2.o, a.2.e0) ≠ (b.2.o, b.2.e0) := by
  refine X.near.imp_of_mem fun {a b} ha hb h hs hs' e => ?_
  obtain ⟨ha, ha'⟩ := mem_lines.mp ha; obtain ⟨hb, hb'⟩ := mem_lines.mp hb
  obtain ⟨_, cm, mk, S, ⟨t, ht, he, _⟩, _⟩ := X.src _ ha _ ha' hs
  obtain ⟨_, cm', mk', S', _, cl⟩ := X.src _ hb _ hb' hs'
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  cases master_fn X.good S.master (e1 ▸ S'.master)
  obtain ⟨a1, a2⟩ := (X.pf ha).age _ ha' hs
  obtain ⟨b1, b2⟩ := (X.pf hb).age _ hb' hs'
  have m1 := ep_mono (c := c) h.1
  have m2 := ep_mono (c := c) (Nat.le_of_lt ht)
  rcases Nat.lt_or_ge (c.ep a.1.ht) b.2.e with l | l
  · obtain ⟨x, hx, h1⟩ := cl (c.ep a.1.ht) (by omega) l
    exact h1 a.1.ht rfl ((X.filed _ _).mpr ⟨_, X.body ha, rfl, (X.pf ha).words.mpr (.inr ⟨_, ha', ((X.pf ha).shows ha' hs S.master a1 a2).2 hx⟩)⟩)
  · obtain ⟨x, hx⟩ := ((X.pf ha).shows (x := 0) ha' hs S.master a1 a2).1
    exact h.2 (by omega) x (((X.pf ha).shows ha' hs S.master a1 a2).2 hx) (((X.pf hb).shows hb' hs' S'.master l (by omega)).2 hx)
theorem spent_eq : ∀ P : List Page, P.flatMap (·.spent) = ((allLines P).filter (·.2.spend)).map fun a => (a.2.o, a.2.e0)
  | [] => rfl
  | g :: P => by
    rw [List.flatMap_cons, spent_eq P]
    simp only [allLines, List.flatMap_cons, List.filter_append, List.map_append, List.filter_map, List.map_map]; rfl
theorem Ctx.spent_nodup (X : Ctx c E C N r Bk P) : (P.flatMap (·.spent)).Nodup := by
  rw [spent_eq]; exact List.pairwise_map.mpr (List.pairwise_filter.mpr X.single)
theorem Ctx.source (X : Ctx c E C N r Bk P) {g : Page} (hg : g ∈ P) {x : Note × Nat} (hx : x ∈ g.spent) : ∃ g' ∈ P, g'.ht < g.ht ∧ x ∈ g'.made c := by
  obtain ⟨y, hy, hs, rfl⟩ := mem_spent.mp hx
  obtain ⟨_, cm, mk, S, ⟨t, ht, he, hf⟩, _⟩ := X.src _ hg _ hy hs
  obtain ⟨b, hb, rfl, hw⟩ := (X.filed _ _).mp hf
  obtain ⟨g', hg', rfl⟩ := X.page hb
  exact ⟨g', hg', ht, he ▸ (X.pf hg').made X.good S.v S.hcm hw⟩
theorem Ctx.same_id (X : Ctx c E C N r Bk P) {a b : Nat × Body} (ha : a ∈ r.ch.all) (hb : b ∈ r.ch.all) (e : a.2.eff.txid.run E = b.2.eff.txid.run E) :
    { a.2.eff with ins := [] } = { b.2.eff with ins := [] } ∧ a.2.eff.ins.map (·.id) = b.2.eff.ins.map (·.id) := by
  obtain ⟨i, hi⟩ := X.txid ha; obtain ⟨j, hj⟩ := X.txid hb
  exact txid_inj X.good hi ⟨e ▸ hi.1, hj.2⟩
theorem Ctx.chg_once {c : Cfg} {E : Env} {C : Ev → Prop} {N r Bk P} (X : Ctx c E C N r Bk P) : (r.ch.bodies.map (·.2.chg)).Nodup := by
  rw [← X.map, List.map_map]
  refine List.pairwise_map.mpr (X.order.imp_of_mem fun {g g'} hg hg' d (e : g.b.chg = g'.b.chg) => ?_)
  have a := (X.pf hg).cg; have b := (X.pf hg').cg
  have e1 := (List.cons.inj (X.good.hs (ok_h.mp (X.pf hg).chg) (ok_h.mp (e ▸ (X.pf hg').chg))).2).1
  have e2 := (X.good.hs a.1 (e1 ▸ b.1)).2
  simp only [List.cons.injEq, and_true] at e2
  have h1 : c.ep g.ht ≤ c.emax := (X.dated _ (X.all hg).1).1
  have h2 : c.ep g'.ht ≤ c.emax := (X.dated _ (X.all hg').1).1
  have := emax_32 c
  have := num_inj (by omega) (by omega) e2.2
  exact d.2 (by omega) _ List.mem_cons_self (e ▸ List.mem_cons_self)
theorem pw_or {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | _ :: _, .cons h t, a, ha, b, hb => by
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · exact .inl rfl
    · exact .inr (.inl (h _ mb))
    · exact .inr (.inr (h _ ma))
    · exact pw_or t a ma b mb
/-- If each clash has a lower one, there is none. -/
theorem descent {α : Type} {ht : α → Nat} {R : α → α → Prop} (sy : ∀ a b, R a b → R b a) {P : List α}
    (H : P.Pairwise fun g g' => R g g' → ∃ u ∈ P, ∃ u' ∈ P, u ≠ u' ∧ R u u' ∧ ht u < ht g ∧ ht u' < ht g') : P.Pairwise fun g g' => ¬ R g g' := by
  have k : ∀ n, ∀ u ∈ P, ∀ u' ∈ P, ht u + ht u' < n → u ≠ u' → ¬ R u u' := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro u hu u' hu' l ne r
      rcases pw_or H u hu u' hu' with e | h | h
      · exact ne e
      · obtain ⟨a, ha, b, hb, n1, n2, _, _⟩ := h r; exact ih a ha b hb (by omega) n1 n2
      · obtain ⟨a, ha, b, hb, n1, n2, _, _⟩ := h (sy _ _ r); exact ih a ha b hb (by omega) n1 n2
  exact H.imp fun h r => let ⟨a, ha, b, hb, n1, n2, _⟩ := h r; k _ a ha b hb (Nat.lt_succ_self _) n1 n2
theorem Ctx.no_in (X : Ctx c E C N r Bk P) : r.ch.all.Pairwise fun a b => a.2.eff.txid.run E = b.2.eff.txid.run E → a.2.eff.ins = [] :=
  (List.pairwise_flatMap.mp X.ids).2.imp_of_mem fun ha hb h e => List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
    h i.id (List.mem_map_of_mem hi) i.id ((X.same_id ha hb e).2 ▸ List.mem_map_of_mem hi) rfl
theorem Ctx.pages (X : Ctx c E C N r Bk P) {R : Nat × Body → Nat × Body → Prop} : r.ch.bodies.Pairwise R ↔ P.Pairwise fun g g' => R (g.ht, g.b) (g'.ht, g'.b) := by
  rw [← X.map, List.pairwise_map]
/-- A txid that recurs with an action or an output, and no input, spends one note twice. -/
theorem Ctx.again (X : Ctx c E C N r Bk P) {g g' : Page} (hg : g ∈ P) (hg' : g' ∈ P) (e : g.b.eff.txid.run E = g'.b.eff.txid.run E) (h0 : g.b.eff.ins = [])
    (h1 : g.b.eff.outs ≠ [] ∨ g.b.eff.rks ≠ []) : ∃ x ∈ g.spent, ∃ x' ∈ g'.spent, x.1 = x'.1 := by
  obtain ⟨t, _, ht, ho⟩ := X.txok _ (X.all hg).1
  have h2 := (tx_facts ho).2.2.2.2.2.1
  rw [ht] at h2
  replace h2 : 0 < g.b.eff.vb + g.b.fee := h2 h1 h0
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil g.spent fun z => by
    have h3 := (X.pf hg).bal; have := worth_nonneg (l := g.made c); rw [z, show worth [] = 0 from rfl] at h3; omega
  obtain ⟨y, hy, hs, rfl⟩ := mem_spent.mp hx
  obtain ⟨w, hw, h3, _⟩ := (X.pf hg).rks.left y hy
  obtain ⟨y', hy', h4, _⟩ := (X.pf hg').rks.right w ((show g.b.eff.rks = g'.b.eff.rks from (congrArg Eff.rks (X.same_id (X.all hg).1 (X.all hg').1 e).1 :)) ▸ hw)
  obtain ⟨e1, _, _, _, e2⟩ := act_inj X.good h3 h4
  exact ⟨_, hx, _, mem_spent.mpr ⟨y', hy', e1 ▸ hs, rfl⟩, e2 hs⟩
/-- No note is made in two bundles: else its txid recurs, so a lower note is. -/
theorem Ctx.sole (X : Ctx c E C N r Bk P) : P.Pairwise fun g g' => ¬ ∃ x ∈ g.made c, ∃ x' ∈ g'.made c, x.1 = x'.1 := by
  refine descent (ht := (·.ht)) (fun _ _ ⟨x, a, y, b, e⟩ => ⟨y, b, x, a, e.symm⟩) ((((X.pages.mp (X.no_in.sublist List.filter_sublist)).and
    (X.pages.mp (List.pairwise_map.mp X.chg_once))).and (List.pairwise_flatMap.mp X.spent_nodup).2).imp_of_mem fun {g g'} hg hg' ⟨⟨h1, h2⟩, h3⟩ ⟨x, a, y, b, e⟩ => ?_)
  have F := X.pf hg; have F' := X.pf hg'
  have t : g.b.eff.txid.run E = g'.b.eff.txid.run E := by rw [F.t.1.1, F'.t.1.1, ← F.t.2 x a, ← F'.t.2 y b, e]
  by_cases z : g.b.eff.rks = []
  · have k : ∀ {g : Page} {x}, PageF c E C g → g.b.eff.rks = [] → x ∈ g.made c → Ok E C x.1.cm g.b.chg := fun F z a =>
      (mem_made.mp a).2.elim (· ▸ F.chg) fun ⟨y, hy, _⟩ => by obtain ⟨_, hw, _⟩ := F.rks.left y hy; rw [z] at hw; cases hw
    exact (h2 ((k F z a).fn (e ▸ k F' ((show g.b.eff.rks = g'.b.eff.rks from (congrArg Eff.rks (X.same_id (X.all hg).1 (X.all hg').1 t).1 :)) ▸ z) b))).elim
  · obtain ⟨s, hs, s', hs', q⟩ := X.again hg hg' t (h1 t) (.inr z)
    obtain ⟨u, hu, l, m⟩ := X.source hg hs
    obtain ⟨u', hu', l', m'⟩ := X.source hg' hs'
    exact ⟨u, hu, u', hu', fun k => h3 s hs s' hs' (Prod.ext q ((mem_made.mp m).1.trans (k ▸ (mem_made.mp m').1.symm))), ⟨s, m, s', m', q⟩, l, l'⟩
theorem Ctx.made1 (X : Ctx c E C N r Bk P) : ((P.flatMap (·.made c)).map (·.1)).Nodup :=
  List.pairwise_map.mpr (List.pairwise_flatMap.mpr ⟨fun _ hg => ((X.pf hg).made_nodup (X.nodup hg)).imp_of_mem fun a b n e =>
    n (Prod.ext e ((mem_made.mp a).1.trans (mem_made.mp b).1.symm)), X.sole.imp fun n x a y b e => n ⟨x, a, y, b, e⟩⟩)
theorem pool_eq : ∀ {P : List Page}, (∀ g ∈ P, PageF c E C g) →
    -((P.map fun g => (g.ht, g.b)).map fun b => b.2.eff.vb + (b.2.fee : Int)).sum = worth (P.flatMap (·.made c)) - worth (P.flatMap (·.spent))
  | [], _ => rfl
  | g :: P, h => by
    have h1 := pool_eq fun g hg => h g (List.mem_cons_of_mem _ hg)
    have h2 := (h g List.mem_cons_self).bal
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, worth_append] at h1 ⊢; omega
theorem Ctx.pool (X : Ctx c E C N r Bk P) : r.ch.pool = worth (P.flatMap (·.made c)) - worth (P.flatMap (·.spent)) := by
  rw [Chain.pool, ← X.map]; exact pool_eq fun g hg => X.pf hg
theorem Ctx.sub (X : Ctx c E C N r Bk P) : P.flatMap (·.spent) ⊆ P.flatMap (·.made c) := fun _ hx =>
  let ⟨_, hg, h1⟩ := List.mem_flatMap.mp hx; let ⟨g', hg', _, h2⟩ := X.source hg h1; List.mem_flatMap.mpr ⟨g', hg', h2⟩
theorem Ctx.spent1 (X : Ctx c E C N r Bk P) : ((P.flatMap (·.spent)).map (·.1)).Nodup :=
  List.pairwise_map.mpr (X.spent_nodup.imp_of_mem fun a b n e =>
    (pw_or (List.pairwise_map.mp X.made1) _ (X.sub a) _ (X.sub b)).elim n fun k => k.elim (· e) (· e.symm))
theorem Ctx.fresh (X : Ctx c E C N r Bk P) :
    r.ch.all.Pairwise fun x y => x.2.eff.txid.run E = y.2.eff.txid.run E → x.2.eff.rks = [] ∧ x.2.eff.ins = [] ∧ x.2.eff.outs = [] := by
  have h1 : r.ch.bodies.Pairwise fun x y => x.2.eff.txid.run E = y.2.eff.txid.run E → x.2.eff.ins = [] → ¬ (x.2.eff.outs ≠ [] ∨ x.2.eff.rks ≠ []) :=
    X.pages.mpr ((List.pairwise_flatMap.mp (List.pairwise_map.mp X.spent1)).2.imp_of_mem fun hg hg' h e i n => let ⟨x, a, y, b, q⟩ := X.again hg hg' e i n; h x a y b q)
  refine ((List.pairwise_filter.mp h1).and X.no_in).imp_of_mem fun {a b} ha hb ⟨h2, h3⟩ e => ?_
  have k : ¬ (a.2.eff.outs ≠ [] ∨ a.2.eff.rks ≠ []) := fun n => by
    obtain ⟨t, id, ht, ho⟩ := X.txok a ha
    obtain ⟨f0, _, _, _, f1, f2, _⟩ := tx_facts ho
    rw [ht] at f0 f1 f2
    cases ho : a.2.eff.on
    · have := (txid_wf f0).2.1 ((txid_wf f0).2.2.2.2 ho).1
      have := f1 ho; have := f2 n (h3 e); omega
    · exact h2 ho ((show a.2.eff.on = b.2.eff.on from (congrArg Eff.on (X.same_id ha hb e).1 :)) ▸ ho) e (h3 e) n
  exact ⟨Classical.byContradiction fun n => k (.inr n), h3 e, Classical.byContradiction fun n => k (.inl n)⟩
theorem len_le_one {α : Type} : ∀ {l : List α}, l.Pairwise (fun _ _ => False) → l.length ≤ 1
  | [], _ => by simp
  | [_], _ => by simp
  | _ :: b :: _, h => ((List.pairwise_cons.mp h).1 b List.mem_cons_self).elim
theorem Ctx.look (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) : x.o.v ≤ MAX ∧ Ok E C x.o.cm x.cm ∧
    ∃ mk, Ok E C (master x.o x.ak x.nk) mk ∧ All2 (fun f w => Ok E C (nf mk f) w) (List.range (c.ep r.ch.len + 2)) x.nfs := by
  obtain ⟨hd, h1⟩ := X.looks x hx
  simp only [Held.look, ok_bind, ok_need, ok_pure, ok_mapM] at h1
  obtain ⟨_, h1, _, h2, mk, h3, _, h4, rfl⟩ := h1
  exact ⟨h1, h2, mk, h3, h4⟩
theorem Ctx.filed_iff (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) : x.filed c r ↔ x.id ∈ P.flatMap (·.made c) := by
  obtain ⟨h1, h2, _⟩ := X.look hx
  simp only [Look.filed, List.any_eq_true, decide_eq_true_eq, List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, he, hw⟩
    obtain ⟨g, hg, rfl⟩ := X.page hb
    exact ⟨g, hg, (show x.id = (x.o, c.ep g.ht) from Prod.ext rfl he.symm) ▸ (X.pf hg).made X.good h1 h2 hw⟩
  · rintro ⟨g, hg, h3⟩
    obtain ⟨h4, cm, h5, h6⟩ := (X.pf hg).of_made h3
    exact ⟨_, X.body hg, h4.symm, h6.fn h2 ▸ h5⟩
theorem Ctx.hit_of (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) {g : Page} (hg : g ∈ P) (h1 : x.o ∈ g.spent.map (·.1)) : x.hit g.b := by
  obtain ⟨_, _, mk, h2, h3⟩ := X.look hx
  obtain ⟨_, h0, e1⟩ := List.mem_map.mp h1
  obtain ⟨y, hy, hs, rfl⟩ := mem_spent.mp h0
  obtain ⟨_, cm, mk', S, _⟩ := X.src _ hg _ hy hs
  cases master_fn X.good S.master ((show y.o = x.o from e1) ▸ h2)
  have a1 := ((X.pf hg).age _ hy hs).1
  have m1 := ep_mono (c := c) (Nat.le_of_lt (X.ht.2 _ (X.all hg).1))
  obtain ⟨w, hw, h4, _⟩ := h3.left y.e (List.mem_range.mpr (by simp only at m1; omega))
  simp only [Look.hit, List.any_eq_true, decide_eq_true_eq]
  exact ⟨w, (X.pf hg).words.mpr (.inr ⟨y, hy, ((X.pf hg).shows hy hs S.master (Nat.le_refl _) (Nat.le_succ _)).2 h4⟩), hw⟩
/-- A line that shows a nullifier of x spends x. -/
theorem Ctx.line_hit (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) {g : Page} (hg : g ∈ P) {y : Line} (hy : y ∈ g.lines) {w : W}
    (h1 : Wd c E C y w) (h2 : w ∈ x.nfs) : y.spend = true ∧ y.o = x.o := by
  obtain ⟨h0, _, mk, h3, h4⟩ := X.look hx
  obtain ⟨f, _, h5, _⟩ := h4.right w h2
  rcases h1.kind with ⟨hs, mk', f', h6, h7⟩ | ⟨_, h6 | h6⟩
  · have e := (X.good.hs h7 (ok_h.mp h5)).2
    simp only [List.cons.injEq] at e
    exact ⟨hs, master_inj X.good ((X.pf hg).wf hy) h0 (e.1 ▸ h6) h3⟩
  · cases (X.good.hs (ok_h.mp h6) (ok_h.mp h5)).1
  · cases (X.good.hs h6 (ok_h.mp h5)).1
theorem Ctx.of_hit (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) {g : Page} (hg : g ∈ P) (h1 : x.hit g.b) :
    ∃ y ∈ g.lines, y.spend = true ∧ y.o = x.o := by
  simp only [Look.hit, List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨w, hw, h2⟩ := h1
  rcases (X.pf hg).words.mp hw with rfl | ⟨y, hy, h3⟩
  · obtain ⟨_, _, mk, _, h4⟩ := X.look hx
    obtain ⟨f, _, h5, _⟩ := h4.right _ h2
    cases (X.good.hs (ok_h.mp (X.pf hg).chg) (ok_h.mp h5)).1
  · exact ⟨y, hy, X.line_hit hx hg hy h3 h2⟩
theorem Ctx.sup (X : Ctx c E C N r Bk P) :
    worth ((r.looks.filter fun x => x.filed c r ∧ r.ch.bodies.all (!x.hit ·.2)).map (·.id)).eraseDups ≤ r.ch.pool := by
  generalize hU : ((r.looks.filter fun x => x.filed c r ∧ r.ch.bodies.all (!x.hit ·.2)).map (·.id)).eraseDups = U
  have hm : ∀ u ∈ U, u ∈ P.flatMap (·.made c) ∧ u ∉ P.flatMap (·.spent) := fun u hu => by
    rw [← hU, List.mem_eraseDups] at hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hx, h1⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq, List.all_eq_true] at h1
    refine ⟨(X.filed_iff hx).mp h1.1, fun h2 => ?_⟩
    obtain ⟨g, hg, h2⟩ := List.mem_flatMap.mp h2
    have := h1.2 _ (X.body hg)
    simp [X.hit_of hx hg (List.mem_map_of_mem h2)] at this
  have := worth_le (l := U ++ P.flatMap (·.spent)) (m := P.flatMap (·.made c))
    (List.nodup_append.mpr ⟨hU ▸ nodup_eraseDups _, X.spent_nodup, fun a ha b hb e => (hm a ha).2 (e ▸ hb)⟩)
    (List.append_subset.mpr ⟨fun u hu => (hm u hu).1, X.sub⟩)
  rw [worth_append] at this; rw [X.pool]; omega
theorem All2.append {α β : Type} {R : α → β → Prop} {l' m'} (h : All2 R l' m') : ∀ {l m}, All2 R l m → All2 R (l ++ l') (m ++ m')
  | _, _, .nil => h
  | _, _, .cons h1 h2 => .cons h1 (h.append h2)
theorem All2.mapl {α β γ : Type} {R : γ → β → Prop} {f : α → γ} : ∀ {l m}, All2 (fun a b => R (f a) b) l m → All2 R (l.map f) m
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons h1 h2.mapl
theorem lines_pairs : ∀ {P : List Page}, (∀ g ∈ P, PageF c E C g) →
    All2 (fun a p => ∀ w, Wd c E C a.2 w ↔ w = p.1 ∨ w = p.2) (allLines P) ((P.map fun g => (g.ht, g.b)).flatMap (·.2.pairs))
  | [], _ => .nil
  | g :: _, h => (lines_pairs fun g hg => h g (List.mem_cons_of_mem _ hg)).append (All2.mapl (h g List.mem_cons_self).prs)
theorem Ctx.dbl (X : Ctx c E C N r Bk P) {x : Look} (hx : x ∈ r.looks) :
    ((r.ch.bodies.flatMap (·.2.pairs)).filter fun p => p.1 ∈ x.nfs ∨ p.2 ∈ x.nfs).length ≤ 1 := by
  have h1 : (allLines P).Pairwise fun a b => ∀ w ∈ x.nfs, ∀ w' ∈ x.nfs, Wd c E C a.2 w → ¬ Wd c E C b.2 w' :=
    (List.pairwise_filter.mp (List.pairwise_map.mp (List.pairwise_map.mp (spent_eq P ▸ X.spent1)))).imp_of_mem fun {a b} ha hb h w hw w' hw' h2 h3 => by
      obtain ⟨a1, a2⟩ := X.line_hit hx (mem_lines.mp ha).1 (mem_lines.mp ha).2 h2 hw
      obtain ⟨b1, b2⟩ := X.line_hit hx (mem_lines.mp hb).1 (mem_lines.mp hb).2 h3 hw'
      exact h a1 b1 (a2.trans b2.symm)
  rw [← X.map]
  refine len_le_one (List.pairwise_filter.mpr ((lines_pairs fun g hg => X.pf hg).pairwise (fun a a' p p' h2 h3 h4 h5 h6 => ?_) h1))
  simp only [decide_eq_true_eq] at h5 h6
  rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> exact h4 _ h5 _ h6 ((h2 _).mpr (by simp)) ((h3 _).mpr (by simp))
theorem funds_ok (c : Cfg) : FundsOK c := fun _ _ _ _ _ _ X =>
  { pagesOk := ⟨X.map, fun g hg => (X.ok g hg).spelled⟩
    once := ⟨X.made1, X.spent1, fun _ hg _ hx => X.source hg hx⟩
    pool := ⟨X.pool, by have := worth_le X.spent_nodup X.sub; rw [X.pool]; omega⟩
    clear := ⟨fun b hb => let ⟨_, _, h1, h2⟩ := X.txok b hb; h1 ▸ tx_clear h2, X.ids⟩
    dated := ⟨fun b hb => (X.dated b hb).2, X.chg_once⟩
    sup := X.sup
    named := fun _ hx => ⟨X.filed_iff hx, len_le_one (List.pairwise_filter.mpr (X.pages.mpr (X.sole.imp_of_mem fun hg hg' n a b => let ⟨v, k, _⟩ := X.look hx
      n ⟨_, (X.pf hg).made X.good v k (of_decide_eq_true a), _, (X.pf hg').made X.good v k (of_decide_eq_true b), rfl⟩))),
      fun _ hg => ⟨fun h => let ⟨y, hy, h1, h2⟩ := X.of_hit hx hg h; List.mem_map.mpr ⟨_, mem_spent.mpr ⟨y, hy, h1, rfl⟩, h2⟩, X.hit_of hx hg⟩⟩
    dbl := fun _ hx => X.dbl hx
    fresh := X.fresh
    change := fun _ hg => ⟨(X.pf hg).pk, by have := (X.pf hg).chg'.1; have := (X.pf hg).fee.1; omega⟩
    sole := ⟨fun g hg x hx w hw => by
      obtain ⟨_, cm, m, k⟩ := (X.pf hg).of_made hx
      cases k.1.symm.trans hw
      have v : x.1.v ≤ MAX := by
        obtain ⟨_, e | ⟨y, hy, _, e⟩⟩ := mem_made.mp hx
        · have := (X.pf hg).chg'.1; have := (X.pf hg).fee.2; rw [e]; omega
        · exact e ▸ (X.pf hg).wf hy
      refine Nat.le_antisymm (len_le_one (List.pairwise_filter.mpr (X.pages.mpr (X.sole.imp_of_mem fun hg hg' n a b =>
        n ⟨_, (X.pf hg).made X.good v k (of_decide_eq_true a), _, (X.pf hg').made X.good v k (of_decide_eq_true b), rfl⟩))))
        (List.length_pos_of_mem (List.mem_filter.mpr ⟨X.map ▸ List.mem_map_of_mem hg, decide_eq_true m⟩)), X.window.2⟩ }
end PrimeDesign
#print axioms PrimeDesign.funds_ok
#print axioms PrimeDesign.safe_of
