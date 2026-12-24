import Proofs.PageWords
import Proofs.Validator
/-! All that a run of world gives, as one structure. -/
namespace PrimeDesign
variable (c : Cfg) (E : Env) (C : Ev → Prop)
structure Ctx (N : Named) (r : Res) (Bk : List Blk) (P : List Page) : Prop where
  good : Good E C
  map : P.map (fun g => (g.ht, g.b)) = r.ch.bodies
  ok : ∀ g ∈ P, Ok E C (g.ok c) ()
  src : ∀ g ∈ P, ∀ y ∈ g.lines, y.spend → Src c E C Bk y g.ht
  appr : ∀ g ∈ P, ∃ m, Ok E C g.b.eff.m m ∧ Covered E C m ((true, g.b.eff.fcw) :: g.b.eff.rks.map (false, ·))
  ht : r.ch.all.Pairwise (·.1 ≤ ·.1) ∧ ∀ b ∈ r.ch.all, b.1 < r.ch.len
  filed : ∀ t x, Filed Bk t x ↔ ∃ b ∈ r.ch.bodies, b.1 = t ∧ x ∈ b.2.words
  window : r.ch.bodies.Pairwise (fun b b' => c.ep b'.1 ≤ c.ep b.1 + 1 → ∀ w ∈ b.2.words, w ∉ b'.2.words) ∧ ∀ b ∈ r.ch.bodies, b.2.words.Nodup
  txok : ∀ b ∈ r.ch.all, ∃ (t : Tx) (id : W), t.body = b.2 ∧ Ok E C t.ok id
  ids : (r.ch.all.flatMap fun b => b.2.eff.ins.map (·.id)).Nodup
  shown : ∀ p ∈ r.shown, ∃ s wh G x seen far, Ok E C (press s wh G x seen far) p
  pks : ∀ x, x ∈ r.pks → (∃ i z, Ok E C (x.1.addr i) z ∧ z.2.2 = x.2) ∨ ∃ p ∈ r.shown, ∃ y ∈ p.grp.items, y.own ≠ none ∧ x = (p.grp.acct, y.o.pk)
  pks' : ∀ p ∈ r.shown, ∀ y ∈ p.grp.items, y.own ≠ none → (p.grp.acct, y.o.pk) ∈ r.pks
  looks : ∀ x ∈ r.looks, ∃ hd : Held, Ok E C (hd.look (c.ep r.ch.len + 2)) x
  dated : ∀ b ∈ r.ch.all, c.ep b.1 ≤ c.emax ∧ (b.2.eff.exp = 0 ∨ b.1 ≤ b.2.eff.exp)
variable {c E C}
theorem emax_32 (c : Cfg) : c.emax < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
theorem blocks_mined {Hi : Hist} {acc} : ∀ {bs : List Str} {v v' : View Hi}, Ok E C (bs.foldlM (block c Hi acc) v) v' →
    let M := (bs.zipIdx v.ch.len).flatMap fun b => ((parse b.1).getD []).map (b.2, ·)
    v'.ch.all = v.ch.all ++ M.map (fun t => (t.1, t.2.body)) ∧ ∀ s ∈ v'.owed, s ∈ v.owed ∨ ∃ t ∈ M, ∃ z ∈ t.2.stamp, acc s.1 s.2 z.proof = true
  | [], _, _, h1 => ok_foldlM_nil.mp h1 ▸ ⟨by simp, fun _ h => .inl h⟩
  | s :: bs, v, v', h1 => by
    obtain ⟨u, h2, h3⟩ := ok_foldlM_cons.mp h1
    obtain ⟨h4, h5⟩ := blocks_mined h3
    simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h2
    obtain ⟨txs, hp, ids, _, _, _, r, hr, st, _, rfl⟩ := h2
    simp only [List.zipIdx_cons, List.flatMap_cons, hp, Option.getD_some, List.map_append, List.map_map, List.mem_append] at h4 h5 ⊢
    refine ⟨by rw [h4, List.append_assoc]; rfl, fun o ho => (h5 o ho).elim (fun m => m.imp id fun m => ?_) fun ⟨t, ht, m⟩ => .inr ⟨t, .inr ht, m⟩⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m
    obtain ⟨x, hx, h6, _⟩ := hr.right y hy
    obtain ⟨t, ht, h7⟩ := List.mem_filterMap.mp hx
    obtain ⟨z, h8, rfl⟩ := Option.map_eq_some_iff.mp h7
    simp only [stamp, ok_bind, ok_get, ok_need, ok_pure] at h6
    obtain ⟨_, _, _, _, _, _, _, _, _, h9, rfl⟩ := h6
    exact ⟨_, .inl (List.mem_map.mpr ⟨t, ht, rfl⟩), z, h8, h9.2.2.2.2.2⟩
theorem world_mined {Hi : Hist} {acc bs D N r} (hw : Ok E C (world c Hi acc bs D N) r) :
    r.ch.all = (mined bs).map (fun t => (t.1, t.2.body)) ∧ (Extracted r acc bs → ∀ s ∈ r.owed, s ∈ r.got) := by
  simp only [world, validate, ok_bind, ok_pure] at hw
  obtain ⟨v, ⟨_, _, hv⟩, _, _, _, _, _, _, _, _, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := blocks_mined hv
  exact ⟨h1, fun hx s hs => (h2 s hs).elim nofun fun ⟨t, ht, z, hz, h3⟩ => hx s hs t ht z hz h3⟩
theorem ctx_of' {Hi : Hist} (h1 : HistOK c Hi) (h2 : StepOK c Hi) (G : Good E C) {acc bs D N r} (hw : Ok E C (world c Hi acc bs D N) r)
    (hx : ∀ s ∈ r.owed, ∃ (D : Dag Hi) (obs : _), Ok E C (eval c D) obs ∧ s ∈ obs.filterMap fun | .stamp a Y => some (a, Y) | _ => none) :
    ∃ Bk P, Ctx c E C N r Bk P := by
  simp only [world, ok_bind, ok_pure, ok_mapM] at hw
  obtain ⟨v, hv, obs, hobs, shown, hs, pks, hp, looks, hl, rfl⟩ := hw
  obtain ⟨Bk, A⟩ := node_ok c Hi E C acc bs v hv
  obtain ⟨At, Inv, La⟩ := h1 E C G Bk _ A.run
  have pg : ∀ b ∈ v.ch.bodies, Paged c E C Bk b.2 b.1 b.1 := fun b hb => by
    obtain ⟨a, Y, s, e, ws, w, h3, h4, h5, h6, h7, h8, h9⟩ := A.cov b hb
    have hb' := (List.mem_filter.mp hb).1
    obtain ⟨t, id, ht, ho⟩ := A.txok b hb'
    obtain ⟨_, f1, f2, _⟩ := tx_facts ho
    obtain ⟨a1, a2⟩ := La.adm b.1 s e a (A.len.1 ▸ Nat.le_of_lt (A.ht.2 b hb')) h4 h5
    obtain ⟨D, obs, hobs, hx⟩ := hx _ h3
    obtain ⟨o, ho1, ho2⟩ := List.mem_filterMap.mp hx
    have : o = .stamp a Y := by cases o <;> simp at ho2; rw [ho2.1, ho2.2]
    exact h2 E C Bk At Inv G La D obs hobs a Y ws w b.2 b.1 b.1 e (this ▸ ho1) h7 h8 h9 a1 (Nat.le_refl _)
      (Nat.lt_of_le_of_lt (Nat.le_trans a2 (A.dated b hb').1) (emax_32 c)) a2 h6 (ht ▸ f1) (ht ▸ f2)
  obtain ⟨P, hP⟩ := All2.of_forall pg
  refine ⟨Bk, P, G, ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, A.ht, A.filed, A.window, A.txok, A.ids, fun p hp => ?_, fun x hx => ?_,
    fun p hp y hy ho => ?_, fun x hx => ?_, A.dated⟩
  · simpa using (All2.map_eq (f := fun g : Page => (g.ht, g.b)) (g := id)).mp (hP.flip.imp fun g b h => Prod.ext h.1 h.2.1)
  · obtain ⟨b, _, h, _⟩ := hP.right g hg; exact h.2.2.1
  · obtain ⟨b, _, h, _⟩ := hP.right g hg; exact h.1 ▸ h.2.2.2.1
  · obtain ⟨b, _, h, _⟩ := hP.right g hg; exact h.2.1 ▸ h.2.2.2.2
  · obtain ⟨q, _, h, _⟩ := hs.right p hp; exact ⟨_, _, _, _, _, _, h⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, _, ⟨z, hz, rfl⟩, _⟩ := hp.right x hx; exact .inl ⟨_, z, hz, rfl⟩
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨p, hp, y, (List.mem_filter.mp hy).1, by simpa using (List.mem_filter.mp hy).2, rfl⟩
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simpa using ho⟩, rfl⟩⟩)
  · obtain ⟨q, _, h, _⟩ := hl.right x hx; exact ⟨q, h⟩
theorem ctx_of {Hi : Hist} (h1 : HistOK c Hi) (h2 : StepOK c Hi) (G : Good E C) {acc bs D N r} (hw : Ok E C (world c Hi acc bs D N) r) (hx : Extracted r acc bs) :
    ∃ Bk P, Ctx c E C N r Bk P := ctx_of' h1 h2 G hw fun s hs => by
  replace hx := (world_mined hw).2 hx s hs
  simp only [world, ok_bind, ok_pure] at hw
  obtain ⟨_, _, obs, hobs, _, _, _, _, _, _, rfl⟩ := hw
  exact ⟨D, obs, hobs, hx⟩
theorem good_of {L : List Ev} (h1 : ¬ Pair E L) (h2 : ¬ Slip L) : Good E (· ∈ L) :=
  ⟨fun x y hx hy e => Classical.byContradiction fun n => h1 ⟨x, hx, .inr ⟨y, hy, n, e⟩⟩,
    fun l r hl => Classical.byContradiction fun n => h2 ⟨l, r, hl, n⟩, fun x hx e => h1 ⟨x, hx, .inl e⟩⟩
theorem Ok.spelled {α : Type} {L : List Ev} {p : Pg α} {x : α} (h1 : Ok E (· ∈ L) p x) : Spelled E L p x := ⟨h1.1, fun e he => h1.2 e he⟩
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      exact ⟨by simp [List.mem_eraseDups], ih _ (hn ▸ Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl⟩
variable {N : Named} {r : Res} {Bk : List Blk} {P : List Page}
theorem Ctx.body (X : Ctx c E C N r Bk P) {g : Page} (hg : g ∈ P) : (g.ht, g.b) ∈ r.ch.bodies := X.map ▸ List.mem_map.mpr ⟨g, hg, rfl⟩
theorem Ctx.page (X : Ctx c E C N r Bk P) {b : Nat × Body} (hb : b ∈ r.ch.bodies) : ∃ g ∈ P, (g.ht, g.b) = b := List.mem_map.mp (X.map ▸ hb)
theorem Ctx.all (X : Ctx c E C N r Bk P) {g : Page} (hg : g ∈ P) : (g.ht, g.b) ∈ r.ch.all ∧ g.b.eff.on = true := List.mem_filter.mp (X.body hg)
theorem Ctx.pf (X : Ctx c E C N r Bk P) {g : Page} (hg : g ∈ P) : PageF c E C g := page_f (X.ok g hg)
theorem Ctx.nodup (X : Ctx c E C N r Bk P) {g : Page} (hg : g ∈ P) : g.b.words.Nodup := X.window.2 _ (X.body hg)
theorem Ctx.txid (X : Ctx c E C N r Bk P) {b : Nat × Body} (hb : b ∈ r.ch.all) : ∃ id, Ok E C b.2.eff.txid id :=
  let ⟨_, id, h1, h2⟩ := X.txok b hb; ⟨id, h1 ▸ (tx_facts h2).1⟩
/-- Pages are in chain order, and near pages share no word. -/
theorem Ctx.order (X : Ctx c E C N r Bk P) : P.Pairwise fun g g' => g.ht ≤ g'.ht ∧ (c.ep g'.ht ≤ c.ep g.ht + 1 → ∀ w ∈ g.b.words, w ∉ g'.b.words) := by
  have := (X.ht.1.sublist (List.filter_sublist (p := (·.2.eff.on)))).and X.window.1
  rw [show r.ch.all.filter _ = r.ch.bodies from rfl, ← X.map, List.pairwise_map] at this; exact this
/-- The obligations that the rest of the proof discharges, and the glue. -/
def FundsOK (c : Cfg) : Prop := ∀ E (L : List Ev) N r Bk P, Ctx c E (· ∈ L) N r Bk P → Funds c E L r P
def KeptOK (c : Cfg) : Prop := ∀ E (L : List Ev) N r Bk P, Ctx c E (· ∈ L) N r Bk P → Funds c E L r P → Kept c E r P
def AuthOK (c : Cfg) : Prop := ∀ E (L : List Ev) N r Bk P, Ctx c E (· ∈ L) N r Bk P → Funds c E L r P → Kept c E r P → ¬ Forge L r N.safe → Auth c E L r N.safe P
theorem safe_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) (h2 : ∀ c, c.Ok → StepOK c (hist c)) (h3 : ∀ c, c.Ok → FundsOK c)
    (h4 : ∀ c, c.Ok → KeptOK c) (h5 : ∀ c, c.Ok → AuthOK c) : Safe hist := fun c E acc bs D N r hc hw hx => by
  intro L
  refine ⟨(world_mined (ok_self hw)).1, ?_⟩
  by_cases p : Pair E L; · exact .inl p
  by_cases s : Slip L; · exact .inr (.inl s)
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (h2 c hc) (good_of p s) (ok_self hw) hx
  have f := h3 c hc _ _ _ _ _ _ X
  have k := h4 c hc _ _ _ _ _ _ X f
  exact .inr (.inr ⟨P, f, k, (Classical.em _).imp id (h5 c hc _ _ _ _ _ _ X f k)⟩)
end PrimeDesign
