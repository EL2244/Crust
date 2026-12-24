import Proofs.SafetyTheorem
import Proofs.RomRules
import LedgerSpec.LaterKeys
/-! Unblocked, Keys, Calm, Dated. -/
namespace PrimeDesign
variable {hist : Cfg → Hist} {c : Cfg} {E : Env} {C : Ev → Prop}
theorem unblocked_of (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Unblocked hist := fun c E acc bs D N r hc hw hx p hp y hy _ so fee e ws hn => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => Classical.or_iff_not_imp_left.mpr fun n3 b hb w hm hb' => ?_
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (step_ok c _ hc) (good_of n1 n2) ((ok_self hw).mono fun _ => List.mem_append_left _) hx
  obtain ⟨g, hg, rfl⟩ := X.page hb
  have F := X.pf hg
  have k := (AuthorityProofs.pr X hp).lk.2 y hy
  have m := (List.of_mem_zip hy).1
  suffices h : y.1 ∈ g.b.eff.links from let ⟨q, a, b, d, e, _⟩ := AuthorityProofs.twin X n3 hg hp so m k h; ⟨q, a, b, d, e⟩
  replace hn := (ok_self hn).mono fun _ => List.mem_append_right ((world c (hist c) acc bs D N).log E)
  generalize (world c (hist c) acc bs D N).log E ++ _ = L at *
  simp only [Item.news, Note.change, ok_ite, ok_bind, ok_pure, ok_h] at hn
  obtain ⟨t, ht, hn⟩ := hn
  have A : ∀ o : Note, o.v ≤ MAX → o.psi = t → Ok E (· ∈ L) o.cm w → y.1 ∈ g.b.eff.links := fun o h1 h2 h3 => by
    have e := congrArg Eff.links (txid_inj X.good ht ((h2.symm.trans (F.t.2 _ (F.made X.good h1 h3 hb'))) ▸ F.t.1)).1
    exact (show p.eff.links = g.b.eff.links from e) ▸ (AuthorityProofs.pr X hp).sub m
  obtain ⟨_, _, ⟨_, _, rfl⟩, _, h2, rfl⟩ | ⟨nf, _, h2, _, h3, rfl⟩ := hn
  · cases List.mem_singleton.mp hm
    exact A _ (Nat.le_trans (Nat.sub_le _ _) k.v) rfl h2
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact A (y.2.o.at t) k.v rfl h2
    cases List.mem_singleton.mp hm
    rcases F.words.mp hb' with e | ⟨u, hu, h4⟩
    · cases (X.good.hs h3 (e ▸ ok_h.mp F.chg)).1
    rcases h4.kind with ⟨_, _, _, _, h4⟩ | ⟨us, h4 | h4⟩
    · cases (X.good.hs h3 h4).1
    · cases (X.good.hs h3 (ok_h.mp h4)).1
    · obtain ⟨z, hz⟩ := AuthorityProofs.zip_mem' (l := g.b.eff.rks) (Nat.le_of_eq F.rks.len) hu
      have := (X.good.hs h4 h3).2
      rw [(F.pad _ hz).resolve_left (by simp [us])] at this
      simp only [List.cons.injEq] at this
      have j : y.1 = (false, z) := Prod.ext (by simpa [nf] using k.kind) this.2.2.2.1.symm
      simp [j, Eff.links, (X.all hg).2, (List.of_mem_zip hz).1]
theorem le_block {Hi : Hist} {acc} (v s) : Le (block c Hi acc v s) (block c Hi all v s) := by
  have h1 : ∀ s ht cov t, Le (stamp c Hi acc s ht cov t) (stamp c Hi (fun _ _ _ => true) s ht cov t) := by
    intros; simp only [stamp]; le_go
  unfold all; simp only [block]; le_go
theorem block_owed {Hi : Hist} {acc v s u} (h2 : Ok E C (block c Hi acc v s) u) : u.ch.len = v.ch.len + 1 ∧
    u.ch.all = v.ch.all ++ ((parse s).getD []).map (fun t => (v.ch.len, t.body)) ∧ ∃ l, u.owed = v.owed ++ l ∧
      ∀ o ∈ l, ∃ t ∈ (parse s).getD [], ∃ z ∈ t.stamp, acc o.1 o.2 z.proof = true := by
  simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h2
  obtain ⟨txs, hp, ids, _, _, _, r, hr, st, _, rfl⟩ := h2
  refine ⟨rfl, by rw [hp]; rfl, _, rfl, fun o m => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m
  obtain ⟨x, hx, h6, _⟩ := hr.right y hy
  obtain ⟨t, ht, h7⟩ := List.mem_filterMap.mp hx
  obtain ⟨z, h8, rfl⟩ := Option.map_eq_some_iff.mp h7
  simp only [stamp, ok_bind, ok_get, ok_need, ok_pure] at h6
  obtain ⟨_, _, _, _, _, _, _, _, _, h9, rfl⟩ := h6
  exact ⟨t, by rw [hp]; exact ht, z, h8, h9.2.2.2.2.2⟩
theorem later_ok {Hi : Hist} {sch : Nat → Nat × Nat} {br : Str → Nat} {acc : Nat → W → W → Str → Bool} {C'} : ∀ {bs : List Str} {x x' : View Hi × List (Nat × W × W)} {v'},
    Ok E C (bs.foldlM (fun (x : View Hi × List (Nat × W × W)) s => do
      let k := sch x.1.ch.len; let v ← block c Hi (acc k.1) x.1 s; need (∀ b ∈ v.ch.all.drop x.1.ch.all.length, br b.2.eff.rest = k.2)
      pure (v, x.2 ++ (v.owed.drop x.1.owed.length).map (k.1, ·))) x) x' → Ok E C' (bs.foldlM (block c Hi all) x.1) v' → x.2 ⊆ x'.2 ∧
    (∀ b ∈ v'.ch.all, b ∈ x.1.ch.all ∨ br b.2.eff.rest = (sch b.1).2) ∧ ∀ s ∈ v'.owed, s ∈ x.1.owed ∨ ∃ k, (k, s) ∈ x'.2 ∧
      ∃ t ∈ (bs.zipIdx x.1.ch.len).flatMap fun b => ((parse b.1).getD []).map (b.2, ·), ∃ z ∈ t.2.stamp, acc k s.1 s.2 z.proof = true
  | [], _, _, _, h1, h2 => by
    cases ok_foldlM_nil.mp h1; cases ok_foldlM_nil.mp h2; exact ⟨fun _ h => h, fun _ => .inl, fun _ => .inl⟩
  | s :: bs, x, x', v', h1, h2 => by
    simp only [ok_foldlM_cons, ok_bind, ok_need, ok_pure] at h1 h2
    obtain ⟨_, ⟨u, a1, _, a2, rfl⟩, h1⟩ := h1
    obtain ⟨u', a3, h2⟩ := h2
    cases a3.1.symm.trans (le_block _ _ E _ a1.1).1
    obtain ⟨b1, b2, b3⟩ := later_ok h1 h2
    obtain ⟨c1, c2, l, c3, c4⟩ := block_owed a1
    simp only [c1, c2, c3, List.drop_left, List.mem_append] at a2 b1 b2 b3
    refine ⟨fun _ h => b1 (List.mem_append_left _ h), fun b hb => ?_, fun o ho => ?_⟩
    · rcases b2 b hb with (h | h) | h
      · exact .inl h
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h; exact .inr (a2 _ h)
      · exact .inr h
    · rw [List.zipIdx_cons, List.flatMap_cons]
      rcases b3 o ho with (h | h) | ⟨k, h, t, ht, m⟩
      · exact .inl h
      · obtain ⟨t, ht, m⟩ := c4 o h
        exact .inr ⟨_, b1 (List.mem_append_right _ (List.mem_map_of_mem h)), _, List.mem_append_left _ (List.mem_map_of_mem ht), m⟩
      · exact .inr ⟨k, h, t, List.mem_append_right _ ht, m⟩
theorem keys_of (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Keys hist := fun c E sch br acc bs Ds N r ow got hc hl hg hw hx => by
  intro L
  replace hl := ok_self hl
  replace hw : Ok E (· ∈ L) _ r := (ok_self hw).mono fun _ => List.mem_append_left _
  replace hg : Ok E (· ∈ L) _ got := (ok_self hg).mono fun _ => List.mem_append_right _
  clear_value L
  obtain ⟨i, a1, h2⟩ := ok_bind.mp hl
  obtain ⟨x, h3, a2⟩ := ok_bind.mp h2
  cases ok_pure.mp a2
  have hw' := hw
  simp only [world, validate, ok_bind, ok_pure] at hw'
  obtain ⟨v, ⟨_, a3, hv⟩, _, _, _, _, _, _, _, _, rfl⟩ := hw'
  cases a3.fn a1
  obtain ⟨_, b2, b3⟩ := later_ok (sch := sch) (br := br) (acc := acc) (x := (_, [])) h3 hv
  refine ⟨fun p _ b hb e => e ▸ (b2 b hb).resolve_left nofun, Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => ?_⟩
  obtain ⟨Bk, P, X⟩ := ctx_of' (h1 c hc) (step_ok c _ hc) (good_of n1 n2) hw fun s hs => by
    obtain ⟨k, m, t, ht, z, hz, h⟩ := (b3 s hs).resolve_left nofun
    have := hx _ m t ht z hz h
    rw [List.getD_eq_getElem?_getD] at this
    cases e : got[k]? <;> rw [e] at this
    · cases this
    obtain ⟨D, _, q, _⟩ := (ok_mapM.mp hg).right _ (List.mem_of_getElem? e)
    obtain ⟨obs, q1, q2⟩ := ok_bind.mp q
    cases ok_pure.mp q2; exact ⟨D, obs, q1, this⟩
  have f := funds_ok c _ _ _ _ _ _ X
  have k := AuthorityProofs.kept_ok c _ _ _ _ _ _ X f
  exact ⟨P, f, k, (Classical.em _).imp id (AuthorityProofs.auth_ok c _ _ _ _ _ _ X f k)⟩
theorem calm_of (S : ∀ c, SyH c (hist c)) : Calm hist := fun c E acc bs D N x ⟨l, l', m, n⟩ => by
  obtain ⟨_, _, _, ⟨_, o⟩, _⟩ := (sy_world (S c) _ _ _ _).out _ _ _ m
  rw [x] at o; cases o
theorem dated_of (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Dated hist := fun c E acc bs D N r hc hw hx => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 p hp n hn b hb e => ?_
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (step_ok c _ hc) (good_of n1 n2) (ok_self hw) hx
  have Q := AuthorityProofs.pr X hp
  cases on : p.eff.on <;> simp only [Shown.last, on, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Option.mem_def] at hn
  · have := (X.dated b hb).2
    rw [← e] at this; split at hn <;> cases hn; omega
  obtain ⟨g, hg, rfl⟩ := X.page (List.mem_filter.mpr ⟨hb, e ▸ on⟩)
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
  have top : ∀ w ∈ p.eff.links, w.1 = true → w = (true, g.b.eff.fcw) := fun w m t => by
    simp only [Eff.links, on, ite_true, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨_, _, rfl⟩
    · rw [e]
    · cases t
  have : c.ep g.ht ≤ k + 1 := by
    rcases List.mem_append.mp (List.mem_of_find?_eq_some hk) with m0 | m0 <;> obtain ⟨y, m, rfl⟩ := List.mem_map.mp m0 <;> obtain ⟨m1, m2⟩ := List.mem_filter.mp m
    · obtain ⟨w, a1, a2, _, a3⟩ := Q.all.left y m1
      exact (AuthorityProofs.cancel X hg hp).1 _ a3 (top _ (Q.sub a1) (a2.kind.mpr (of_decide_eq_true m2)))
    · exact (AuthorityProofs.cancel X hg hp).2 _ m1 (top _ (Q.far _ m1).2 ((AuthorityProofs.far_open Q m1).1.trans m2))
  have a := Nat.lt_div_mul_add (a := g.ht) (Nat.two_pow_pos c.lgE)
  have b := Nat.mul_le_mul_right (2 ^ c.lgE) (Nat.succ_le_succ this)
  rw [Cfg.ep, Nat.succ_mul] at b
  show g.ht ≤ (k + 1).succ * _ - 1
  omega
end PrimeDesign
