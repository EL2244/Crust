import Proofs.Sweep
import Proofs.UnblockedKeysDated
import Proofs.Forgets
import LedgerSpec.AllClaims
/-! Owned, CoinsEmpty, CoinsStep, Stands; Stays, Constants. -/
namespace PrimeDesign
open PlanSweep
def Made (s u : List Coin × List Coin) (l : List Body) : Prop := u.2.map (·.2) = s.2.map (·.2) ++ l.flatMap (·.eff.outs) ∧ (s.1 ⊆ s.2 → u.1 ⊆ u.2) ∧
  ∀ k, k ∈ s.1 ∨ k ∈ u.2 ∧ k ∉ s.2 → k ∈ u.1 ∨ ∃ x ∈ l, x.eff.pick [k.1] ≠ []
theorem take_made {E iss s u} {b : List Body × Nat} (h0 : Ok E A (take iss s b) u) : Made s u b.1 := by
  simp only [take, ok_bind, ok_need, ok_pure, ok_h, ok_mapM] at h0
  obtain ⟨z, _, ins, hi, ns, hn, _, _, rfl⟩ := h0
  refine ⟨?_, fun h k m => List.mem_append.mpr ((List.mem_append.mp m).imp_left fun m => h (List.mem_filter.mp m).1), fun k m => ?_⟩
  · rw [List.map_append, List.map_flatten, List.flatMap_def]
    congr 2
    refine All2.map_eq.mp (hn.flip.imp fun n u ⟨_, _, k⟩ => ?_)
    rw [← List.zipIdx_map_fst 0 u.eff.outs]; exact All2.map_eq.mp (k.flip.imp fun _ _ ⟨_, _, e⟩ => e ▸ rfl)
  by_cases c : k ∈ ins
  · obtain ⟨i, n, ⟨_, _, rfl⟩, _⟩ := hi.right k c
    obtain ⟨x, hx, m⟩ := List.mem_flatMap.mp (List.mem_filter.mp n).1
    exact .inr ⟨x, hx, List.ne_nil_of_mem (List.mem_filter.mpr ⟨m, decide_eq_true List.mem_cons_self⟩)⟩
  · exact .inl (List.mem_append.mpr (m.imp (fun m => List.mem_filter.mpr ⟨m, decide_eq_true c⟩) fun m => (List.mem_append.mp m.1).resolve_left m.2))
theorem fold_made {E iss} : ∀ {l : List (List Body × Nat)} {s u}, Ok E A (l.foldlM (take iss) s) u → Made s u (l.flatMap (·.1))
  | [], _, _, h => by cases ok_foldlM_nil.mp h; exact ⟨by simp, id, fun k m => .inl (m.resolve_right fun m => m.2 m.1)⟩
  | b :: l, _, _, h => by
    obtain ⟨t, a, c⟩ := ok_foldlM_cons.mp h
    obtain ⟨a1, a2, a3⟩ := take_made a
    obtain ⟨c1, c2, c3⟩ := fold_made c
    refine ⟨by rw [c1, a1, List.flatMap_cons, List.flatMap_append, List.append_assoc], c2 ∘ a2, fun k m => ?_⟩
    have up := fun h => (c3 k h).imp_right (c := ∃ x : Body, x ∈ b.1 ++ l.flatMap Prod.fst ∧ x.eff.pick [k.1] ≠ []) fun ⟨x, hx, e⟩ => ⟨x, List.mem_append_right _ hx, e⟩
    by_cases q : k ∈ t.2
    · exact (a3 k (m.imp_right fun m => ⟨q, m.2⟩)).elim (up ∘ .inl) fun ⟨x, hx, e⟩ => .inr ⟨x, List.mem_append_left _ hx, e⟩
    · exact m.elim (fun m => (a3 k (.inl m)).elim (up ∘ .inl) fun ⟨x, hx, e⟩ => .inr ⟨x, List.mem_append_left _ hx, e⟩) fun m => up (.inr ⟨m.1, q⟩)
theorem ownedAll : Owned := fun E iss bs safe s ws h => by
  have h := ok_true.mpr h
  simp only [coins, owner, ok_bind, ok_need, ok_pure, ok_h, hs_all, ok_mapM, Prod.mk.injEq] at h
  obtain ⟨_, a3, _, a4, rfl, rfl⟩ := h
  obtain ⟨b1, b2, b3⟩ := fold_made a3
  have e : (bs.map fun s => ((parse s).getD []).map (·.body)).zipIdx.flatMap (·.1) = (mined bs).map (·.2.body) := by
    simp only [mined, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map, Prod.map]; rfl
  rw [e] at b1 b3
  refine ⟨by rw [b1, List.map_nil, List.nil_append, List.flatMap_map], b2 fun _ => id,
    fun k m => (b3 k ((Classical.em _).imp_right (⟨m, ·⟩))).imp_right fun ⟨x, hx, q⟩ => ?_,
    (List.map_id _).symm.trans (All2.map_eq.mp (a4.flip.imp fun _ _ ⟨_, _, _, p, q⟩ => by subst p; exact q.symm))⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact ⟨t, ht, q⟩
theorem coinsEmpty : CoinsEmpty := fun _ _ => rfl
theorem coinsStep : CoinsStep := fun E iss bs s safe hs => Option.ext fun z => by
  have w := map_run (E := E) (f := owner) fun k m => ok_bind.mpr ⟨(), ok_need.mpr (hs k m), ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_h.mpr (hs_all.mpr rfl)⟩⟩
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, ← ok_true, coins, ok_bind, ok_pure, List.map_append, List.zipIdx_append, ok_foldlM_append,
    List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, ok_foldlM_cons, ok_foldlM_nil, List.length_map, Nat.zero_add, List.mapM_nil]
  exact ⟨fun ⟨_, ⟨_, ⟨t, d, _, e, rfl⟩, _, _, rfl⟩, rfl⟩ => ⟨_, ⟨t, d, _, rfl, rfl⟩, e⟩,
    fun ⟨_, ⟨t, d, _, rfl, rfl⟩, e⟩ => ⟨_, ⟨_, ⟨t, d, _, e, rfl⟩, _, w, rfl⟩, rfl⟩⟩
theorem stands (sf : Safe histFile) (free : Free histFile) (pr : PrunedValidator.Pruned) : PrunedValidator.Stands := fun c E acc d bs k n D N r iss hc hr hw hx hk => by
  obtain ⟨v, hv, hp, _⟩ := (pr c acc d E).2 bs k n hr
  replace hw := ok_true.mpr hw
  simp only [world, ok_bind, ok_pure] at hw
  obtain ⟨_, _, obs, ho, _, h1, _, h2, _, h3, rfl⟩ := hw
  refine (free c E acc bs D v _ iss hc hv ((run_ok ho.1).trans rfl) (hx v hv) hk).imp_right fun h => h.imp_right fun h => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨v', hv', _, e2, e3⟩ := InputForget.forgets histFile c E acc bs u hu
  cases hv.symm.trans hv'
  obtain ⟨lk, hl⟩ := All2.of_forall (l := N.held) (R := fun x y => Ok E A (x.look (c.ep u.ch.len + 2)) y) fun x m => by
    obtain ⟨_, _, q, _⟩ := (ok_mapM.mp h3).left x m
    simp only [Held.look, master, ok_bind, ok_need, ok_h, hs_all] at q
    obtain ⟨_, a, _, _, _, ⟨_, rfl, _, b, _⟩, _⟩ := q
    exact (Option.isSome_iff_exists.mp (looks E _ x a b)).imp fun _ => ok_true.mpr
  have hw : Ok E A (world c (histFile c) acc bs D N) _ :=
    ok_bind.mpr ⟨u, ok_true.mpr hu, ok_bind.mpr ⟨obs, ho, ok_bind.mpr ⟨_, h1, ok_bind.mpr ⟨_, h2, ok_bind.mpr ⟨lk, ok_mapM.mpr hl, ok_pure.mpr rfl⟩⟩⟩⟩⟩
  obtain ⟨a, b⟩ := sf c E acc bs D N _ hc hw.1 fun s m => hx v hv s (e2 ▸ m)
  exact b.imp_right fun h => h.imp_right fun ⟨B, h⟩ => ⟨_, B, hw.1, e3.symm.trans hp.symm, a, h⟩
theorem later_run {c Hi acc E} {sch : Nat → Nat × Nat} {br : Str → Nat} : ∀ {bs : List Str} {v u : View Hi} {l}, Ok E A (bs.foldlM (block c Hi acc) v) u →
    v.ch.all ⊆ u.ch.all ∧ ((∀ b ∈ u.ch.all, br b.2.eff.rest = (sch b.1).2) → l.map (·.2) = v.owed → ∃ m, m.map (·.2) = u.owed ∧
    Ok E A (bs.foldlM (fun (x : View Hi × List (Nat × W × W)) s => do
      let k := sch x.1.ch.len; let v ← block c Hi acc x.1 s; need (∀ b ∈ v.ch.all.drop x.1.ch.all.length, br b.2.eff.rest = k.2)
      pure (v, x.2 ++ (v.owed.drop x.1.owed.length).map (k.1, ·))) (v, l)) (u, m))
  | [], _, _, l, h => ok_foldlM_nil.mp h ▸ ⟨fun _ => id, fun _ e => ⟨l, e, ok_foldlM_nil.mpr rfl⟩⟩
  | s :: bs, v, u, l, h => by
    obtain ⟨w, a, b⟩ := ok_foldlM_cons.mp h
    obtain ⟨_, e1, n, e, _⟩ := block_owed a
    obtain ⟨p, q⟩ := later_run (l := l ++ (w.owed.drop v.owed.length).map ((sch v.ch.len).1, ·)) b
    refine ⟨fun _ m => p (e1 ▸ List.mem_append_left _ m), fun hb e2 => (q hb (by rw [e, List.drop_left, List.map_append, e2, List.map_map]; simp [Function.comp_def])).imp
      fun m k => ⟨k.1, ok_foldlM_cons.mpr ⟨_, ok_bind.mpr ⟨w, a, ok_bind.mpr ⟨(), ok_need.mpr fun x hx => ?_, ok_pure.mpr rfl⟩⟩, k.2⟩⟩⟩
    rw [hb x (p (List.mem_of_mem_drop hx))]
    rw [e1, List.drop_left] at hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
theorem stays_of {hist : Cfg → Hist} (h1 : ∀ c E s ht l t, Ok E A ((hist c).tick s ht l) t → (hist c).seen s ⊆ (hist c).seen t) : Stays hist :=
  fun c E acc bs v h => ⟨by rw [world, run_ok h]; rfl,
    fun sch br hb => let ⟨i, a, b⟩ := ok_bind.mp (ok_true.mpr h); let ⟨m, e, k⟩ := (later_run (l := []) b).2 hb rfl
      Option.map_eq_some_iff.mpr ⟨m, (run_ok a.1).trans ((run_ok k.1).trans rfl), e⟩, fun s u h => by
    replace h := ok_true.mpr h
    simp only [block, ok_bind, ok_pure] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, k, rfl⟩ := h; exact h1 _ _ _ _ _ _ k⟩
theorem staysFile : Stays histFile := stays_of fun c E s ht l t h => by
  change FileHist.St at s t
  replace h : Ok E A (FileHist.tick c s ht l) t := h
  simp only [FileHist.tick, ok_bind, ok_ite, ok_pure] at h
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩⟩ := h
  · exact List.subset_cons_of_subset _ (List.subset_cons_self _ _)
  · exact List.subset_cons_self _ _
theorem constants : Constants := ⟨rfl, rfl, rfl, rfl, fun _ => ⟨fun _ _ h => decide_eq_true (by omega), fun p y a b d => by simp [Shown.last, a, b, d]⟩⟩
/-! Again, Record. -/
theorem again : Again := fun c E L g g' t a b => Classical.or_iff_not_imp_left.mpr fun h1 => Classical.or_iff_not_imp_left.mpr fun h2 => by
  have G := good_of h1 h2
  have x := page_f (C := (· ∈ L)) ⟨a.1, fun _ h => a.2 h⟩
  have y := page_f (C := (· ∈ L)) ⟨b.1, fun _ h => b.2 h⟩
  have e := (txid_inj G x.t.1 (t ▸ y.t.1)).1
  have e1 : g.b.eff.fcw = g'.b.eff.fcw := (congrArg Eff.fcw e :)
  have e2 : g.b.eff.rks = g'.b.eff.rks := (congrArg Eff.rks e :)
  have k := (AuthorityProofs.fcw_inj G x.fee.2 y.fee.2 x.fcw (e1 ▸ y.fcw))
  have p : g.cap.psi = g'.cap.psi := by
    rw [← x.chg'.2, ← y.chg'.2, x.t.2 (g.chg, c.ep g.ht) List.mem_cons_self, y.t.2 (g'.chg, c.ep g'.ht) List.mem_cons_self, t]
  exact ⟨lines_same G x.rks (e2 ▸ y.rks) (fun u hu hs => x.t.2 (u.o, c.ep g.ht) (mem_made.mpr ⟨rfl, .inr ⟨u, hu, hs, rfl⟩⟩))
    fun u hu hs => t ▸ y.t.2 (u.o, c.ep g'.ht) (mem_made.mpr ⟨rfl, .inr ⟨u, hu, hs, rfl⟩⟩), by rw [k.1, p]; rfl, k.2.2.2, k.2.2.1, (congrArg Eff.outs e :)⟩
theorem record_ok : Record := ⟨fun E s wh G x seen far p h => by
  have h : Ok E (fun _ => True) _ _ := ⟨h, fun _ _ => trivial⟩
  simp only [press, ok_bind, ok_need, ok_pure] at h
  obtain ⟨_, _, ws, _, fs, h7, gs, g7, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, List.map_fst_zip (Nat.le_of_eq (ok_mapM.mp h7).len), List.map_fst_zip (Nat.le_of_eq (ok_mapM.mp g7).len)⟩,
  fun s safe h => by simp [Sound, Seed.acct, h]⟩
end PrimeDesign
