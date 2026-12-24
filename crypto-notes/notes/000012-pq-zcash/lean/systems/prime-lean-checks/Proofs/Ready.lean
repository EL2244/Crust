import Proofs.HostPlan
import Proofs.WorldRunContext
import LedgerSpec.NonEmptyClauses
/-! Ready, Total. -/
namespace PrimeDesign
open PlanSweep
variable {E : Env} {C : Ev → Prop}
theorem words_apart (G : Good E C) {x : Held} {f : Note} {y fee k n} (hy : y < 2 ^ 32) (h1 : Ok E C (x.look (y + 2)) k)
    (h2 : Ok E C ((List.range' (y - 1) 2).mapM fun e => do (← f.change fee e).cm) n) : (k.nfs ++ n).Nodup := by
  simp only [Held.look, nf, Note.change, Note.cm, ok_bind, ok_pure, ok_h, ok_mapM] at h1 h2
  obtain ⟨_, _, _, _, mk, _, l, a, rfl⟩ := h1
  refine List.nodup_append.mpr ⟨?_, ?_, fun w m w' m' e => ?_⟩
  · exact (a.impm fun e m _ _ h => And.intro (List.mem_range.mp m) h).pairwise (Q := (· ≠ ·)) (fun e e' w w' p q n k =>
      n (num_inj (by omega) (by omega) (List.cons.inj (List.cons.inj (G.hs p.2 (k ▸ q.2)).2).2).1)) List.nodup_range
  · refine (h2.impm fun e m _ _ h => And.intro (List.mem_range'_1.mp m) h).pairwise (Q := (· ≠ ·)) (fun e e' w w' p q n k => n ?_) (List.nodup_range' ..)
    obtain ⟨p0, _, ⟨_, p1, rfl⟩, p3⟩ := p
    obtain ⟨q0, _, ⟨_, q1, rfl⟩, q3⟩ := q
    cases (List.cons.inj (G.hs p3 (k ▸ q3)).2).1
    exact num_inj (by omega) (by omega) (List.cons.inj (List.cons.inj (G.hs p1 q1).2).2).1
  · obtain ⟨_, _, p, _⟩ := a.right w m
    obtain ⟨_, _, ⟨_, _, q⟩, _⟩ := h2.right w' m'
    cases (G.hs p (e ▸ q)).1
theorem c_appr {a : Acct} {x : Eff} {z l} : Cost E (approval a x z l) (58 + x.ins.length * 2 + l.length) :=
  ((c_m x).bind fun _ _ => (c_links _ _).bind fun _ _ => (c_avk _).bind fun _ _ => .h).le
theorem ready_of {hist : Cfg → Hist} : Ready hist := fun c E bs v s j o e0 R r fee fm em sg _ hv hs ⟨f1, f2, f3, f4, f5⟩ hp => by
  have h0 := ok_true.mpr hp
  simp only [owned, ok_bind, ok_need] at h0
  obtain ⟨q, hq, k, hk, a1, a2, a3, ⟨b, hb, a4, a5⟩, a6, a7, a8⟩ := h0
  have lg : (Held.look (c.ep v.ch.len + 2) ⟨o, q.1, q.2.1, e0⟩).log E <:+: (owned c _ v s j o e0 R).log E := by
    unfold owned; dsimp only; rw [log_ok hq.1, log_ok hk.1]; exact List.infix_append' ..
  have := emax_32 c
  obtain ⟨_, Ac⟩ := node_ok c _ E A _ _ _ (ok_true.mpr hv)
  have hk' := hk
  have hq' := hq
  simp only [Held.look, master, Acct.addr, ok_bind, ok_need, ok_pure, ok_h, hs_all] at hk' hq'
  obtain ⟨_, vm, _, _, _, ⟨_, p1, _, p2, _⟩, _, _, ke⟩ := hk'
  obtain ⟨avk, ha, _, _, _, _, _, _, _, p3, qe⟩ := hq'
  have pk : q.2.2 = o.pk := by rw [p2, ← p1, ← qe]; exact p3.symm
  replace ke : k.e0 = e0 := ke ▸ rfl
  unfold sweep; dsimp only
  generalize hG : Group.mk s.acct _ [] = G
  have own : Ok E A ([j].mapM fun i => do let u ← s.acct.addr i; need (u.2.2 = o.pk); pure u.1) [q.1] :=
    ok_mapM.mpr (.cons (ok_bind.mpr ⟨q, hq, ok_bind.mpr ⟨(), ok_need.mpr pk, ok_pure.mpr rfl⟩⟩) .nil)
  obtain ⟨rk, fw, hl⟩ : ∃ rk fw, Ok E A (G.items.mapM G.link) [(false, rk), (true, fw)] := by
    subst hG
    simp only [List.mapM_cons, List.mapM_nil, Group.link, Act.rk, rkIn, Note.fcw, Note.cm, ite_true, reduceCtorEq, ite_false, decide_true, ok_bind, ok_need,
      ok_pure, ok_h, hs_all]
    exact ⟨_, _, _, ⟨(), ⟨vm, fun _ => nofun, nofun⟩, _, own, _, rfl, _, ⟨(), vm, _, rfl, _, rfl, rfl⟩, rfl⟩, _,
      ⟨_, ⟨(), ⟨vm, nofun, fun _ => nofun⟩, _, own, avk, ha, _, rfl, _, rfl, _, ⟨(), ⟨f5, f3⟩, _, rfl, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩, rfl⟩
  subst hG
  let x : Eff := ⟨[], [], [], 0, true, 0, [rk], fw, []⟩
  obtain ⟨m, hm⟩ := m_run (E := E) (x := x) ⟨Nat.zero_le _, nofun, nofun, nofun, nofun, Nat.two_pow_pos _⟩
  obtain ⟨t, ht, _⟩ := ok_bind.mp hm
  have hh : ∀ {u l}, Ok E A (h u l) (E.H (u, l)) := ok_h.mpr (hs_all.mpr rfl)
  have hn := map_run (E := E) (l := List.range' (c.ep v.ch.len - 1) 2) (f := fun e => do (← (Note.at { o with rcm := r } t).change fee e).cm) fun e _ =>
    ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, hh, ok_pure.mpr rfl⟩, hh⟩
  generalize List.map _ (List.range' _ 2) = n at hn
  have cn : ∀ f : Note, Cost E ((List.range' (c.ep v.ch.len - 1) 2).mapM fun e => do (← f.change fee e).cm) 4 := fun f =>
    Cost.mapM (n := 2) fun _ _ => (Cost.h.bind fun _ _ => .pure).bind fun _ _ => .h
  obtain ⟨cl, hcl⟩ := links_run (E := E) [(false, rk), (true, fw)] (E.H (.c0, []))
  have hM : Ok E A (approval s.acct x _ _) _ := ok_bind.mpr ⟨m, hm, ok_bind.mpr ⟨cl, hcl, ok_bind.mpr ⟨avk, ha, hh⟩⟩⟩
  have hpr : Ok E A (press s false _ x []) _ := ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, List.mem_cons_self, nofun, List.nil_subset _, nofun, fun h => absurd rfl h⟩, ok_bind.mpr ⟨_, hl,
    ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_bind.mpr ⟨(), ok_need.mpr ⟨by simp, by simp [x, Eff.links], nofun, .inl rfl⟩,
    ok_bind.mpr ⟨m, hm, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
  constructor
  · have := lg.length_le
    generalize hN : ((Held.look _ _).log E).length = N at this
    refine Cost.le (Cost.bind (m := N + 2000) (Cost.mapM fun y _ => c_link y) fun _ e => ?_) (by simp only [List.length_cons, List.length_nil]; omega)
    cases e.symm.trans hl.1
    refine ((c_txid _).bind fun _ _ => (cn _).bind fun _ _ => c_ite (n := N + 1900) Cost.pure.le (Cost.h.bind fun _ _ => (c_appr.le (m := 60) (Nat.le_refl _)).bind
      (m := N + 1800) fun _ _ => ?_).le).le
    refine ((Cost.mapM (n := 800) fun g e => ?_).bind fun _ _ => (c_ok _).bind fun _ _ => (Cost.mapM (n := 53 + N) fun g e => ?_).bind fun _ _ =>
      Cost.bind (n := 8) ((Cost.mapM (n := 4) fun _ _ => c_ite (cn _) (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure).le).le ?_) fun _ _ =>
      Cost.need.bind fun _ _ => Cost.need.bind fun _ _ => Cost.need.bind fun _ _ => Cost.need.bind fun _ _ => .need).le (by simp; omega)
    · cases List.mem_singleton.mp e
      refine (c_press.bind (m := 62) fun _ e => ?_).le (by simp)
      cases e.symm.trans hpr.1
      exact Cost.need.bind fun _ _ => (Cost.mapM (n := 62) fun _ _ => Cost.get.bind fun _ _ => Cost.h.bind fun _ _ => c_appr.bind fun _ _ => c_sig).bind fun _ _ => .pure
    · cases List.mem_singleton.mp e
      refine (Cost.mapM (n := 53 + N) fun i e => ?_).le (by simp)
      cases List.mem_singleton.mp e
      exact (c_addr _ _).bind fun _ e => by cases e.symm.trans hq.1; exact Nat.le_of_eq hN
    · exact Nat.mul_le_mul_right 4 (show _ ≤ 2 from Nat.le_trans (List.length_filter_le ..) (by rw [List.length_zip]; exact Nat.min_le_right _ _))
  refine Classical.or_iff_not_imp_right.mpr fun np => ok_true.mp (ok_bind.mpr ⟨_, hl, ok_bind.mpr ⟨t, ht, ok_bind.mpr ⟨n, hn, ok_ite.mpr
    ((Classical.em _).imp (⟨·, ok_pure.mpr rfl⟩) fun nw => ⟨nw, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ?_⟩⟩⟩)⟩⟩⟩)
  have nd := words_apart (good_cl np) (by omega) (ok_of hk.1 (by unfold Held.look master; quiet) fun _ e => List.mem_append_left _ (lg.subset e))
    (ok_of hn.1 (by unfold Note.change; quiet) fun _ e => List.mem_append_right _ (by
      rw [log_ok hl.1]; refine List.mem_append_right _ ?_; erw [log_ok ht.1, log_ok hn.1]; simp only [List.mem_append, e, true_or, or_true]))
  refine ok_bind.mpr ⟨_, ok_mapM.mpr (.cons (ok_bind.mpr ⟨_, hpr, ok_bind.mpr ⟨(), ok_need.mpr ⟨List.pairwise_singleton .., rfl, nofun⟩, ok_bind.mpr ⟨_, ok_mapM.mpr (.cons
      (ok_bind.mpr ⟨s.key, ok_get.mpr rfl, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ok_sig.mpr ⟨hs _, trivial, ok_pure.mpr rfl⟩⟩⟩⟩) .nil), ok_pure.mpr rfl⟩⟩⟩) .nil),
    ok_bind.mpr ⟨t, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, (by omega : fee ≤ MAX), List.pairwise_singleton .., nofun, (by decide : 0 ∉ ([1, 1, 1] : List W)), rfl,
      (by omega : (0 : Int) ≤ 0 + 0 + fee), fun _ _ => (by omega : (0 : Int) < 0 + fee)⟩, ok_bind.mpr ⟨m, hm, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ht⟩⟩⟩,
    ok_bind.mpr ⟨[[k]], ok_mapM.mpr (.cons (ok_mapM.mpr (.cons (ok_bind.mpr ⟨q, hq, hk⟩) .nil)) .nil), ok_bind.mpr ⟨[n], ok_mapM.mpr (.cons hn .nil),
    ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl, List.pairwise_singleton .., .swap .., (Int.add_zero _).symm, by simpa using nd⟩,
    ok_bind.mpr ⟨(), ok_need.mpr ⟨List.forall_mem_singleton.mpr ⟨List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true (ke ▸ a4)⟩, a5⟩, a6⟩, fun w m u => ?_⟩,
    ok_bind.mpr ⟨(), ok_need.mpr ⟨by rw [List.append_nil, List.map_flatMap]; exact Ac.ids, a2, a3⟩, ok_bind.mpr ⟨(), ok_need.mpr (by decide : 96 ≤ 1500000),
    ok_need.mpr ⟨.inl rfl, by simpa using a7, List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_singleton.mpr fun _ => ⟨f4, f2⟩⟩,
      a8.imp_right fun u => ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) u, List.forall_mem_singleton.mpr (ke ▸ u)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rcases List.mem_append.mp u with u | u <;> obtain ⟨g, p, q⟩ := List.mem_flatMap.mp u <;> obtain ⟨p, p'⟩ := List.mem_filter.mp p <;>
    exact nw ⟨g, p, by have := of_decide_eq_true p'; omega, w, by simpa using m, q⟩
theorem total : Total := by
  have hh : ∀ {E u l}, Ok E A (h u l) (E.H (u, l)) := ok_h.mpr (hs_all.mpr rfl)
  refine ⟨fun E y x w fee e h1 => ?_, fun E b e h1 => ?_⟩ <;> obtain ⟨t, h1⟩ := Option.isSome_iff_exists.mp h1
  · rw [Item.news, run_ok h1]; dsimp only; split <;> rfl
  · replace h1 := ok_true.mpr h1
    exact Option.isSome_iff_exists.mpr ⟨_, (ok_bind.mpr ⟨_, ok_bind.mpr ⟨t, h1, ok_bind.mpr ⟨_, map_run fun _ _ => ok_bind.mpr ⟨_, hh, hh⟩, hh⟩⟩, ok_bind.mpr ⟨t, h1,
      ok_bind.mpr ⟨_, map_run fun _ _ => hh, ok_bind.mpr ⟨_, map_run fun _ _ => hh, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hh, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩ :
        Ok E A (b.roots e) _).1⟩
end PrimeDesign
