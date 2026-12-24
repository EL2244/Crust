import Proofs.HostPlan
/-! Sweeps, Heard. -/
namespace PrimeDesign
open PlanSweep
theorem sweeps : Sweeps := ⟨planK, fun E sg s G x hs => ⟨fun fee hp => by
  have h0 := ok_true.mpr hp
  simp only [mine, ok_bind, ok_need] at h0
  obtain ⟨_, h0, _, ⟨a4, a5⟩, b1, b0, b3, b4, b5, b2, b8, b6, b9, b7⟩ := h0
  obtain ⟨⟨a1, a2, a3⟩, ys, ws, P⟩ := planned h0
  have k3 := P.run
  obtain ⟨l1, l2⟩ := P.len
  constructor
  · refine Cost.le (n := 2 ^ 21) (Cost.le (Cost.bind (m := 2 ^ 20) c_plan fun _ e => ?_))
    cases e.symm.trans k3.1
    refine Cost.le (Cost.bind c_press fun _ _ => Cost.bind (n := 15 + x.ins.length * 4) (c_ok _) fun _ _ => .need) ?_
    simp only [List.length_nil]; omega
  refine Classical.or_iff_not_imp_right.mpr fun np => ok_true.mp ?_
  have r4 := sorted_lt (P.nd _ (fun e he => List.mem_append_right _ (by unfold swept; rw [log_ok k3.1]; exact List.mem_append_left _ he)) np).1
  obtain ⟨l0, e0⟩ := List.length_eq_one_iff.mp (P.fees.trans a4)
  have m0 := List.mem_filter.mp (e0 ▸ List.mem_cons_self : l0 ∈ ws.filter (·.1))
  have r5 := split_perm ws
  rw [e0, show l0 = (true, l0.2) from Prod.ext m0.2 rfl] at r5
  have r6 : ws.Nodup := r5.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr ((lt_nodup r4).imp fun n e => n (Prod.mk.inj e).2)⟩)
  have r7 := r5.length_eq
  obtain ⟨y, hy, hf⟩ : ∃ y ∈ ys, y.role = .fee := let ⟨y, a, b, _⟩ := (ok_mapM.mp P.lk).right _ m0.1
    ⟨y, a, of_decide_eq_true ((link_kind b).1.symm.trans m0.2)⟩
  rw [e0] at k3
  clear np
  generalize sorted _ = rks at *
  obtain ⟨ins, outs, rest, exp, on, vb, rks0, fcw0, memo⟩ := x
  simp only at b1 b2 b3 b5 b6 b7 b8 b9 a5; subst b1
  obtain ⟨m, hm⟩ := m_run (E := E) (x := .mk ins outs rest exp true vb rks l0.2 memo)
    ⟨b3, fun e => b5 (by dsimp only at e; simp [e] at r7; omega), fun i hi => (b8 i hi).2.2, b6, nofun, b0⟩
  obtain ⟨p, hpr, e⟩ := press_run (s := s) (wh := true) (x := .mk ins outs rest exp true vb rks l0.2 memo) P hm (ok_mapM.mpr .nil) (ok_mapM.mpr .nil)
    ⟨a1, a2, fun i hi => (b8 i (List.mem_filter.mp hi).1).2.1, a5 ▸ List.Subset.refl _, nofun, fun n =>
    ⟨let ⟨_, k⟩ := List.exists_mem_of_ne_nil _ (a5 ▸ n); let ⟨i, hi, _⟩ := List.mem_map.mp k; (b8 i hi).1, fun _ => ⟨y, hy, hf⟩⟩⟩
    ⟨by simpa using r6, by simp only [List.map_nil, List.append_nil]; exact r5.subset, fun _ => r5.symm.subset, .inl rfl⟩
  rw [a5, pick_all (x := .mk ins outs rest exp true vb rks l0.2 memo)] at e
  obtain ⟨id, hid⟩ := ok_run (b := ⟨_, rks.map fun _ => (1, 1), fee, 1⟩) hs hm (fun i hi => (b8 i hi).2.1) ⟨by simp, b4, r4, by simp [Body.words, List.flatMap_map], b7,
    fun n k => (b9 k).resolve_right fun h => n.elim (· h.2) (· (List.eq_nil_of_length_eq_zero (by have := h.1; simp at r7; dsimp only; omega)))⟩
  exact ok_bind.mpr ⟨_, k3, ok_bind.mpr ⟨p, hpr, ok_bind.mpr ⟨id, e ▸ hid, ok_need.mpr P.like⟩⟩⟩, fun seen far hp => by
  have h0 := ok_true.mpr hp
  simp only [part, ok_bind, ok_need] at h0
  obtain ⟨_, h0, _, ⟨t6, t1, t2, t3, t4, b2, b3, b4⟩, d1, d2, d0, d3, d4⟩ := h0
  obtain ⟨⟨a1, a2, a3⟩, ys, ws, P⟩ := planned h0
  have k3 := P.run
  obtain ⟨l1, l2⟩ := P.len
  obtain ⟨gs, k4⟩ := All2.of_forall (R := fun (y : Far) l => Ok E A y.link l) (l := far) fun y hy => by
    simp only [Far.link, rkIn, ok_bind, ok_need, ok_ite, ok_h, ok_pure, hs_all]
    exact (Classical.em _).elim (fun h => ⟨_, (), fun _ => d0 y hy, .inl ⟨h, _, rfl, _, rfl, _, rfl, rfl⟩⟩) fun h => ⟨_, (), fun _ => d0 y hy, .inr ⟨h, _, ⟨_, rfl, rfl⟩, rfl⟩⟩
  obtain ⟨sn, k5⟩ := All2.of_forall (R := fun (a : Act) w => Ok E A (rkOut a.theta a.o.rcm a.o.pk a.o.v a.au) w)
    (l := seen) fun a _ => by simp only [rkOut, ok_bind, ok_h, hs_all]; exact ⟨_, _, rfl, rfl⟩
  have l3 := k5.len
  have fix : ∀ {C}, All2 (fun (a : Act) w => Ok E C (rkOut a.theta a.o.rcm a.o.pk a.o.v a.au) w) seen sn → All2 (fun a w => Ok E C a.rk w) seen sn :=
    fun k => k.impm fun a ha _ _ h => by
      simp only [Act.rk, (b4 a ha).1, Bool.false_eq_true, ite_false, ok_bind, ok_need]
      exact ⟨(), (b4 a ha).2, h⟩
  have j4 := ok_mapM.mpr k4
  have j5 := ok_mapM.mpr k5
  constructor
  · refine Cost.le (n := 2 ^ 21) (Cost.le (Cost.bind (m := 2 ^ 20) c_plan fun _ e => ?_))
    cases e.symm.trans k3.1
    refine Cost.le ((Cost.mapM fun y _ => c_far y).bind fun _ _ => (Cost.mapM (n := 2) fun _ _ => Cost.h.bind fun _ _ => .h).bind (m := 950000) fun _ e => ?_)
    cases e.symm.trans j5.1
    refine Cost.le (Cost.bind c_press fun _ _ => Cost.bind .need fun _ _ => c_ite (Cost.pure.le (Nat.zero_le _)) (Cost.bind (n := 15 + x.ins.length * 4) (c_ok _) fun _ _ => .pure)) ?_
    dsimp only; omega
  refine Classical.or_iff_not_imp_right.mpr fun np => ok_true.mp ?_
  have sb := List.subset_append_right ([] ++ (part s G x seen far).log E) ((took (planK G) sg s G x seen far).log E)
  generalize [] ++ _ ++ _ = X at np sb
  unfold took at sb; rw [log_ok k3.1, log_ok j4.1, log_ok j5.1] at sb
  simp only [List.append_subset] at sb
  have r1 := ok_mapM.mp (ok_of j4.1 (Quiet.mapM fun _ => by unfold Far.link rkIn; quiet) sb.2.1)
  have r2 := fix (ok_mapM.mp (ok_of j5.1 (Quiet.mapM fun _ => by unfold rkOut; quiet) sb.2.2.1))
  have r3 : (gs.filter (·.1)).length = (far.filter (·.fee)).length := by
    have := congrArg (List.countP id) (All2.map_eq.mp (k4.flip.imp fun _ _ h => (far_ok h).1))
    rwa [List.countP_map, List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter] at this
  have fe := P.fees
  have r6 := th_nd (good_cl np) (ls := ws ++ sn.map (false, ·) ++ gs) (all2_app (all2_ml (r1.imp fun _ _ h => (far_ok h).2))
    (all2_app (all2_ml (AuthorityProofs.all2_mr (r2.imp fun _ _ h => th_act h))) (P.nd _ sb.1 np).2)) d1 (by
      rw [List.filter_append, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ _)).mpr (by simp), List.length_append, List.append_nil]; omega)
  have r5 := split_perm ws
  have k6 : Ok E A (seen.mapM (·.rk)) sn := ok_mapM.mpr (fix k5)
  have ac : G.ins ≠ [] → G.acct = s.acct := fun n => let ⟨_, k⟩ := List.exists_mem_of_ne_nil _ n; let ⟨i, hi, e⟩ := List.mem_map.mp (d2 k)
    (d3 i (List.mem_filter.mpr ⟨hi, decide_eq_true (e ▸ k)⟩)).1
  have sp : ∀ y ∈ seen, y.spend = false := fun b hb => (b4 b hb).1
  clear np sb r1 r2 fix
  refine ok_bind.mpr ⟨_, k3, ok_bind.mpr ⟨_, j4, ok_bind.mpr ⟨_, j5, ?_⟩⟩⟩
  dsimp only
  generalize sorted _ = rks at *
  obtain ⟨ins, outs, rest, exp, on, vb, rks0, fcw0, memo⟩ := x
  cases on
  · obtain ⟨c1, c2, rfl, rfl, rfl, c3, c4, c5⟩ := d4
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by rw [l2, c1]; rfl)
    obtain rfl : sn = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : gs = [] := List.eq_nil_of_length_eq_zero (by have := k4.len; omega)
    obtain rfl : rks = [] := by simpa using r5
    obtain rfl : vb = 0 := t2 rfl
    obtain ⟨m, hm⟩ := m_run (E := E) (x := .mk ins outs rest exp false 0 [] 0 []) ⟨t1, t2, t3, t4, fun _ => ⟨rfl, rfl, rfl⟩, t6⟩
    obtain ⟨p, hpr, e⟩ := press_run (s := s) (wh := false) (x := .mk ins outs rest exp false 0 [] 0 []) P hm k6 j4
      ⟨a1, a2, fun i hi => (d3 i hi).2, d2, sp, fun n => ⟨ac n, nofun⟩⟩ ⟨r6, nofun, nofun, .inr c3⟩
    rw [c3] at e d3
    obtain ⟨id, hid⟩ := ok_run (b := ⟨_, [], 0, 0⟩) hs hm (fun i hi => (d3 i hi).2) ⟨rfl, Nat.zero_le _, .nil, ⟨trivial, rfl⟩, by simpa using c4,
      fun n k => n.elim (absurd (c5 k)) (absurd rfl)⟩
    rw [if_neg (by simp [c1])]
    exact ok_bind.mpr ⟨p, hpr, ok_bind.mpr ⟨(), ok_need.mpr P.like, ok_bind.mpr ⟨id, e ▸ hid, ok_pure.mpr rfl⟩⟩⟩
  · replace d4 : G.ins = [] ∨ _ := d4
    have an : (G.items.any fun y => y.role = .fee) ↔ 0 < (G.items.filter (·.role = .fee)).length := by
      rw [List.length_pos_iff_exists_mem, List.any_eq_true]; simp only [List.mem_filter]
    generalize hc : ite (G.items.any _) _ _ = fcw
    obtain ⟨m, hm⟩ := m_run (E := E) (x := .mk ins outs rest exp true vb (rks ++ sn ++ (gs.filter (!·.1)).map (·.2) ++ rks0) fcw memo)
      ⟨t1, fun e => t2 (List.append_eq_nil_iff.mp e).2, t3, t4, nofun, t6⟩
    have hd : ∀ {l : List Link} {w : Link}, w ∈ l → w.1 = true → (l.filter (·.1)).length ≤ 1 → l.filter (·.1) = [w] := fun {l w} h1 h2 h3 => by
      have m := List.mem_filter.mpr ⟨h1, (h2 : (fun x : Link => x.1) w = true)⟩
      obtain ⟨z, e⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm h3 (List.length_pos_of_mem m))
      rw [e] at m ⊢; rw [List.mem_singleton.mp m]
    obtain ⟨p, hpr, _⟩ := press_run (s := s) (wh := false)
      (x := .mk ins outs rest exp true vb (rks ++ sn ++ (gs.filter (!·.1)).map (·.2) ++ rks0) fcw memo) P hm k6 j4 ⟨a1, a2, fun i hi => (d3 i hi).2, d2, sp, fun n => ⟨ac n, fun _ => by
        obtain ⟨w, hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (ws.filter (·.1)).length by have := d4.resolve_left n; omega)
        obtain ⟨y, a, b, _⟩ := (ok_mapM.mp P.lk).right _ (List.mem_filter.mp hw).1
        exact ⟨y, a, of_decide_eq_true ((link_kind b).1.symm.trans (List.mem_filter.mp hw).2)⟩⟩⟩
      ⟨r6, fun ⟨b, w⟩ hw => by
        simp only [Eff.links, ite_true, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq] at hw ⊢
        cases b
        · refine .inr ⟨w, .inl (hw.imp (Or.imp (fun h => by simpa using r5.subset h) fun ⟨_, h, _, e⟩ => e ▸ h) fun h => ⟨_, ⟨h, rfl⟩, rfl⟩), rfl, rfl⟩
        · refine .inl ⟨rfl, ?_⟩
          rcases hw with (h | ⟨_, _, h, _⟩) | h
          · have e := hd h rfl (by omega)
            rw [← hc, if_pos (an.mpr (by rw [← fe, e]; exact Nat.one_pos)), e]; rfl
          · cases h
          · have e := hd h rfl (by omega)
            rw [← hc, if_neg fun k => by have := an.mp k; rw [e] at r3; simp only [List.length_singleton] at r3; omega, ← List.head?_filter, e]; rfl, nofun, .inl rfl⟩
    exact ok_bind.mpr ⟨p, hpr, ok_bind.mpr ⟨(), ok_need.mpr P.like, ok_pure.mpr rfl⟩⟩⟩⟩
theorem looks : Looks := fun E n x h1 h3 => by
  refine Option.isSome_iff_exists.mpr (Exists.imp (fun _ => ok_true.mp) ?_)
  simp only [Held.look, master, mkey, Note.cm, ok_bind, ok_need, ok_h, ok_pure, hs_all]
  exact ⟨_, (), h1, _, rfl, _, ⟨_, rfl, (), h3, _, rfl, rfl⟩, _, map_run fun _ _ => ok_h.mpr (hs_all.mpr rfl), rfl⟩
theorem heard : Heard := fun E s wh G x seen far p h1 => by
  have h1 := ok_true.mpr h1
  simp only [press, ok_bind, ok_need, ok_pure] at h1
  obtain ⟨_, ⟨a1, _⟩, ws, _, fs, _, gs, _, _, _, m, h11, c0, h12, M, h13, ts, h14, rfl⟩ := h1
  refine ⟨fun M' k => ?_, fun m' k i hi => ?_⟩
  · obtain ⟨c1, k1, k2⟩ := ok_bind.mp (ok_true.mpr k)
    cases h12.fn k1; cases h13.fn k2; rw [a1]; exact List.mem_cons_self
  · cases h11.fn (ok_true.mpr k)
    obtain ⟨u, hu, h15, _⟩ := (ok_mapM.mp h14).left i hi
    simp only [ok_bind, ok_h, ok_pure] at h15
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h15
    exact List.mem_cons_of_mem _ hu
end PrimeDesign
#print axioms PrimeDesign.sweeps
