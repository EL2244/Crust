import Proofs.LoadPages
/-! Loads, Stream. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenTakes
open PlanSweep
variable {E : Env} {C : Ev → Prop}
theorem loads : Loads := ⟨fun E d e y z w h1 h2 h3 h4 => Classical.or_iff_not_imp_left.mpr fun np => by
  have g := good_cl np
  have sb := List.Subset.refl ((load d).log E ++ (load e).log E ++ y.2.avk.log E ++ z.2.avk.log E)
  simp only [List.append_subset] at sb
  obtain ⟨k, a1, a2, a3, a4⟩ := load_open (ok_of h1 (q_load _) sb.1.1.1)
  obtain ⟨k', b1, b2, b3, b4⟩ := load_open (ok_of h2 (q_load _) sb.1.1.2)
  have e0 := AuthorityProofs.avk_inj g (ok_of h3 (q_avk _) sb.1.2) (ok_of h4 (q_avk _) sb.2)
  generalize CL _ = C at *
  rw [← e0] at b3 b4
  suffices t : (d.text, d.label, d.copy) = (e.text, e.label, e.copy) ∧ (d.copy = none → d.sd = e.sd) by
    refine ⟨e0, t.1, t.2, fun s kg => ?_⟩
    simp only [Prod.mk.injEq] at t
    rw [← s, ← t.1.1, ← t.1.2.1, ← t.1.2.2, ← b3, a3] at b1; rw [a2, b2, kg, a1.fn b1]
  rcases a4 with ⟨a4, _, a5⟩ | ⟨_, _, a4, a6, a5⟩ <;> rcases b4 with ⟨b4, _, b5⟩ | ⟨_, _, b4, b6, b5⟩ <;> have t := (g.hs a5 b5).2 <;> simp only [List.cons.injEq] at t
  · exact ⟨by rw [a4, b4, t.2.2.1, t.2.2.2.1], fun _ => t.1⟩
  · exact absurd t.2.1 (by decide)
  · exact absurd t.2.1 (by decide)
  · cases a6.fn b6; exact ⟨by rw [a4, b4, t.2.2.1, t.2.2.2.1, List.append_cancel_left t.2.2.2.2.2.2], fun n => by rw [n] at a4; cases a4⟩,
  fun Q E d j y hy => by
    refine ⟨?_, fun i hi => ?_, fun k hk w hw => by unfold address; rw [run_ok hy, run_ok hw, run_ok hk]; rfl⟩
    all_goals have h1 := ok_true.mpr hy; simp only [load, ok_bind] at h1; obtain ⟨_, _, _, _, h1⟩ := h1
    all_goals cases e : d.copy <;> simp only [e, ok_bind, ok_need, ok_pure] at h1
    · obtain ⟨_, _, rfl⟩ := h1; exact List.mem_cons_self
    · obtain ⟨_, _, _, b, _, _, _, _, rfl⟩ := h1; exact (List.of_mem_zip b.2).1
    · obtain ⟨_, b, rfl⟩ := h1; rw [Dev.index, e] at hi; cases hi; exact ⟨rfl, rfl, b⟩
    · rw [Dev.index, e] at hi; exact (nomatch hi),
  fun Q E d j h => (run_bind _ _).trans (by rw [h]; rfl), fun Q E a j b i q hq => ⟨fun h1 h2 => Option.isSome_iff_exists.mpr (Exists.imp (fun _ => ok_true.mp) (by
      simp only [page, keys, F, ok_bind, ok_need, ok_pure, ok_h, hs_all]
      exact ⟨_, _, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, q, ok_true.mpr hq, (), ⟨h1, h2⟩, _, rfl, rfl⟩)),
    fun k hk e => Classical.or_iff_not_imp_left.mpr fun np => by
      have h1 := ok_of hk (q_page _ _) (List.subset_append_left _ ((b.addr i).log E))
      simp only [page, ok_bind, ok_need, ok_pure] at h1
      obtain ⟨_, _, _, _, p, h2, _, h3, _, _, rfl⟩ := h1
      obtain ⟨e1, rfl⟩ := addr_inj (good_cl np) (ok_of hq (q_addr _ _) (List.subset_append_right _ _)) h2 e
      exact ⟨e1, rfl, h3.2⟩⟩⟩
def dv (y : Item) : Int := match y.role with | .spend => (y.o.v : Int) | .out => -y.o.v | .fee => y.fm - y.o.v
theorem fold_ok {G : Group} : ∀ {l ws z n r}, All2 (fun y w => Ok E C (G.link y) w) l ws → Ok E C (links z ws) r →
    Ok E C (l.foldlM (fun (s : W × Int) y => do pure (← links s.1 [← G.link y], s.2 + dv y)) (z, n)) (r, n + (l.map dv).sum)
  | _, _, _, _, _, .nil, h => by cases ok_pure.mp h; simp
  | _, _, _, _, _, .cons a b, h => by
    obtain ⟨t, h1, h2⟩ := links_append.mp (show Ok E C (links _ ([_] ++ _)) _ from h)
    rw [List.map_cons, List.sum_cons, ← Int.add_assoc]
    exact ok_foldlM_cons.mpr ⟨_, ok_bind.mpr ⟨_, a, ok_bind.mpr ⟨t, h1, ok_pure.mpr rfl⟩⟩, fold_ok b h2⟩
theorem sums : ∀ l : List Item, ((((l.filter (·.role = .fee)).map (·.fm)).sum : Nat) : Int) + (((l.filter (·.role = .spend)).map (·.o.v)).sum : Nat) -
    ((l.map (·.kept)).sum : Nat) - (((l.filter (·.role ≠ .spend)).map fun y => y.o.v - y.kept).sum : Nat) = (l.map dv).sum
  | [] => rfl
  | ⟨r, o, own, _, _, _, fm⟩ :: l => by
    have := sums l
    cases r <;> cases own <;> simp only [List.filter_cons, List.map_cons, List.sum_cons, dv, Item.kept, ne_eq, reduceCtorEq, decide_true, decide_false, not_true,
      not_false_eq_true, ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;> omega
theorem nd_zip {α β : Type} {y y' : α} {w : β} : ∀ {l : List α} {m : List β}, m.Nodup → (y, w) ∈ l.zip m → (y', w) ∈ l.zip m → y = y'
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: m, n, h, k => by
    have n := List.nodup_cons.mp n
    rcases List.mem_cons.mp h with a | a <;> rcases List.mem_cons.mp k with b | b
    · cases a; cases b; rfl
    · cases a; exact absurd (List.of_mem_zip (l₂ := m) b).2 n.1
    · cases b; exact absurd (List.of_mem_zip (l₂ := m) a).2 n.1
    · exact nd_zip n.2 a b
theorem own_key {d a j k} (h1 : Ok E A (tkey d a j) k) : (tkey d a j).run E = some k ∧ k.2.drop 32 = [1, 1, 0] ++ (d.kg (E.H (.wf, [d.sd, 23, d.text, d.label, num k.1]))).1 := by
  refine ⟨h1.1, ?_⟩
  simp only [tkey, F, ok_bind, ok_pure, ok_h, hs_all] at h1
  obtain ⟨_, _, _, _, _, rfl, rfl⟩ := h1
  exact (congrArg _ (List.append_assoc ..)).trans (List.drop_left' (by simp))
theorem stream : Stream := fun Q c E a z h0 => by
  have h1 := ok_true.mpr h0
  simp only [check, ok_bind, ok_need, ok_get] at h1
  obtain ⟨y, a1, ks, a2, p, a3, n, a4, cs, a5, u, a6, _, _, _, _, us, a12, _, _, avk, a13, tx, _, pd, a15, h1⟩ := h1
  obtain rfl : z = (p, ⟨a.d.index, avk, tx, (p.signed.headD (0, [], 0)).2.2, pd, a.x.outs, a.own, (((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) +
      Group.rest ⟨y.2, a.items, a.ins⟩ a.x + amts a.x.ins - amts (a.x.pick a.ins), if a.x.exp = 0 then n else min a.x.exp n,
      E.H (.wf, (if a.d.copy.isNone then E.H (.wf, [a.d.sd, 24]) else 0) :: 16 :: u)⟩) := by
    split at h1 <;> simp only [*, F, ite_true, ite_false, ok_bind, ok_pure, ok_h, hs_all, Bool.false_eq_true] at h1 ⊢ <;> obtain ⟨_, rfl, _, rfl, rfl⟩ := h1 <;> rfl
  have pr := a3.1
  simp only [press, approval, ok_bind, ok_need, ok_pure, ok_h, ok_mapM] at a3
  obtain ⟨_, p1, ws, p2, _, _, _, _, _, p3, m, p4, c0, p5, M, ⟨_, p6, cl, p7, _, p8, p9⟩, ts, p10, rfl⟩ := a3
  cases p4.fn p6; cases a13.fn p8
  have fe : a.x.on → ∃ y ∈ a.items, y.role = .fee := fun on => by
    obtain ⟨i, hi, b, _⟩ := p2.right _ (p3.2.2.1 trivial (show (true, a.x.fcw) ∈ a.x.links by simp [Eff.links, on]))
    exact ⟨i, hi, of_decide_eq_true (link_kind b).1.symm⟩
  have fw : ∀ i ∈ a.items, i.role = .fee → a.x.on ∧ (i, true, a.x.fcw) ∈ a.items.zip ws := fun i hi r => by
    obtain ⟨⟨b, w⟩, k1, k2, k3, _⟩ := p2.left i hi
    obtain rfl : b = true := (link_kind k2).1.trans (decide_eq_true r)
    have := p3.2.1 (List.mem_append_left _ (List.mem_append_left _ k1))
    unfold Eff.links at this; split at this
    · exact ⟨‹_›, by rwa [show w = a.x.fcw by simpa using this] at k3⟩
    · cases this
  have sm := sums a.items
  refine ⟨⟨(cl, 0 + (a.items.map dv).sum), (ok_bind.mpr ⟨c0, ok_h.mpr p5, fold_ok p2 p7⟩).1, m, p4.1, p9.2.symm, ?_⟩,
    ⟨y, a1.1, ks, pr, fun k hk => let ⟨j, _, b, _⟩ := (ok_mapM.mp a2).right k hk; ⟨j, own_key b⟩⟩, rfl, fun i hi => ?_, fun v hv b k hk e => ?_, ⟨u, ?_, rfl⟩, ?_, fun i hi r => ?_⟩
  · simp only [Group.rest, Group.out, amts, if_pos fe]; omega
  · obtain ⟨_, _, b, _⟩ := (ok_mapM.mp a12).left i (Option.mem_toList.mpr hi)
    simp only [back, F, ok_bind, ok_get, ok_need, ok_h, hs_all] at b; obtain ⟨o, b1, w, ⟨_, rfl, k, b2, b4⟩, b3, rfl⟩ := b
    exact ⟨by rw [Dev.index, if_pos b3]; nofun, k, own_key b2, by dsimp only; rw [b1]; exact b4.1⟩
  · have k1 := (ok_mapM.mp a15).zip v hv
    have k2 := ok_true.mpr hk
    simp only [page, ok_bind, ok_pure] at k1 k2
    obtain ⟨_, _, _, _, _, _, _, _, _, k2, rfl⟩ := k2
    obtain ⟨_, k1, k3⟩ := k1
    rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at k1; rw [← k3]; exact k1.fn k2
  · refine (List.mem_append.mp (List.mem_of_getElem? a6)).imp (fun h => ?_) fun h => let ⟨i, b, e⟩ := List.mem_map.mp h; ⟨i, b, e.symm⟩
    obtain ⟨i, hi, b, _⟩ := (ok_mapM.mp a5).right u h
    obtain ⟨w, b1, b2⟩ := ok_bind.mp b
    exact ⟨i, (List.mem_filter.mp hi).1, of_decide_eq_true (List.mem_filter.mp hi).2, w, b1.1, (ok_pure.mp b2).symm⟩
  · dsimp only; split
    · cases on : a.x.on; simp [Shown.last, *] at a4; rfl
    · exact decide_eq_true (Nat.min_le_left ..)
  · simp only [Shown.last, (fw i hi r).1, Bool.not_true, Bool.false_eq_true, ite_false, List.zip_nil_left, List.filter_nil, List.map_nil, List.append_nil] at a4
    obtain ⟨e, k1, rfl⟩ := Option.map_eq_some_iff.mp a4
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some k1)
    cases nd_zip (List.nodup_append.mp (List.nodup_append.mp p3.1).1).1 (fw i hi r).2 (fw j (List.mem_filter.mp hj).1 (of_decide_eq_true (List.mem_filter.mp hj).2)).2
    have := Nat.mul_pos (Nat.succ_pos (i.em + 1)) (Nat.two_pow_pos c.lgE)
    exact ⟨of_decide_eq_true (List.find?_some (p := fun e => decide (e < c.emax)) k1), Nat.lt_of_le_of_lt (by dsimp only; split; exact Nat.le_refl _; exact Nat.min_le_right ..) (Nat.sub_lt this Nat.one_pos)⟩
end PrimeDesign.ScreenTakes
