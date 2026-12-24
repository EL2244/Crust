import Proofs.LoadPages
/-! Costs and runs for Takes. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenTakes
open PlanSweep
variable {E : Env} {C : Ev → Prop} {Q : Kem} {c : Cfg} {G : Group}
theorem c_entry (z) (u : Payee) : Cost E (u.entry Q z) 8 := Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ =>
  Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure
theorem c_rec (a x t) : Cost E (record a x t) 57 := Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => (c_addr _ _).bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure
theorem c_built (x l) : Cost E (built Q G x l) (l.length * 8 + 116) := (Cost.mapM fun _ _ => c_entry _ _).bind fun _ _ => (c_rec ..).bind fun _ _ => (c_rec ..).bind fun _ _ =>
  (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure).bind fun _ _ => .need
theorem c_back (d a x) : Cost E (back d a x) 54 := Cost.h.bind fun _ _ => ((c_avk _).bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure).bind fun _ _ =>
  Cost.need.bind fun _ _ => Cost.h.bind fun _ _ => .h
theorem c_id (x : Eff) : Cost E x.txid 7 := Cost.need.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ =>
  (c_ite (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .h) Cost.h.le).bind fun _ _ => .h
theorem c_load {d y} (h1 : Ok E A (load d) y) (h2 : y.2.ks.length ≤ 16) : Cost E (load d) 20 := by
  obtain ⟨_, _, _, _, ⟨e, _⟩ | ⟨_, _, e, _⟩⟩ := load_open h1 <;> unfold load <;> rw [e] <;> refine Cost.h.bind (m := 19) fun _ _ => Cost.h.bind (m := 18) fun _ _ => ?_
  · exact (Cost.need.bind fun _ _ => .pure).le
  · exact (Cost.h.bind fun _ _ => Cost.need.bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => Cost.h).bind fun _ _ => Cost.h.bind fun _ _ => .pure).le (by dsimp only; omega)
theorem c_check {a : Ask} {y} (h1 : Ok E A (load a.d) y) (h2 : y.2.ks.length ≤ 16) :
    Cost E (check Q c a) (((a.js.mapM (tkey a.d y.2)).log E).length + (a.items.length * 220 + a.x.ins.length * 5 + a.l.length * 17 + 600)) := by
  refine ((c_load h1 h2).bind (m := ((a.js.mapM (tkey a.d y.2)).log E).length + (a.items.length * 220 + a.x.ins.length * 5 + a.l.length * 17 + 500)) fun _ e => ?_).le
  cases e.symm.trans h1.1
  have := opt_len a.own
  have := List.length_filter_le (fun i : Item => decide (i.role = .spend)) a.items
  refine Cost.bind (Nat.le_refl _) fun _ _ => Cost.le (c_press.bind fun _ _ => Cost.get.bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => Cost.h.bind fun _ _ => .pure).bind fun _ _ =>
    Cost.get.bind fun _ _ => (Cost.mapM fun _ _ => c_entry _ _).bind fun _ _ => (c_ite (c_built ..) (Cost.pure.le (Nat.zero_le _))).bind fun _ _ =>
    (Cost.mapM (n := 54) fun _ _ => Cost.get.bind fun _ _ => (c_back ..).bind fun _ _ => .need).bind fun _ _ => Cost.need.bind fun _ _ => (c_avk _).bind fun _ _ =>
    (c_id _).bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => Cost.h.bind fun _ _ => .pure).bind (m := 2) fun _ _ =>
    c_ite (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure) (Cost.pure.bind fun _ _ => Cost.h.bind fun _ _ => .pure).le) ?_
  simp only [List.length_nil]; omega
theorem th_len (l) : (thetas l).length = l.length := by simp [thetas]
theorem c_planS {l v f e} : Cost E (planS 4 Q G l v f e) (G.items.length * 217 + l.length * 117 + 900) := by
  refine (Cost.h.bind fun _ _ => (Cost.mapM fun _ _ => c_entry _ _).bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => (c_rec ..).bind fun _ _ =>
    Cost.h.bind fun _ _ => (c_rec ..).bind fun _ _ => Cost.h.bind fun _ _ => (Cost.mapM fun y _ => c_fix y).bind (m := (G.items.length + l.length + 7) * 109) fun _ e =>
    ((Cost.mapM fun y _ => c_link y).bind fun _ _ => (c_link _).bind fun _ _ => .pure).le ?_).le
  have := (ok_mapM.mp (ok_true.mpr e)).len
  simp only [th_len, List.length_append, List.length_cons, List.length_map, List.length_zip, List.length_range]; omega
attribute [local irreducible] Acct.addr Group.link Quiet in
theorem q_planS {l v f e} : Quiet E (planS 4 Q G l v f e) := by
  unfold planS record Payee.entry F Group.fix; dsimp only
  repeat' (first | exact q_link _ | exact q_addr _ _ | exact Quiet.pure | exact Quiet.h | apply Quiet.bind | apply Quiet.mapM | intro _)
theorem spell_ok : ∀ ws : List W, (spell ws).length = 32 * ws.length ∧ (List.range ws.length).map (fun i => num (val (((spell ws).drop (32 * i)).take 32))) = ws
  | [] => ⟨rfl, rfl⟩
  | w :: ws => by
    obtain ⟨h1, h2⟩ := spell_ok ws
    rw [show spell (w :: ws) = Wire.le 32 w.toNat ++ spell ws from rfl]
    refine ⟨by rw [List.length_append, Wire.le_len, h1, List.length_cons]; omega, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.drop_zero, List.take_left' (Wire.le_len _ _), Wire.val_le _ _ w.isLt]
    refine congr (congrArg _ (by simp [num])) (Eq.trans (List.map_congr_left fun i _ => ?_) h2)
    rw [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm, ← List.drop_drop, List.drop_left' (Wire.le_len _ _)]
theorem pack_spell (ws) : pack (spell ws) = num (spell ws).length :: ws := by
  obtain ⟨h1, h2⟩ := spell_ok ws; rw [pack, show ((spell ws).length + 31) / 32 = ws.length by omega, h2]
theorem sevens : ∀ {L : List (List W)}, (∀ e ∈ L, e.length = 7) → L.flatten.length = 7 * L.length ∧ (List.range L.length).map (fun i => (L.flatten.drop (7 * i)).take 7) = L
  | [], _ => ⟨rfl, rfl⟩
  | u :: L, h => by
    have k := h u List.mem_cons_self
    obtain ⟨h1, h2⟩ := sevens fun e m => h e (List.mem_cons_of_mem _ m)
    rw [List.flatten_cons, List.length_append, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.drop_zero, List.take_left' k]
    refine ⟨by omega, congrArg _ (Eq.trans (List.map_congr_left fun i _ => ?_) h2)⟩
    rw [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm, ← List.drop_drop, List.drop_left' k]
theorem ent_eq {x : Eff} {a b d f g L} (h1 : pack x.memo = a :: b :: d :: f :: 1 :: g :: List.flatten L) (h2 : ∀ e ∈ L, e.length = 7)
    (h3 : L.length = max 1 (x.rks.length - if x.ins = [] then 5 else 4)) : entries x = L := by
  obtain ⟨k1, k2⟩ := sevens h2
  unfold entries; dsimp only; rw [← h3, h1, if_pos ⟨by simp only [List.length_cons]; omega, rfl⟩]
  exact Eq.trans (List.map_congr_left fun i _ => by rw [← List.drop_drop]; rfl) k2
def Fit (E : Env) (a : Acct) (y : Item) : Prop := y.o.v ≤ MAX ∧ (y.role ≠ .out → y.own ≠ none) ∧ (y.role = .fee → y.em < 2 ^ 64 ∧ y.fm ≤ y.o.v) ∧
  ∀ j ∈ y.own, ∃ q, Ok E A (a.addr j) q ∧ q.2.2 = y.o.pk
theorem link_run {y avk} (h1 : Ok E A G.acct.avk avk) (h2 : Fit E G.acct y) : ∃ l, Ok E A (G.link y) l := by
  obtain ⟨y', k, _, _, _, h⟩ := item_run h1 ⟨h2.1, fun r => h2.2.1 (by simp [r]), fun r => ⟨(h2.2.2.1 r).1, (h2.2.2.1 r).2, fun n => absurd n (h2.2.1 (by simp [r]))⟩⟩
  simp only [Group.fix, ok_bind, ok_pure, ok_mapM] at k
  obtain ⟨q, k, rfl⟩ := k
  obtain ⟨r, o, _ | j, _⟩ := y
  · cases k; exact h
  · obtain ⟨u, a, b⟩ := h2.2.2.2 j rfl
    cases k with | cons k k' => cases k'; cases a.fn k; rwa [List.map_cons, List.headD_cons, b] at h
theorem rec_run {a : Acct} {avk x t v} (h1 : Ok E A a.avk avk) (hv : v ≤ MAX) (h2 : (pack x.memo).getD 1 0 = 0)
    (h3 : (pack x.memo).getD (2 + t) 0 = num v ^^^ E.H (.wf, [E.H (.wf, [a.vr, num 8]), num 10, 0, num t])) : ∃ q r,
    Ok E A (a.addr (E.H (.wf, [E.H (.wf, [a.vr, num 8]), num 9, 0]) ||| 2 ^ 255)) q ∧ Ok E A (record a x t) ⟨q.2.2, v, 0, r⟩ := by
  obtain ⟨q, k⟩ := addr_run h1 (E.H (.wf, [E.H (.wf, [a.vr, num 8]), num 9, 0]) ||| 2 ^ 255)
  simp only [record, F, ok_bind, ok_pure, ok_h, hs_all, h2, h3]
  exact ⟨q, _, k, _, rfl, _, rfl, q, k, _, rfl, _, rfl, by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hv (by decide))]⟩
theorem high (w : W) : 2 ^ 128 ≤ (w ||| 2 ^ 255).toNat := by rw [BitVec.toNat_or]; exact Nat.le_trans (by decide +kernel) Nat.right_le_or
theorem th_mem {l y} (h1 : y ∈ thetas l) : ∃ b ∈ l, ∃ t, y = { b with theta := t } :=
  let ⟨u, a, b⟩ := List.mem_map.mp h1; ⟨u.1, List.fst_mem_of_mem_zipIdx a, _, b.symm⟩
theorem th_map {β : Type} (l) (p : Item → Bool) (g : Item → β) (h1 : ∀ y t, p { y with theta := t } = p y := by intros; rfl)
    (h2 : ∀ y t, g { y with theta := t } = g y := by intros; rfl) : ((thetas l).filter p).map g = (l.filter p).map g := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 l]
  simp only [thetas, List.filter_map, List.map_map, Function.comp_def, h1, h2]
theorem th_nodup {l : List Item} (h1 : l.length < 2 ^ 256) : ((thetas l).map (·.theta)).Nodup := by
  rw [show (thetas l).map (·.theta) = (l.zipIdx.map (·.2)).map num by simp [thetas, -List.zipIdx_map_snd], List.zipIdx_map_snd]
  exact List.pairwise_map.mpr ((List.nodup_range' (step := 1)).imp_of_mem fun a b n e => n (num_inj (by have := List.mem_range'_1.mp a; omega) (by have := List.mem_range'_1.mp b; omega) e))
theorem pairs {α β : Type} {R : α → β → Prop} : ∀ {s : List (α × β)}, (∀ u ∈ s, R u.1 u.2) → All2 R (s.map (·.1)) (s.map (·.2))
  | [], _ => .nil | u :: _, h => .cons (h u List.mem_cons_self) (pairs fun u m => h u (List.mem_cons_of_mem _ m))
theorem check_run {a : Ask} {y ks avk m es us} (h1 : Ok E A (load a.d) y) (h2 : Ok E A (a.js.mapM (tkey a.d y.2)) ks) (h3 : Ok E A y.2.avk avk) (hm : Ok E A a.x.m m)
    (lk : Ok E A (a.items.mapM (Group.link ⟨y.2, a.items, a.ins⟩)) (a.x.links.tail ++ a.x.links.take 1)) (p0 : y.2.alg = y.1.alg ∧ y.1.key ∈ y.2.ks) (p1 : a.ins = a.x.ins.map (·.id))
    (p2 : ∀ i ∈ a.x.ins, a.d.copy.isNone ∧ (i.alg, i.key) ∈ ks) (p3 : a.x.rks.Pairwise (· < ·))
    (la : if a.x.on then ∃ e < c.emax, (a.items.filter (·.role = .fee)).map (·.em) = [e] else a.x.exp ≠ 0)
    (co : a.coin < (a.items.filter (·.role = .spend)).length + a.ins.length) (he : Ok E A (a.l.mapM (·.entry Q ((pack a.x.memo).getD 1 0))) es)
    (hb : a.x.on → Ok E A (built Q ⟨y.2, a.items, a.ins⟩ a.x a.l) ())
    (ho : Ok E A (a.own.toList.mapM fun i => do need (a.x.ins ≠ [] ∧ (← get a.x.outs[i]?).1 = (← back a.d y.2 a.x))) us)
    (p4 : ∀ y ∈ a.items, (y.role = .fee → y.own ≠ none) ∧ (y.role = .spend ∨ y.own.all (2 ^ 128 ≤ ·.toNat)))
    (p5 : ((a.items.filter fun y => y.role = .out ∧ y.own = none).map (·.o.at 0)).Perm ((a.l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩)) :
    ∃ z, Ok E A (check Q c a) z := by
  obtain ⟨cl, hcl⟩ := links_run (E := E) (a.x.links.tail ++ a.x.links.take 1) (E.H (.c0, []))
  obtain ⟨id, hid, _⟩ := ok_bind.mp hm
  have one : a.x.ins ≠ [] → a.d.copy.isNone := fun n => let ⟨i, k⟩ := List.exists_mem_of_ne_nil _ n; (p2 i k).1
  have pm : (a.x.links.tail ++ a.x.links.take 1).Perm a.x.links := by cases a.x.links; exact .nil; simp
  have nd : a.x.links.Nodup := by
    unfold Eff.links; split
    · exact List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr ((lt_nodup p3).imp fun n e => n (Prod.mk.inj e).2)⟩
    · exact .nil
  obtain ⟨n, hn⟩ : ∃ n, ∀ s w g, Shown.last c ⟨s, true, ⟨y.2, a.items, a.ins⟩, a.x, [], [], w, g⟩ = some n := by
    split at la
    · obtain ⟨e, k1, k2⟩ := la; exact ⟨_, fun _ _ _ => by simp only [Shown.last, *]; simp [k1]; rfl⟩
    · exact ⟨_, fun _ _ _ => by simp only [Shown.last, *]; rfl⟩
  simp only [check, press, approval, ok_bind, ok_need, ok_pure, ok_h, ok_get, hs_all]
  suffices t : ∀ f : W → Shown × Screen, ∀ u, ∃ z, Ok E A (if a.d.copy.isNone then do pure (f (← F (← F a.d.sd 24) 16 u)) else do pure (f (← F (← pure 0) 16 u))) z from
    ⟨_, y, h1, ks, h2, _, ⟨(), ⟨p0.1, p0.2, fun i hi => (p2 i (List.mem_filter.mp hi).1).2, p1 ▸ List.Subset.refl _, nofun, fun k => ⟨by
        obtain ⟨_, _, _, _, ⟨_, e, _⟩ | ⟨_, _, e, _⟩⟩ := load_open h1
        · exact e
        · have := one fun j => k (by rw [p1, j]; rfl); rw [e] at this; exact (nomatch this), fun on => by
        rw [if_pos on] at la; obtain ⟨e, _, k2⟩ := la
        obtain ⟨i, hi, _⟩ := List.mem_map.mp (k2 ▸ List.mem_cons_self : e ∈ _)
        exact ⟨i, (List.mem_filter.mp hi).1, of_decide_eq_true (List.mem_filter.mp hi).2⟩⟩⟩, _, lk, _, ok_mapM.mpr .nil, _, ok_mapM.mpr .nil, (),
      ⟨by simpa using pm.nodup_iff.mpr nd, by simpa only [List.map_nil, List.append_nil] using pm.subset, fun _ => pm.symm.subset, .inr (p1 ▸ pick_all)⟩, _, hm, _, rfl, _,
      ⟨_, hm, _, hcl, _, h3, rfl⟩, _, map_run fun _ _ => ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_pure.mpr rfl⟩, rfl⟩, n, hn ..,
      _, map_run fun _ _ => ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_pure.mpr rfl⟩, _, List.getElem?_eq_getElem (by simpa using co), es, he,
      (), ok_ite.mpr ((Classical.em _).imp (fun h => ⟨h, hb h⟩) fun h => ⟨h, ok_pure.mpr rfl⟩), us, ok_mapM.mpr ((ok_mapM.mp ho).imp fun _ _ h => by
        simp only [ok_bind, ok_need] at h ⊢; obtain ⟨_, b1, _, b2, b3, b4⟩ := h; exact ⟨_, b1, _, b2, one b3, b4⟩), (), ⟨rfl, p3, p4, p5⟩, _, h3, _, hid,
      _, map_run fun _ _ => ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_pure.mpr rfl⟩, (t _ _).choose_spec⟩
  intro f u; split <;> simp only [F, ok_bind, ok_pure, ok_h, hs_all] <;> exact ⟨_, _, rfl, _, rfl, rfl⟩
end PrimeDesign.ScreenTakes
