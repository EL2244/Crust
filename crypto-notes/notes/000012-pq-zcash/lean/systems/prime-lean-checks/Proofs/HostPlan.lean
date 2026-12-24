import Proofs.WireCompleteness
import Proofs.LiveNames
import Proofs.LiveCut
import Proofs.PageWords
import HostPrograms.GroupPlan
import Proofs.PackCalls
import Proofs.PressGives
/-! Device and transaction rules take the host's plan. -/
set_option linter.deprecated false
namespace PrimeDesign.PlanSweep
variable {α β : Type} {E : Env} {C : Ev → Prop} {G : Group}
theorem c_ite {p : Prop} [Decidable p] {x y : Pg α} {n : Nat} (h1 : Cost E x n) (h2 : Cost E y n) : Cost E (if p then x else y) n := by split <;> assumption
theorem c_avk (a : Acct) : Cost E a.avk 49 := (Cost.need.bind (m := 49) fun _ hn =>
  ((Cost.mapM (n := 1) fun _ _ => Cost.h).bind fun _ _ =>
    (tree_cost (k := 0) fun _ => .pure).bind fun _ _ => Cost.h.bind fun _ _ => .h).le (by have := (ok_need.mp (ok_true.mpr hn)).2.2.2.1; omega))
theorem c_addr (a : Acct) (i) : Cost E (a.addr i) 53 :=
  (c_avk a).bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure
theorem c_rk (y : Act) : Cost E y.rk 3 := Cost.need.bind (m := 3) fun _ _ => c_ite
  (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .h) (Cost.h.bind fun _ _ => .h).le
theorem c_fcw (o : Note) (au) {n f} : Cost E (o.fcw au n f) 3 := Cost.need.bind (m := 3) fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .h
theorem c_link (y : Item) : Cost E (G.link y) 109 := by
  have l : ∀ au, Cost E (if y.role = .fee then do pure (true, ← y.o.fcw au y.em y.fm) else do pure (false, ← Act.rk ⟨y.role = .spend, y.o, y.theta, au⟩) : Pg Link) 3 :=
    fun au => c_ite ((c_fcw _ _).bind fun _ _ => .pure) ((c_rk _).bind fun _ _ => .pure)
  refine (Cost.need.bind fun _ _ => (Cost.mapM (n := 53) fun _ _ => (c_addr _ _).bind fun _ _ => Cost.need.bind fun _ _ => .pure).bind (m := 54) fun _ _ => ?_).le
    (by cases y.own <;> simp)
  exact c_ite (Cost.pure.bind fun _ _ => l _).le ((c_avk _).bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => l _)
theorem opt_len (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp
theorem c_fix (y : Item) : Cost E (G.fix y) 108 := ((Cost.mapM fun _ _ => c_addr _ _).bind fun _ _ => .pure).le (by have := opt_len y.own; omega)
theorem c_plan : Cost E (planK G) (G.items.length * 217 + 218) := by
  refine ((Cost.mapM fun y _ => c_fix y).bind (m := G.items.length * 109) fun _ e => ((Cost.mapM fun y _ => c_link y).bind fun _ _ => .pure).le ?_).le
  have := (ok_mapM.mp (ok_true.mpr e)).len; omega
theorem c_links : ∀ (l : List Link) (z : W), Cost E (links z l) l.length
  | [], _ => .pure
  | _ :: l, _ => (Cost.h.bind fun _ _ => c_links l _).le (by simp only [List.length_cons]; omega)
theorem c_far (y : Far) : Cost E y.link 3 := Cost.need.bind (m := 3) fun _ _ =>
  c_ite (Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure) ((Cost.h.bind fun _ _ => .h).bind fun _ _ => .pure).le
theorem c_press {s wh} {x : Eff} {seen far} : Cost E (press s wh G x seen far) (G.items.length * 219 + (x.ins.length + seen.length + far.length) * 5 + 200) := by
  refine (Cost.need.bind fun _ _ => (Cost.mapM fun y _ => c_link y).bind (m := G.items.length + (x.ins.length + seen.length + far.length) * 5 + 67) fun ws hw => ?_).le
  have := (ok_mapM.mp (ok_true.mpr hw)).len
  have : (x.pick G.ins).length ≤ x.ins.length := List.length_filter_le ..
  refine ((Cost.mapM fun y _ => c_rk y).bind fun _ _ => (Cost.mapM fun y _ => c_far y).bind fun _ _ => Cost.need.bind fun _ _ => (c_m x).bind fun _ _ => Cost.h.bind fun _ _ =>
    ((c_m x).bind fun _ _ => (c_links _ _).bind fun _ _ => (c_avk _).bind fun _ _ => .h).bind fun _ _ =>
    (Cost.mapM (n := 1) fun _ _ => Cost.h.bind fun _ _ => .pure).bind fun _ _ => .pure).le ?_
  omega
abbrev A : Ev → Prop := fun _ => True
theorem hs_all {t l w} : Hs E A t l w ↔ E.H (t, l) = w := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem links_run : ∀ (l : List Link) (z : W), ∃ w, Ok E A (links z l) w
  | [], z => ⟨z, ok_pure.mpr rfl⟩
  | _ :: l, _ => let ⟨w, h⟩ := links_run l _; ⟨w, ok_foldlM_cons.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), h⟩⟩
theorem map_run {f : α → Pg β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, Ok E A (f a) (g a)) → Ok E A (l.mapM f) (l.map g)
  | [], _ => ok_mapM.mpr .nil
  | a :: _, h => ok_mapM.mpr (.cons (h a List.mem_cons_self) (ok_mapM.mp (map_run fun a m => h a (List.mem_cons_of_mem _ m))))
theorem tree_run {t s} {f : List α → W} : ∀ d l, ∃ w, Ok E A (tree t (fun l => pure (f l)) s d l) w
  | 0, _ => ⟨_, ok_pure.mpr rfl⟩
  | d + 1, _ => let ⟨_, a⟩ := tree_run d _; let ⟨_, b⟩ := tree_run d _; ⟨_, ok_bind.mpr ⟨_, a, ok_bind.mpr ⟨_, b, ok_h.mpr (hs_all.mpr rfl)⟩⟩⟩
def zero (i : Item) : Item := if i.own = none then i else { i with o := { i.o with pk := 0 } }
theorem item_run {y : Item} {avk : W} (h1 : Ok E A G.acct.avk avk)
    (h2 : y.o.v ≤ MAX ∧ (y.role = .spend → y.own ≠ none) ∧ (y.role = .fee → y.em < 2 ^ 64 ∧ y.fm ≤ y.o.v ∧ (y.own = none → y.fm = y.o.v))) :
    ∃ y', Ok E A (G.fix y) y' ∧ zero y' = zero y ∧ y'.role = y.role ∧ y'.theta = y.theta ∧ ∃ l, Ok E A (G.link y') l := by
  obtain ⟨q, ak, hq, hz, hak⟩ : ∃ q ak, Ok E A (y.own.toList.mapM G.acct.addr) q ∧ (y.own = none → q = []) ∧
      Ok E A (y.own.toList.mapM fun j => do let u ← G.acct.addr j; need (u.2.2 = (q.map (·.2.2)).headD y.o.pk); pure u.1) ak := by
    cases y.own with
    | none => exact ⟨[], [], ok_mapM.mpr .nil, fun _ => rfl, ok_mapM.mpr .nil⟩
    | some j =>
      obtain ⟨u, hu⟩ : ∃ u, Ok E A (G.acct.addr j) u := by
        simp only [Acct.addr, ok_bind, ok_pure, ok_h, hs_all]; exact ⟨_, _, h1, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩
      exact ⟨[u], [u.1], ok_mapM.mpr (.cons hu .nil), nofun, ok_mapM.mpr (.cons (ok_bind.mpr ⟨u, hu, ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_pure.mpr rfl⟩⟩) .nil)⟩
  refine ⟨_, ok_bind.mpr ⟨q, hq, ok_pure.mpr rfl⟩, ?_, rfl, rfl, ?_⟩
  · unfold zero; dsimp only; split
    · rw [hz ‹_›]; rfl
    · rfl
  obtain ⟨role, o, own, theta, k, em, fm⟩ := y
  cases role <;> simp only [Group.link, Act.rk, rkIn, rkOut, Note.fcw, Note.cm, ite_true, reduceCtorEq, ite_false, decide_true, decide_false, Bool.false_eq_true,
    ok_bind, ok_need, ok_pure, ok_h, hs_all]
  · exact ⟨_, (), ⟨h2.1, fun _ => h2.2.1 rfl, nofun⟩, ak, hak, _, rfl, _, ⟨(), h2.1, _, rfl, _, rfl, rfl⟩, rfl⟩
  · exact ⟨_, (), ⟨h2.1, nofun, nofun⟩, ak, hak, avk, h1, _, rfl, _, rfl, _, ⟨(), h2.1, _, rfl, rfl⟩, rfl⟩
  · exact ⟨_, (), ⟨h2.1, nofun, fun _ e => ((h2.2.2 rfl).2.2 e).symm⟩, ak, hak, avk, h1, _, rfl, _, rfl, _, ⟨(), ⟨(h2.2.2 rfl).1, (h2.2.2 rfl).2.1⟩, _, rfl, _, rfl, rfl⟩, rfl⟩
theorem link_kind {y : Item} {l : Link} (h1 : Ok E C (G.link y) l) : l.1 = decide (y.role = .fee) ∧
    (l.1 = false → ∃ u : Act, u.theta = y.theta ∧ Ok E C u.rk l.2) := by
  obtain ⟨_, _, _, _, _, ⟨h2, h3, _⟩ | ⟨h2, h3, h4⟩⟩ := AuthorityProofs.link_open h1
  · exact ⟨by simp [h2, h3], by simp [h3]⟩
  · exact ⟨by simp [h2, h3], fun _ => ⟨_, rfl, h4⟩⟩
attribute [local irreducible] Acct.avk Acct.addr Act.rk approval Eff.m Tx.ok Quiet in
theorem q_link (y : Item) : Quiet E (G.link y) := by unfold Group.link Note.fcw; dsimp only; quiet'
/-- An rk shows its theta. -/
def Th (E : Env) (C : Ev → Prop) (θ : W) (l : Link) : Prop := l.1 = false → ∃ al au t u, Hs E C .rk [al, au] l.2 ∧ Hs E C t (θ :: u) al
theorem th_act {y : Act} {b w} (h1 : Ok E C y.rk w) : Th E C y.theta (b, w) := fun _ => by
  obtain ⟨_, _, a, ⟨_, _, _, b⟩ | ⟨_, b⟩⟩ := AuthorityProofs.act_open h1 <;> exact ⟨_, _, _, _, a, b⟩
theorem far_ok {y : Far} {l} (h1 : Ok E C y.link l) : l.1 = y.fee ∧ Th E C y.a l := by
  simp only [Far.link, rkIn, ok_bind, ok_ite, ok_h, ok_pure] at h1
  obtain ⟨_, _, ⟨b, _, _, x, _, w, _, rfl⟩ | ⟨_, w, ⟨x, h2, h3⟩, rfl⟩⟩ := h1
  · exact ⟨rfl, fun e => by rw [show _ = true from b] at e; cases e⟩
  · exact ⟨rfl, fun _ => ⟨_, _, _, _, h3, h2⟩⟩
theorem le1 : ∀ {l : List α}, l.length ≤ 1 → l.Pairwise fun _ _ => False
  | [], _ => .nil | [_], _ => List.pairwise_singleton _ _ | _ :: _ :: _, h => by simp at h
theorem th_nd (g : Good E C) {ts ls} (h1 : All2 (Th E C) ts ls) (h2 : ts.Nodup) (h3 : (ls.filter (·.1)).length ≤ 1) : ls.Nodup := by
  refine ((h1.pairwise (Q := fun a b => a.1 = false → a ≠ b) (fun _ _ _ _ a b n f e => ?_) h2).and (List.pairwise_filter.mp (le1 h3))).imp fun {a _} h e => ?_
  · subst e
    obtain ⟨_, _, _, _, a1, a2⟩ := a f
    obtain ⟨_, _, _, _, b1, b2⟩ := b f
    cases (List.cons.inj (g.hs a1 b1).2).1
    exact n (List.cons.inj (g.hs a2 b2).2).1
  · cases k : a.1
    · exact h.1 k e
    · exact h.2 k (e ▸ k)
theorem good_cl {X} (np : ¬ Pair E X) : Good E (CL X) :=
  ⟨fun x y hx hy e => Classical.byContradiction fun n => np ⟨x, hx, .inr ⟨y, hy, n, e⟩⟩, fun _ _ h => h, fun x hx e => np ⟨x, hx, .inl e⟩⟩
/-- What the plan gives. -/
structure Planned (E : Env) (G : Group) (ys : List Item) (ws : List Link) : Prop where
  run : Ok E A (planK G) (ys, sorted ((ws.filter (!·.1)).map (·.2)), ((ws.filter (·.1)).headD default).2)
  lk : Ok E A (ys.mapM G.link) ws
  avk : ∃ w, Ok E A G.acct.avk w
  like : ys.map zero = G.items.map zero
  kind : ws.map (·.1) = G.items.map fun y => decide (y.role = .fee)
  nd : ∀ X, (planK G).log E ⊆ X → ¬ Pair E X → ((ws.filter (!·.1)).map (·.2)).Nodup ∧ All2 (Th E (CL X)) (G.items.map (·.theta)) ws
theorem planned {s u} (h0 : Ok E A (plain s G) u) : (G.acct.alg = s.alg ∧ s.key ∈ G.acct.ks ∧ G.items.length ≤ 4096) ∧ ∃ ys ws, Planned E G ys ws := by
  simp only [plain, ok_bind, ok_need] at h0
  obtain ⟨_, ⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ := h0
  obtain ⟨avk, h1⟩ : ∃ w, Ok E A G.acct.avk w := let ⟨_, k⟩ := tree_run (E := E) (t := .kn) (s := 1) (f := (·.headD 0)) 4 _
    ⟨_, ok_bind.mpr ⟨(), ok_need.mpr ⟨a2, a4⟩, ok_bind.mpr ⟨_, map_run fun _ _ => ok_h.mpr (hs_all.mpr rfl), ok_bind.mpr ⟨_, k,
      ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_h.mpr (hs_all.mpr rfl)⟩⟩⟩⟩⟩
  obtain ⟨ys, hy⟩ := All2.of_forall fun y hy => item_run h1 (a7 y hy)
  obtain ⟨ws, hw⟩ := All2.of_forall fun y m => let ⟨_, _, h, _⟩ := hy.right y m; h.2.2.2.2
  have k1 := ok_mapM.mpr (hy.imp fun _ _ h => h.1)
  have k2 := ok_mapM.mpr hw
  refine ⟨⟨a1, a3, a5⟩, ys, ws, ok_bind.mpr ⟨_, k1, ok_bind.mpr ⟨_, k2, ok_pure.mpr rfl⟩⟩, k2, ⟨_, h1⟩,
    All2.map_eq.mp (hy.flip.imp fun _ _ h => h.2.1), All2.map_eq.mp ((hw.flip.comp hy).imp fun l y ⟨y', h, h'⟩ => h'.2.2.1 ▸ (link_kind h).1), fun X hX np => ?_⟩
  have g := good_cl np
  have k4 : Ok E (CL X) (ys.mapM G.link) ws := ok_of k2.1 (Quiet.mapM q_link) fun e he => hX (by
    unfold planK; rw [log_ok k1.1, log_ok k2.1]; simp only [List.mem_append, he, true_or, or_true])
  have t : ys.Pairwise fun a b => a.theta ≠ b.theta := hy.pairwise (fun _ _ _ _ h h' n => h.2.2.2.1 ▸ h'.2.2.2.1 ▸ n) (List.pairwise_map.mp a6)
  refine ⟨List.pairwise_map.mpr (List.pairwise_filter.mpr ((ok_mapM.mp k4).pairwise (fun y y' l l' h h' n p p' e => ?_) t)),
    all2_ml ((hy.comp (ok_mapM.mp k4).flip).imp fun _ _ ⟨_, h, k⟩ f => let ⟨_, e, a⟩ := (link_kind k).2 f; h.2.2.2.1 ▸ e ▸ th_act a f)⟩
  obtain ⟨u, e1, h3⟩ := (link_kind h).2 (by simpa using p)
  obtain ⟨u', e2, h4⟩ := (link_kind h').2 (by simpa using p')
  exact n (e1 ▸ e2 ▸ (AuthorityProofs.act_inj g h3 (e ▸ h4)).2.2.2)
theorem m_run {x : Eff} (h1 : x.vb.natAbs ≤ MAX ∧ (x.rks = [] → x.vb = 0) ∧ (∀ i ∈ x.ins, i.amt ≤ MAX ∧ i.alg < 256) ∧ (∀ o ∈ x.outs, o.2 ≤ MAX) ∧
    (x.on = false → x.rks = [] ∧ x.fcw = 0 ∧ x.memo = []) ∧ x.exp < 2 ^ 32) : ∃ m, Ok E A x.m m := by
  obtain ⟨b, hb⟩ : ∃ b, Ok E A x.bundle b := by
    unfold Eff.bundle; split <;> simp only [ok_bind, ok_h, hs_all]
    · exact ⟨_, _, rfl, _, rfl, rfl⟩
    · exact ⟨_, rfl⟩
  simp only [Eff.m, Eff.txid, ok_bind, ok_need, ok_h, hs_all]
  exact ⟨_, _, ⟨(), h1, _, rfl, _, rfl, _, rfl, b, hb, rfl⟩, _, map_run fun _ _ => ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_h.mpr (hs_all.mpr rfl)⟩, rfl⟩
theorem press_run {s ys ws m} {wh : Bool} {x : Eff} {seen : List Act} {far : List Far} {fs gs} (P : Planned E G ys ws) (hm : Ok E A x.m m)
    (hf : Ok E A (seen.mapM (·.rk)) fs) (hg : Ok E A (far.mapM (·.link)) gs) (h1 : G.acct.alg = s.alg ∧ s.key ∈ G.acct.ks ∧
    (∀ i ∈ x.pick G.ins, (i.alg, i.key) ∈ s.tks) ∧ G.ins ⊆ x.ins.map (·.id) ∧ (∀ y ∈ seen, y.spend = false) ∧
    (G.ins ≠ [] → G.acct = s.acct ∧ (x.on → ∃ y ∈ ys, y.role = .fee)))
    (h2 : (ws ++ fs.map (false, ·) ++ gs).Nodup ∧ ws ++ fs.map (false, ·) ++ gs ⊆ x.links ∧ (wh → x.links ⊆ ws) ∧ (x.on ∨ x.pick G.ins = x.ins)) :
    ∃ p, Ok E A (press s wh { G with items := ys } x seen far) p ∧ p.signed.tail = (x.pick G.ins).map fun i => (i.alg, i.key, E.H (.tsig, [m, i.id])) := by
  obtain ⟨_, h3⟩ := P.avk
  obtain ⟨cl, hcl⟩ := links_run (E := E) ws (E.H (.c0, []))
  simp only [press, approval, ok_bind, ok_need, ok_pure, ok_h, hs_all]
  exact ⟨_, ⟨(), h1, ws, P.lk, _, hf, _, hg, (), h2, _, hm, _, rfl, _,
    ⟨_, hm, _, hcl, _, h3, rfl⟩, _, map_run fun _ _ => ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_pure.mpr rfl⟩, rfl⟩, rfl⟩
theorem ok_run {s : Seed} {sg m} {b : Body} (hs : ∀ k ∈ s.tks, ∀ m, E.vf k.1 k.2 m (sg (k.1, k.2, m))) (hm : Ok E A b.eff.m m) (h1 : ∀ i ∈ b.eff.ins, (i.alg, i.key) ∈ s.tks)
    (h2 : b.pairs.length = b.eff.rks.length ∧ b.fee ≤ MAX ∧ b.eff.rks.Pairwise (· < ·) ∧ (if b.eff.on then 0 ∉ b.words else True ∧ b.fee = 0) ∧
    ((b.eff.outs.map (·.2)).sum : Nat) ≤ amts b.eff.ins + b.eff.vb + b.fee ∧ (b.eff.outs ≠ [] ∨ b.eff.rks ≠ [] → b.eff.ins = [] → 0 < b.eff.vb + b.fee)) :
    ∃ id, Ok E A (Tx.mk b ((b.eff.ins.map fun i => (i.alg, i.key, E.H (.tsig, [m, i.id]))).map sg) none).ok id := by
  obtain ⟨id, hid, _⟩ := ok_bind.mp hm
  simp only [Tx.ok, ok_bind, ok_need]
  refine ⟨id, (), ⟨h2.1, h2.2.1, h2.2.2.1, nofun, h2.2.2.2.1, by simp, h2.2.2.2.2⟩, m, hm, _, map_run (g := fun _ => ()) fun y hy => ?_, hid⟩
  rw [List.map_map, ← List.map_id b.eff.ins, List.map_map, List.zip_map'] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact ok_bind.mpr ⟨_, ok_h.mpr (hs_all.mpr rfl), ok_sig.mpr ⟨hs _ (h1 i hi) _, trivial, ok_pure.mpr rfl⟩⟩
theorem pick_all {x : Eff} : x.pick (x.ins.map (·.id)) = x.ins := List.filter_eq_self.mpr fun _ hi => decide_eq_true (List.mem_map_of_mem hi)
theorem Planned.len {ys ws} (P : Planned E G ys ws) : ys.length = G.items.length ∧ ws.length = G.items.length :=
  ⟨by simpa using congrArg List.length P.like, by simpa using congrArg List.length P.kind⟩
theorem split_perm (ws : List Link) : ws.Perm (ws.filter (·.1) ++ (sorted ((ws.filter (!·.1)).map (·.2))).map (false, ·)) := by
  refine (List.filter_append_perm (·.1) ws).symm.trans (.append_left _ (.trans (.of_eq ?_) ((sorted_perm _).symm.map _)))
  rw [List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left fun a ha => Prod.ext (by simpa using (List.mem_filter.mp ha).2) rfl)
theorem Planned.fees {ys ws} (P : Planned E G ys ws) : (ws.filter (·.1)).length = (G.items.filter (·.role = .fee)).length := by
  have := congrArg (List.countP id) P.kind
  rwa [List.countP_map, List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter] at this
end PrimeDesign.PlanSweep
