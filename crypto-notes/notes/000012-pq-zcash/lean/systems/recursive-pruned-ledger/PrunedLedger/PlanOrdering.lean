import PrunedLedger.PaddedPlans
import PrunedLedger.DevicesAcceptPlans
import PrunedLedger.DuePlanPasses
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {Q : Kem} {O : Order}
theorem ceil_le {a b : Nat} (h : 0 < b) : a ≤ b * ((a + b - 1) / b) := by
  have := Nat.div_add_mod (a + b - 1) b; have := Nat.mod_lt (a + b - 1) h; omega
theorem le_ceil {a b c : Nat} (h : 0 < b) (l : a ≤ b * c) : (a + b - 1) / b ≤ c :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 (by rw [Nat.succ_mul, Nat.mul_comm]; omega))
theorem chunks11 (t : List Nat) : ∀ L : List (List Nat), (∀ e ∈ L, e.length = 11) → L.flatten.length = 11 * L.length ∧
    (List.range L.length).map (fun i => ((L.flatten ++ t).drop (11 * i)).take 11) = L
  | [], _ => ⟨rfl, rfl⟩
  | e :: L, h => by
    obtain ⟨a, b⟩ := chunks11 t L fun x m => h x (.tail _ m)
    have l := h e (.head _)
    refine ⟨by rw [List.flatten_cons, List.length_append, a, l, List.length_cons]; omega, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, List.append_assoc]
    congr 1
    · exact List.take_left' l
    · refine .trans (List.map_congr_left fun i _ => ?_) b
      simp only [Function.comp, Nat.mul_succ, Nat.add_comm _ 11, ← List.drop_drop, List.drop_left' l]
theorem few_idx {α} (l : List α) (f : α → Nat) (nd : (l.map f).Nodup) (p : α → Bool) (a m : Nat)
    (h : ∀ x ∈ l, p x → a ≤ f x ∧ f x < a + m) : (l.filter p).length ≤ m := by
  simpa using (List.subperm_of_subset (l₂ := List.range' a m) (nd.sublist (List.filter_sublist.map f)) fun i k => by
    obtain ⟨x, g, rfl⟩ := List.mem_map.1 k; exact List.mem_range'_1.2 (h x (List.mem_filter.1 g).1 (List.mem_filter.1 g).2)).length_le
namespace Order
theorem req_n (h : 0 < O.r.C) : (O.req H).n = O.r.C * O.c := by
  have := (ceil_le (a := O.used) h).trans (Nat.mul_le_mul_left _ ((le_max_left ..).trans (le_max_right ..)) : _ ≤ _ * O.c)
  simp [req, Req.n, used] at this ⊢; omega
theorem job_c (h : 0 < O.r.C) (m) : (O.job0 H m).c T = O.c := by
  show ((O.req H).n + O.r.C - 1) / O.r.C = _
  rw [req_n h, Nat.add_sub_assoc h, Nat.mul_add_div h, Nat.div_eq_of_lt (by omega)]; rfl
theorem ord_nd : (((order H (O.A.keys H) (O.req H) O.z _root_.id).zipIdx).map (·.1.2)).Nodup := by
  have : ((order H (O.A.keys H) (O.req H) O.z _root_.id).map (·.2)).Nodup :=
    (order_perm.map Prod.snd).nodup_iff.2 (by simp [List.nodup_range'])
  rwa [← List.zipIdx_map_fst 0 (order ..), List.map_map] at this
theorem Ok.job (hT : T.Ok) (hs : T.Sound) (k : O.Ok T H S Q) (m) : (O.job0 H m).Ok T H S := by
  have C : 0 < O.r.C := (hT.par _ k.row).C
  have p := List.perm_insertionSort (fun a b : Signer => a.place ≤ b.place) O.sg
  have : Std.Total fun a b : Signer => a.place ≤ b.place := ⟨fun _ _ => Nat.le_total ..⟩
  have : IsTrans Signer fun a b => a.place ≤ b.place := ⟨fun _ _ _ => Nat.le_trans⟩
  refine ⟨k.row, rfl, k.req, by rw [job_c C]; exact req_n C, ⟨k.thr.1, k.thr.2, ?_⟩,
    fun f => ((hs.row _ k.row).2.2.1 f) ▸ k.thr.2, k.d3, ⟨p.length_eq.trans k.sg.1, ((List.pairwise_insertionSort _ _).and
      (List.pairwise_map.1 ((p.map _).nodup_iff.2 k.sg.2.1))).imp fun a => Nat.lt_of_le_of_ne a.1 a.2, k.sg.2.2.1,
      fun s m => k.sg.2.2.2 s (p.mem_iff.1 m)⟩, (req_n C).symm ▸ k.pads⟩
  rw [job_c C]
  exact (ceil_le (hs.row _ k.row).1).trans (Nat.mul_le_mul_left _ ((le_max_right ..).trans (le_max_right ..)))
theorem outs_eq (hP : (T.par O.r).Ok) (m) : outsOf ((O.job0 H m).plan T H).run =
    ((order H (O.A.keys H) (O.req H) O.z _root_.id).zipIdx.filter (·.1.1.isRight)).map fun x =>
      (⟨(x.1.1.getRight?.getD (0, 0)).1, (x.1.1.getRight?.getD (0, 0)).2, O.ψ H x.1.2, O.coins H 3 x.1.2⟩, x.2) := by
  simp only [outsOf, Job.plan, M.plan, Run.acts, List.flatMap_map, dcell]
  rw [flat_items (show (T.par (O.job0 H m).r).Ok from hP), pitems, List.map_map, List.zipIdx_map, List.filter_map, List.map_map]
  refine (congrArg _ (List.filter_congr ?_)).trans (List.map_congr_left ?_)
  · rintro ⟨⟨x | x, i⟩, p⟩ - <;> rfl
  · rintro ⟨⟨x | x, i⟩, p⟩ h
    · cases (List.mem_filter.1 h).2
    · rfl
theorem out_cases {y n pl} (h : ((.inr y, n), pl) ∈ (order H (O.A.keys H) (O.req H) O.z _root_.id).zipIdx) :
    O.ins.length ≤ n ∧ ((∃ u, O.ps[n - O.ins.length]? = some u ∧ y = (u.pk, u.v)) ∨
      (n + 1 = O.used ∧ y = ((O.a H).pk H O.k, O.v)) ∨ y = (0, 0)) := by
  obtain ⟨a, b⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.1
    ((mem_num (order_perm.mem_iff.1 (List.fst_mem_of_mem_zipIdx h))).2.2 y rfl)
  simp only [req, List.getElem?_append, List.length_map, List.getElem?_map, List.getElem?_cons] at a b
  refine ⟨a, ?_⟩
  split at b
  · obtain ⟨u, p, q⟩ := Option.map_eq_some_iff.1 b; exact .inl ⟨u, p, q.symm⟩
  · split at b
    · exact .inr (.inl ⟨by unfold used; omega, (Option.some.inj b).symm⟩)
    · exact .inr (.inr (List.eq_of_mem_replicate (List.mem_of_getElem? b)))
theorem few (hP : (T.par O.r).Ok) (rq : (O.req H).Ok (T.par O.r) H (O.A.keys H)) (h : O.ps.length ≤ 3) : O.Few T H Q := by
  rw [Few, ownCount, show ((O.job T H Q).plan T H).run.lastFee = _ from (plan_device hP rq).2.1]
  rw [show (Option.filter _ _).toList.length = 0 by simp [req], Nat.add_zero, job, outs_eq hP, List.filter_map, List.length_map, List.filter_filter]
  refine (few_idx _ _ ord_nd _ O.ins.length (O.ps.length + 1) ?_).trans (by omega)
  rintro ⟨⟨y | y, n⟩, pl⟩ m p
  · simp at p
  obtain ⟨a, ⟨u, b, -⟩ | ⟨b, -⟩ | rfl⟩ := out_cases m
  · have := (List.getElem?_eq_some_iff.1 b).1; exact ⟨a, by simp only; omega⟩
  · exact ⟨a, by simp only [used] at b ⊢; omega⟩
  · simp at p
theorem Ok.d5 (hT : T.Ok) (k : O.Ok T H S Q) (f : O.Few T H Q) :
    D5 H Q (O.a H) O.r ((O.job T H Q).plan T H).run O.ps := by
  have hP := hT.par _ k.row
  have c : ((O.job T H Q).plan T H).run.eff.c = O.c := Job.eff_c.trans (job_c hP.C _)
  have p := List.perm_insertionSort (fun e e' : List Nat => G H 13 [e.getD 0 0] ≤ G H 13 [e'.getD 0 0])
    (O.ents H Q ++ (List.range (O.c - (O.ents H Q).length)).map fun i => (List.range 11).map (O.fill i))
  have el : (O.ents H Q).length ≤ O.ps.length := by
    rw [ents, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
    refine few_idx _ _ ord_nd _ O.ins.length _ fun x _ h => ?_
    split at h; swap; cases h
    have := (List.getElem?_eq_some_iff.1 (Option.isSome_iff_exists.1 (Option.isSome_of_isSome_bind h)).choose_spec).1
    omega
  have bl : (O.body H Q).length = O.c := p.length_eq.trans (by have : _ ≤ O.c := el.trans (le_max_left ..); simp; omega)
  obtain ⟨b1, b2⟩ := chunks11 [] (O.body H Q) fun e m => by
    rcases List.mem_append.1 (p.mem_iff.1 m) with m | m
    · obtain ⟨x, -, m⟩ := List.mem_filterMap.1 m
      simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at m
      obtain ⟨-, _, -, _, -, rfl⟩ := m; rfl
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp
  rw [List.append_nil] at b2
  have ml : ((O.job T H Q).plan T H).run.eff.memo.length = 5 + 11 * O.c := by
    show (_ ++ _ : List Nat).length = _; rw [List.length_append, b1, bl]; rfl
  have en : entries ((O.job T H Q).plan T H).run.eff = O.body H Q := by
    rw [entries, ml, show (5 + 11 * O.c - 5) / 11 = (O.body H Q).length by omega]
    simp only [← List.drop_drop]; exact b2
  have rc : ∀ n w, ((O.job T H Q).plan T H).run.eff.memo.getD (n + 1) 0 = w ^^^ pad H 4 n [O.par, (O.a H).xk H O.par,
      ((O.job0 H []).eff T H).a (O.c - 1)] → record H (O.a H) ((O.job T H Q).plan T H).run.eff n = w := fun n w e => by
    rw [record, e, c]; exact (Nat.xor_assoc ..).trans ((congrArg (w ^^^ ·) (Nat.xor_self _)).trans (Nat.xor_zero _))
  refine ⟨k.strs.1, by rw [ml, c], ⟨_, (plan_device hP k.req).2.1, (rc 0 _ rfl).symm, (rc 1 _ rfl).symm,
    by rw [rc 2 _ rfl]; rfl⟩, fun o m => ?_, f⟩
  rw [en, rest, rc 2 _ rfl, rc 3 _ rfl]
  rw [Order.job, outs_eq hP] at m
  obtain ⟨⟨⟨y | y, n⟩, pl⟩, m1, rfl⟩ := List.mem_map.1 m
  · cases (List.mem_filter.1 m1).2
  have m1 := (List.mem_filter.1 m1).1
  obtain ⟨a, ⟨u, b, rfl⟩ | ⟨b, rfl⟩ | rfl⟩ := out_cases m1
  · have e : O.coins H 3 n = (u.note H O.par (O.ψ H n)).rcm := by simp only [coins, b]; rfl
    rw [e]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Pay =>
      y.note H O.par (O.ψ H n) = u.note H O.par (O.ψ H n))).2 ⟨u, List.mem_of_getElem? b, decide_eq_true rfl⟩)
    exact .inr (.inr ⟨y, hy, p.mem_iff.2 (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, m1, by
      rw [if_pos a, b]; exact congrArg (Option.map _) hy⟩)), k.strs.2 y (List.mem_of_find?_eq_some hy)⟩)
  · left
    simp only [coins, List.getElem?_eq_none (show O.ps.length ≤ n - O.ins.length by unfold used at b; omega), if_pos b]
    rfl
  · exact .inr (.inl ⟨rfl, rfl⟩)
end Order
end PrunedLedger.M
