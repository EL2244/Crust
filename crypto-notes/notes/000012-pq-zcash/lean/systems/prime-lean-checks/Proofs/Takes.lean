import Proofs.TakesCosts
/-! Takes. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenTakes
open PlanSweep
variable {E : Env} {Q : Kem} {G : Group}
def gI (i : Item) := (i.o.v, i.o.psi, i.o.rcm, i.own, i.em, i.fm)
theorem sum0 : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl | a :: _, h => by rw [List.sum_cons, h a List.mem_cons_self, sum0 fun n m => h n (List.mem_cons_of_mem _ m)]
structure Pl (E : Env) (Q : Kem) (G : Group) (l : List Payee) (v f e : Nat) (y : List Item × List W × W × Str) : Prop where
  run : Ok E A (planS 4 Q G l v f e) y
  lk : Ok E A (y.1.mapM G.link) (y.2.1.map (false, ·) ++ [(true, y.2.2.1)])
  len : y.1.length = G.items.length + l.length + 6 ∧ y.2.1 ≠ []
  lt : ∀ X, (planS 4 Q G l v f e).log E ⊆ X → ¬ Pair E X → y.2.1.Pairwise (· < ·)
  fee : ∃ i, y.1.filter (·.role = .fee) = [i] ∧ i.em = e ∧ i.fm = f
  sp : ((y.1.filter (·.role = .spend)).map gI).Perm ((G.items.filter (·.role = .spend)).map gI)
  kept : (y.1.map (·.kept)).sum = v
  own : ∀ i ∈ y.1, (i.role = .fee → i.own ≠ none) ∧ (i.role = .spend ∨ i.own.all (2 ^ 128 ≤ ·.toNat))
  es : ∃ es, Ok E A (l.mapM (·.entry Q ((pack y.2.2.2).getD 1 0))) es ∧
    ((y.1.filter fun y => y.role = .out ∧ y.own = none).map (·.o.at 0)).Perm ((l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩)
  built : ∀ x : Eff, x.memo = y.2.2.2 → x.rks = y.2.1 → G.ins = x.ins.map (·.id) → Ok E A (built Q { G with items := y.1 } x l) ()
theorem plan_ok {avk v f e} {l : List Payee} (h1 : Ok E A G.acct.avk avk) (h2 : ∀ y ∈ G.items, y.role = .spend ∧ y.o.v ≤ MAX ∧ y.own ≠ none) (h3 : ∀ u ∈ l, u.v ≤ MAX ∧ u.j.toNat < 2 ^ 128)
    (hv : v ≤ MAX) (hf : f ≤ MAX) (he : e < 2 ^ 64) (hl : G.items.length + l.length ≤ 8192) : ∃ y, Pl E Q G l v f e y := by
  obtain ⟨es, e1⟩ := All2.of_forall (l := l) (R := fun u e => Ok E A (u.entry Q 0) e ∧ e.1.length = 7) fun u _ => by
    simp only [Payee.entry, F, ok_bind, ok_pure, ok_h, hs_all]; exact ⟨_, ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, rfl⟩
  have e2 := ok_mapM.mpr (e1.imp fun _ _ h => h.1)
  have e3 := e1.len
  obtain ⟨n, hn⟩ : ∃ n, n = max 1 (G.items.length + (l.length + 4 + 1) - if G.ins = [] then 5 else 4) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : List (List W), L = es.map Prod.fst ++ List.replicate (n - l.length) (List.replicate 7 0) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Nat → List W → W, k = fun i t => E.H (.wf, E.H (.wf, [G.acct.vr, num 8]) :: num i :: t) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = spell (0 :: (num v ^^^ k 10 [0, num 0]) :: (num f ^^^ k 10 [0, num 1]) :: 1 :: k 14 [0] :: L.flatten) := ⟨_, rfl⟩
  have p : pack m = num m.length :: 0 :: (num v ^^^ k 10 [0, num 0]) :: (num f ^^^ k 10 [0, num 1]) :: 1 :: k 14 [0] :: L.flatten := hm ▸ pack_spell _
  have z : (pack m).getD 1 0 = 0 := by rw [p]; rfl
  obtain ⟨q0, r0, a0, b0⟩ := rec_run (x := bare m) (t := 0) h1 hv z (by show (pack m).getD _ _ = _; rw [p, hk]; rfl)
  obtain ⟨q1, r1, a1, b1⟩ := rec_run (x := bare m) (t := 1) h1 hf z (by show (pack m).getD _ _ = _; rw [p, hk]; rfl)
  obtain ⟨j, hj⟩ : ∃ j, j = E.H (.wf, [E.H (.wf, [G.acct.vr, num 8]), num 9, 0]) ||| 2 ^ 255 := ⟨_, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j, j = E.H (.wf, [E.H (.wf, [G.acct.vr, num 8]), num 9, 0]) ||| 2 ^ 255 := ⟨_, rfl⟩
  rw [← hj] at a0; rw [← hj'] at a1
  obtain ⟨sp, s1⟩ := All2.of_forall (l := G.items) (R := fun y y' => Ok E A (G.fix y) y' ∧ Fit E G.acct y' ∧ y'.role = .spend ∧ gI y' = gI y) fun y hy => by
    obtain ⟨r, o, _ | i, _⟩ := y
    · exact absurd rfl (h2 _ hy).2.2
    obtain ⟨u, hu⟩ := addr_run h1 i
    obtain rfl : r = .spend := (h2 _ hy).1
    exact ⟨_, ok_bind.mpr ⟨[u], ok_mapM.mpr (.cons hu .nil), ok_pure.mpr rfl⟩, ⟨(h2 _ hy).2.1, fun _ => nofun, nofun, fun _ e => by cases e; exact ⟨u, hu, rfl⟩⟩, rfl, rfl⟩
  have s2 := ok_mapM.mpr (s1.imp fun _ _ h => h.1)
  have s3 : ∀ y ∈ sp, Fit E G.acct y ∧ y.role = .spend := fun y hy => let ⟨_, _, h, _⟩ := s1.right y hy; ⟨h.2.1, h.2.2.1⟩
  have s4 := s1.len
  obtain ⟨bs, hb⟩ : ∃ bs, bs = sp ++ outI ⟨q0.2.2, v, 0, r0⟩ j :: ((l.zip es).map (fun u => outI ⟨u.1.pk, u.1.v, 0, u.2.2⟩ none) ++
    (List.range 4).map fun i => outI ⟨q0.2.2, 0, 0, num i⟩ j) := ⟨_, rfl⟩
  have bl : bs.length = G.items.length + (l.length + 4 + 1) := by simp only [hb, List.length_append, List.length_cons, List.length_map, List.length_zip, List.length_range]; omega
  have hi : (some j).all (2 ^ 128 ≤ ·.toNat) := decide_eq_true (hj ▸ high _)
  have cs : ∀ y ∈ thetas bs, Fit E G.acct y ∧ y.role ≠ .fee ∧ (y.role = .spend ∨ y.own.all (2 ^ 128 ≤ ·.toNat) ∧ ((y.o.at 0).v = 0 ∨ y.o.at 0 = ⟨q0.2.2, v, 0, r0⟩ ∨
      y.own = none ∧ y.o.at 0 ∈ (l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩)) := fun y hy => by
    obtain ⟨b, h, t, rfl⟩ := th_mem hy
    simp only [hb, List.mem_append, List.mem_cons, List.mem_map] at h
    rcases h with h | rfl | ⟨u, h, rfl⟩ | ⟨i, _, rfl⟩
    · exact ⟨(s3 b h).1, fun r => (nomatch (s3 b h).2.symm.trans r), .inl (s3 b h).2⟩
    · exact ⟨⟨hv, fun _ => nofun, nofun, fun _ e => by cases e; exact ⟨q0, a0, rfl⟩⟩, nofun, .inr ⟨hi, .inr (.inl rfl)⟩⟩
    · exact ⟨⟨(h3 _ (List.of_mem_zip h).1).1, fun r => absurd rfl r, nofun, nofun⟩, nofun, .inr ⟨rfl, .inr (.inr ⟨rfl, List.mem_map.mpr ⟨u, h, rfl⟩⟩)⟩⟩
    · exact ⟨⟨Nat.zero_le _, fun _ => nofun, nofun, fun _ e => by cases e; exact ⟨q0, a0, rfl⟩⟩, nofun, .inr ⟨hi, .inl rfl⟩⟩
  obtain ⟨ws, w1⟩ := All2.of_forall fun y hy => link_run h1 (cs y hy).1
  obtain ⟨fe, hfe⟩ : ∃ fe : Item, fe = ⟨.fee, ⟨q1.2.2, f, 0, r1⟩, some j', 0, 0, e, f⟩ := ⟨_, rfl⟩
  obtain ⟨⟨b, fw⟩, w2⟩ := link_run (y := fe) h1 (hfe ▸ ⟨hf, fun _ => nofun, fun _ => ⟨he, Nat.le_refl _⟩, fun _ e => by cases e; exact ⟨q1, a1, rfl⟩⟩)
  obtain rfl : b = true := (link_kind w2).1.trans (hfe ▸ rfl)
  obtain ⟨s, hs⟩ : ∃ s, s = ((thetas bs).zip ws).mergeSort (·.2.2 ≤ ·.2.2) := ⟨_, rfl⟩
  have t0 : s.Perm ((thetas bs).zip ws) := hs ▸ List.mergeSort_perm _ _
  have t1 : (s.map (·.1)).Perm (thetas bs) := (t0.map _).trans (.of_eq (List.map_fst_zip (Nat.le_of_eq w1.len)))
  have t2 : (s.map (·.2)).Perm ws := (t0.map _).trans (.of_eq (List.map_snd_zip (Nat.le_of_eq w1.len.symm)))
  have w3 : ∀ w ∈ ws, w.1 = false := fun w hw => let ⟨y, a, b, _⟩ := w1.right w hw; (link_kind b).1.trans (decide_eq_false (cs y a).2.1)
  have t3 : s.map (·.2) = (s.map (·.2.2)).map (false, ·) := by
    rw [List.map_map]; exact List.map_congr_left fun u hu => Prod.ext (w3 _ (t2.subset (List.mem_map_of_mem hu))) rfl
  have t4 : s.length = bs.length := by rw [← th_len, ← t1.length_eq, List.length_map]
  have key : ∀ {β : Type} (p : Item → Bool) (g : Item → β), (∀ y t, p { y with theta := t } = p y) → (∀ y t, g { y with theta := t } = g y) →
      (((s.map (·.1) ++ [fe]).filter p).map g).Perm (((bs ++ [fe]).filter p).map g) := fun p g a b => by
    rw [List.filter_append, List.map_append, List.filter_append, List.map_append, ← th_map bs p g a b]; exact ((t1.filter _).map _).append_right _
  have f1 : ∀ p : Item → Bool, (∀ y, y.role = .spend → ¬ p y) → sp.filter p = [] := fun p h => List.filter_eq_nil_iff.mpr fun y hy => h y (s3 y hy).2
  have run : Ok E A (planS 4 Q G l v f e) (s.map (·.1) ++ [fe], s.map (·.2.2), fw, m) := by
    simp only [planS, F, ok_bind, ok_pure, ok_h, hs_all]
    subst hs hfe hb hj hj' hm hk hL hn
    exact ⟨_, rfl, es, e2, _, rfl, _, rfl, _, rfl, _, b0, _, rfl, _, b1, _, rfl, sp, s2, ws, ok_mapM.mpr w1, _, w2, rfl⟩
  refine ⟨_, run, ok_mapM.mpr (t3 ▸ all2_app (R := fun y w => Ok E A (G.link y) w) (.cons w2 .nil) (pairs fun u hu => w1.zip u (t0.subset hu))),
    ⟨by simp only [List.length_append, List.length_map, List.length_singleton]; omega, List.ne_nil_of_length_pos (by rw [List.length_map]; omega)⟩, fun X hX np => ?_,
    ⟨fe, ?_, hfe ▸ rfl, hfe ▸ rfl⟩, (key _ _ (fun _ _ => rfl) fun _ _ => rfl).trans (.of_eq ?_), ?_, fun y hy => ?_,
    ⟨es, by dsimp only; rw [z]; exact e2, (key _ _ (fun _ _ => rfl) fun _ _ => rfl).trans (.of_eq ?_)⟩, fun x x1 x2 x3 => ?_⟩
  · have r := ok_of run.1 q_planS hX
    simp only [planS, F, ok_bind, ok_pure, ok_h] at r
    obtain ⟨_, ⟨_, rfl⟩, _, d1, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, d2, _, ⟨_, rfl⟩, _, _, _, _, _, d3, ws', d4, _⟩ := r
    cases d1.fn e2; cases d3.fn s2
    replace d4 : Ok E (CL X) ((thetas bs).mapM G.link) ws' := by subst hb hj hm hk hL hn; cases d2.fn b0; exact d4
    cases d4.fn (ok_mapM.mpr w1)
    have nd := t2.nodup_iff.mpr (th_nd (good_cl np) (all2_ml ((ok_mapM.mp d4).imp fun _ _ k f => let ⟨_, e, a⟩ := (link_kind k).2 f; e ▸ th_act a f))
      (th_nodup (by omega)) (by rw [List.filter_eq_nil_iff.mpr fun w hw => by simp [w3 w hw]]; exact Nat.zero_le _))
    rw [t3] at nd
    refine (List.Pairwise.and (R := (· ≤ ·)) (List.pairwise_map.mpr ?_) (List.pairwise_map.mp nd)).imp fun h => BitVec.lt_of_le_ne h.1 fun e => h.2 (by rw [e])
    exact hs ▸ (List.pairwise_mergeSort (le := fun a b : Item × Link => a.2.2 ≤ b.2.2) (fun a b c h g => decide_eq_true (BitVec.le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
      (fun a b => by simpa using BitVec.le_total a.2.2 b.2.2) _).imp of_decide_eq_true
  · dsimp only; rw [List.filter_append, List.filter_eq_nil_iff.mpr fun y hy => by simpa using (cs y (t1.subset hy)).2.1, hfe]; rfl
  · rw [List.filter_eq_self.mpr fun y hy => decide_eq_true (h2 y hy).1, ← All2.map_eq.mp (s1.flip.imp fun _ _ h => h.2.2.2), hb, hfe, List.append_assoc, List.filter_append,
      List.filter_eq_self.mpr fun y hy => decide_eq_true (s3 y hy).2]
    simp [outI, List.filter_map, Function.comp_def]
  · have := (key (fun _ => true) (·.kept) (fun _ _ => rfl) fun _ _ => rfl).sum_nat
    rw [List.filter_eq_self.mpr fun _ _ => rfl, List.filter_eq_self.mpr fun _ _ => rfl] at this
    rw [this, hb, hfe]
    simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons, List.map_map]
    rw [sum0 (l := sp.map _) fun _ h => by obtain ⟨y, a, rfl⟩ := List.mem_map.mp h; simp [Item.kept, (s3 y a).2],
      sum0 (l := (l.zip es).map _) fun _ h => by obtain ⟨y, a, rfl⟩ := List.mem_map.mp h; rfl, sum0 (l := (List.range 4).map _) fun _ h => by obtain ⟨y, a, rfl⟩ := List.mem_map.mp h; rfl]
    simp [Item.kept, outI]
  · rcases List.mem_append.mp hy with h | h
    · exact ⟨fun r => absurd r (cs y (t1.subset h)).2.1, (cs y (t1.subset h)).2.2.imp_right (·.1)⟩
    · cases List.mem_singleton.mp h; subst hfe; exact ⟨fun _ => nofun, .inr (decide_eq_true (hj' ▸ high _))⟩
  · rw [hb, hfe, List.append_assoc, List.filter_append, f1 _ fun y r => by simp [r]]
    simp [outI, List.filter_map, Function.comp_def, Note.at]
    rw [List.filter_eq_self.mpr fun _ _ => rfl]; exact List.append_nil _
  · obtain ⟨ins, outs, rest, exp, on, vb, rks, fcw, memo⟩ := x
    dsimp only at x1 x2 x3; subst x1 x2
    have L1 : L.length = n := by rw [hL, List.length_append, List.length_map, List.length_replicate]; split at hn <;> omega
    have en : entries ⟨ins, outs, rest, exp, on, vb, s.map (·.2.2), fcw, memo⟩ = L := ent_eq p (fun u h => by
      rcases List.mem_append.mp (hL ▸ h) with h | h
      · obtain ⟨u, a, rfl⟩ := List.mem_map.mp h; obtain ⟨_, _, b, _⟩ := e1.right u a; exact b.2
      · rw [(List.mem_replicate.mp h).2]; rfl) (by rw [L1, hn, List.length_map, t4, bl, x3]; simp only [List.map_eq_nil_iff])
    simp only [built, mark, F, ok_bind, ok_need, ok_pure, ok_h, hs_all, en, z]
    refine ⟨es, e2, _, b0, _, b1, _, ⟨_, rfl, _, rfl, rfl⟩, decide_eq_true ⟨List.ne_nil_of_length_pos (by omega), by rw [p, hk]; rfl⟩, hL ▸ List.subset_append_left _ _,
      fun u h => (h3 u h).2, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h | h
    · exact ⟨fun r => absurd r (cs y (t1.subset h)).2.1, fun r => ((cs y (t1.subset h)).2.2.resolve_left (by simp [r])).2⟩
    · cases List.mem_singleton.mp h; subst hfe; exact ⟨fun _ => rfl, nofun⟩
theorem takes : Takes := ⟨planS 4, fun Q c E a v f e he hp => by
  have h0 := ok_true.mpr hp
  simp only [wish, ok_bind, ok_need] at h0
  obtain ⟨y, a1, ks, a2, _, a3, id, a4, us, a5, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h0
  obtain ⟨⟨c1, c2, c3⟩, _, _, P0⟩ := planned a3
  obtain ⟨avk, a6⟩ := P0.avk
  have k16 := (AuthorityProofs.avk_open a6).2.2.1
  have wf := txid_wf a4
  simp only [plain, ok_bind, ok_need] at a3 c3
  obtain ⟨_, _, _, _, a3⟩ := a3
  have fs : a.items.filter (·.role = .spend) = a.items := List.filter_eq_self.mpr fun y hy => decide_eq_true (b1 y hy)
  rw [wish, log_ok a1.1, log_ok a2.1, List.length_append, List.length_append]
  by_cases on : a.x.on
  · obtain ⟨Y, P⟩ := plan_ok (G := ⟨y.2, a.items, a.ins⟩) (Q := Q) (e := e) a6 (fun i hi => ⟨b1 i hi, (a3 i hi).1, (a3 i hi).2.1 (b1 i hi)⟩) b8 b4 b5
      (by have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le 32 c.lgE); unfold Cfg.emax at he; omega) (by dsimp only; omega)
    have ln := P.len.1
    rw [if_neg (by simp [on])]
    constructor
    · refine Cost.le ((c_load a1 k16).bind (m := 2 ^ 21 + (((a.js.mapM (tkey a.d y.2)).log E).length + 2 ^ 21)) fun _ k => ?_)
      cases k.symm.trans a1.1
      refine Cost.bind (c_planS.le (by dsimp only; omega)) fun _ k => ?_
      cases k.symm.trans P.run.1
      refine Cost.le (Cost.bind (c_check (y := y) ?_ k16) fun _ _ => .need) ?_
      · exact a1
      · dsimp only at ln ⊢; omega
    refine Classical.or_iff_not_imp_right.mpr fun np => ok_true.mp ?_
    have lt := P.lt _ (fun u hu => List.mem_append_right _ (by rw [log_ok a1.1, log_ok P.run.1]; exact List.mem_append_right _ (List.mem_append_left _ hu))) np
    obtain ⟨m, hm⟩ := m_run (E := E) (x := { a.x with rks := Y.2.1, fcw := Y.2.2.1, memo := Y.2.2.2 })
      ⟨wf.1, fun k => absurd k P.len.2, wf.2.2.1, wf.2.2.2.1, fun k => absurd on (by simp [show a.x.on = false from k]), (txid_exp a4 :)⟩
    obtain ⟨i, f1, f2, f3⟩ := P.fee
    obtain ⟨es, e1, e2⟩ := P.es
    obtain ⟨z, hz⟩ := check_run (Q := Q) (c := c) (a := { a with items := Y.1, x := { a.x with rks := Y.2.1, fcw := Y.2.2.1, memo := Y.2.2.2 } }) (us := us) a1 a2 a6 hm
      (by simp only [Eff.links, on, ite_true]; exact P.lk) ⟨c1, c2⟩ b3 b6 lt (by rw [if_pos on]; exact ⟨e, he, by rw [f1, ← f2]; rfl⟩)
      (by have := P.sp.length_eq; simp only [List.length_map, fs] at this ⊢; omega) e1 (fun _ => P.built _ rfl rfl b3) (ok_mapM.mpr ((ok_mapM.mp a5).imp fun _ _ h => by
        simp only [ok_bind, ok_need] at h ⊢; obtain ⟨_, d1, _, d2, d3, d4⟩ := h
        obtain ⟨_, _, k⟩ := List.exists_cons_of_ne_nil d3
        exact ⟨_, d1, _, by unfold back at d2 ⊢; dsimp only; rw [k] at d2 ⊢; exact d2, d3, d4⟩)) P.own e2
    exact ok_bind.mpr ⟨y, a1, ok_bind.mpr ⟨Y, P.run, ok_bind.mpr ⟨z, hz, ok_need.mpr ⟨P.sp, P.kept, by dsimp only; rw [f1, ← f2, ← f3]; rfl, Nat.le_of_eq ln⟩⟩⟩⟩
  · have w := wf.2.2.2.2 (by simpa using on)
    replace b9 := b9.resolve_left on
    have i0 : a.items = [] := List.eq_nil_of_length_eq_zero (by omega)
    have l0 : a.l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [if_pos (by simp [on])]
    obtain ⟨m, hm⟩ := m_run (E := E) ⟨wf.1, wf.2.1, wf.2.2.1, wf.2.2.2.1, wf.2.2.2.2, txid_exp a4⟩
    obtain ⟨z, hz⟩ := check_run (Q := Q) (c := c) (es := []) a1 a2 a6 hm (by rw [Eff.links, if_neg on, i0]; exact ok_pure.mpr rfl) ⟨c1, c2⟩ b3 b6 (w.1 ▸ .nil)
      (by rw [if_neg on]; exact b9.1) (by rwa [fs]) (by rw [l0]; exact ok_pure.mpr rfl) (absurd · on) a5 (by rw [i0]; nofun) (by rw [i0, l0]; exact .nil)
    exact ⟨Cost.le ((c_check a1 k16).bind fun _ _ => .pure), .inl (run_ok hz.1)⟩⟩
end PrimeDesign.ScreenTakes
#print axioms PrimeDesign.ScreenTakes.takes
