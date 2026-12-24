import LinkProofs.WideCircuits
import LinkProofs.Graft
import LinkProofs.TicksClimbs
/-! Soundness of the check for the circuit wk, which walks long lists of approved words. -/
namespace PrimeDesign.CircuitLink.FundsRows
open FileCalls
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem leaves : ∀ x : List Dv, All2 (fun (a : Dv) => Tw E C 0 (a.w y)) x (x.map fun a => [a.w y])
  | [] => .nil
  | _ :: x => .cons (.leaf _) (leaves x)
theorem raise_bot {x d b s} (h1 : Ok E C (void cf d) b) (h2 : Hs E C .nd [x, b] s) : ∀ {n r}, Ok E C (raise cf s (d + 1) n) r → Ok E C (raise cf x d (n + 1)) r
  | 0, _, h => by cases ok_pure.mp h; exact raise_up (ok_pure.mpr rfl) h1 h2
  | n + 1, _, h => let ⟨_, _, a, b, c⟩ := raise_cut h; raise_up (raise_bot h1 h2 a) ((by omega : d + 1 + n = d + (n + 1)) ▸ b) c
theorem ch_raise {top : Dv} : ∀ {l : List (Dv × Dv)} {s h j}, Ch y E C s l (top.w y) → j ≤ l.length → (∀ i p, l[i]? = some p → j ≤ i → Ok E C (void cf (h + i)) (p.2.w y)) →
    Ok E C (raise cf ((l.map (·.1) ++ [top])[j]!.w y) (h + j) (l.length - j)) (top.w y) ∧ (j = 0 → Ok E C (raise cf s h l.length) (top.w y))
  | [], _, _, 0, h1, _, _ => ⟨ok_pure.mpr rfl, fun _ => ok_pure.mpr h1⟩
  | p :: l, _, h, 0, ⟨e0, s', h0, h1⟩, _, h4 => by
    have := raise_bot (h4 0 p rfl (Nat.le_refl _)) h0 ((ch_raise (h := h + 1) (j := 0) h1 (Nat.zero_le _)
      fun i q e _ => (by omega : h + (i + 1) = h + 1 + i) ▸ h4 (i + 1) q e (Nat.zero_le _)).2 rfl)
    exact ⟨this, fun _ => e0 ▸ this⟩
  | p :: l, _, h, j + 1, ⟨_, s', _, h1⟩, h3, h4 => ⟨by
    rw [List.map_cons, List.cons_append, List.getElem!_cons_succ, List.length_cons, Nat.add_sub_add_right, show h + (j + 1) = h + 1 + j by omega]
    exact (ch_raise (h := h + 1) (j := j) h1 (Nat.le_of_succ_le_succ h3) fun i q e m => (by omega : h + (i + 1) = h + 1 + i) ▸ h4 (i + 1) q e (Nat.succ_le_succ m)).1, nofun⟩
theorem em_w (w : Wd X y E C) {h} (hh : h ≤ 12) : Ok E C (void cf h) ((X.cw (em X.z h)).w y) := by rw [Dv.w, val_cw w.toOk]; exact em_void w hh
def Ov (E : Env) (C : Ev → Prop) (l : List W) (N : W) : Prop := ∃ r d x, d ≤ 3 ∧ Tw E C 3 r l ∧ Ok E C (raise cf x (5 + d) (3 - d)) r ∧ Ok E C (top cf .act (5 + d) x) N
theorem overG_ok (w : Wd X y E C) : Sp (overG X) fun a => Ov E C (a.1.map (·.w y)) (a.2.w y) := by
  have o := w.toOk
  refine Sp.here.bind fun _ _ => (Sp.mapM fun _ _ => hh_ok o).bind fun q _ => ?_
  generalize List.flatMap _ q = x
  refine Sp.chk.bind fun _ hx => Sp.seek.bind fun _ _ => (upG_ok Tw.node w (leaves x) (of_decide_eq_true hx)).bind fun t ⟨t1, t2, t3⟩ => (unary_ok o).bind fun u ⟨j, hu⟩ =>
    (pick_ok o hu (by simp [t1])).bind fun r hr => (Sp.mapM fun _ _ => tieb o).bind fun _ hz => (h1_cl o).bind fun N cl => Sp.pure ?_
  have hj := hu.1
  have a := (ch_raise (h := 5) t2 (t1 ▸ hj) fun i p e m => by
    have hi := (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨b, b1, b2⟩ := hu.on m (by omega)
    obtain ⟨_, _, z, _⟩ := hz.left ((b, p), 5 + i) (List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.le_add_right .., by
      rw [Nat.add_sub_cancel_left]; exact List.getElem?_zip_eq_some.mpr ⟨b1, e⟩⟩)
    rw [weq (z b2)]; exact em_w w (by omega)).1
  rw [← weq hr, t1] at a
  have u5 : Un y (.replicate 5 [] ++ u) 8 (5 + j) := ⟨by omega, by
    rw [List.map_append, hu.2, List.map_replicate, ev_nil, ← List.append_assoc, List.replicate_append_replicate, show 8 + 1 - (5 + j) = 3 + 1 - j by omega]⟩
  refine ⟨_, j, _, hj, by rw [List.map_eq_flatMap]; exact t3, a, ok_bind.mpr ⟨(), ok_need.mpr (show _ ≤ 9 by omega), ok_h.mpr (cl.hs w ?_)⟩⟩
  rw [Dv.w, list_frame .act (by omega)]; simp only [List.map_cons, List.map_nil, Dv.val, ev_k o, numF_ok o u5, ev_nil]; rfl
theorem put_zero (o : X.Ok y) {e z} : ∀ {h a b}, (∀ x ∈ h, ev y x = 0) → Sp (putG X e z h a b) fun _ => b.map (·.w y) = a.map (·.w y) := fun {h a b} hz => by
  fun_induction putG X e z h a b with
  | case1 h u a l b m ih =>
    have k := hz h List.mem_cons_self
    exact (tieb o).bind fun _ _ => (by1_ok o (.inl k)).bind fun g hg => (eqd_ok o).bind fun _ q => (ih fun x m => hz x (List.mem_cons_of_mem _ m)).mono fun _ t => by
      rw [val_add, hg, k, if_neg k01, xz] at q; rw [List.map_cons, List.map_cons, t, weq q]
  | case2 => exact Sp.pure rfl
  | case3 => exact Sp.chk.mono fun _ h => by cases h
theorem putG_ok (o : X.Ok y) {e z k} : ∀ {h a b j}, h.map (ev y) = .replicate j 0 ++ 1 :: .replicate k 0 → Sp (putG X e z h a b) fun _ =>
    (a.map (·.w y))[j]? = some (e.w y) ∧ b.map (·.w y) = (a.map (·.w y)).set j (z.w y) := fun {h a b j} hz => by
  fun_induction putG X e z h a b generalizing j with
  | case1 h u a l b m ih =>
    cases j with
    | zero =>
      obtain ⟨k1, k2⟩ := List.cons.inj hz
      exact (tieb o).bind fun _ p => (by1_ok o (.inr k1)).bind fun g hg => (eqd_ok o).bind fun _ q =>
        (put_zero o fun x m => List.eq_of_mem_replicate (k2 ▸ List.mem_map_of_mem m)).mono fun _ t => by
        rw [val_add, hg, if_pos k1, p k1, val_add, ← BitVec.xor_assoc, xs, zx] at q
        rw [List.map_cons, List.map_cons, t, weq q, weq (p k1)]; exact ⟨rfl, rfl⟩
    | succ j =>
      obtain ⟨k1, k2⟩ := List.cons.inj hz
      exact (tieb o).bind fun _ _ => (by1_ok o (.inl k1)).bind fun g hg => (eqd_ok o).bind fun _ q => (ih k2).mono fun _ t => by
        rw [val_add, hg, k1, if_neg k01, xz] at q; rw [List.map_cons, List.map_cons, t.2, weq q]; exact ⟨t.1, rfl⟩
  | case2 => cases j <;> cases hz
  | case3 => exact Sp.chk.mono fun _ h => by cases h
theorem der_graft {s o A0 A op ws D e b u q v z x i t N} (d : Der E C base (.loose (.auths s o A0) (.set A op :: List.map .word ws))) (he : e = 5 + List.length t)
    (h1 : Ok E C (Sub.root cf ⟨D, e, b, []⟩ .act [.set A op]) q) (hv : Ok E C (void cf 5) v) (h2 : Ok E C (path .nd v i t) q) (h3 : (nz u).Perm ws) (h4 : Ok E C (chunks cf 5 u) z)
    (h5 : Ok E C (path .nd z i t) x) (h6 : Ok E C (top cf .act e x) N) : Der E C base (.auths s o N) :=
  d.one (wt := .graft ⟨D, e, b, []⟩ ⟨0, 5, 0, u⟩ i t) (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨q, h1, ok_bind.mpr ⟨v, hv, ok_bind.mpr ⟨q, h2, ok_bind.mpr ⟨(),
    ok_need.mpr ⟨he, rfl⟩, ok_bind.mpr ⟨z, root_words h3 h4, ok_bind.mpr ⟨x, h5, ok_bind.mpr ⟨N, h6, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩⟩⟩)
theorem eps_top (w : Wd X y E C) : ∃ v, Ok E C (void cf 0) v ∧ Ok E C (top cf .act 0 v) (swap (eps X.z .act)) := by
  obtain ⟨d, r, h1, h2, h3⟩ := list_open (name_op (eps_name w .act)).1
  have e : 16 = 16 * 2 ^ d := chunks_len h2
  obtain rfl : d = 0 := by cases d with | zero => rfl | succ d => have := Nat.two_pow_pos d; rw [Nat.pow_succ] at e; omega
  obtain ⟨_, _, h2⟩ := ok_bind.mp h2
  exact ⟨r, h2, ok_bind.mpr ⟨(), ok_need.mpr (Nat.zero_le _), ok_h.mpr h3⟩⟩
theorem graftG_ok (w : Wd X y E C) {A z ws} (hz : Tre cf E C 5 (z.w y) ws) (ne : ws ≠ []) : Sp (graftG X A z) fun n => ∀ s o A0 op,
    Der E C base (.loose (.auths s o A0) (.set (A.w y) op :: ws.map .word)) → Der E C base (.auths s o (n.w y)) := by
  have k := w.toOk
  refine (overG_ok w).bind fun a ⟨r, d0, x0, l0, a1, a2, a3⟩ => (overG_ok w).bind fun b ⟨r', d1, x1', l1, b1, b2, b3⟩ => (bitOn_ok k).bind fun st hs => (tieb k).bind fun _ e1 =>
    (tie1 k).bind fun _ e2 => (Sp.mapM fun _ _ => tieb k).bind fun _ e3 => (unary_ok k).bind fun u ⟨j, hu⟩ => (putG_ok k (hot_ok hu)).bind fun _ ⟨p1, p2⟩ =>
    Sp.pure fun s o A0 op d => ?_
  have hv := em_w w (h := 5) (by decide)
  obtain ⟨u, c1, c2⟩ := hz
  have zn : z.w y ≠ (X.cw (em X.z 5)).w y := fun e => by
    obtain ⟨u', c3, c4⟩ := void_tre hv
    cases chunks_inj w.G (e ▸ c1) c3
    exact ne (c2.symm.trans c4).eq_nil
  obtain ⟨D, x, hD, t1, t2⟩ : ∃ D x, D ≤ 8 ∧ Ok E C (top cf .act D x) (A.w y) ∧ Ok E C (raise cf x D (8 - D)) r := by
    rcases hs with h | h
    · exact ⟨5 + d0, x0, by omega, weq (e2 h) ▸ a3, (by omega : 3 - d0 = 8 - (5 + d0)) ▸ a2⟩
    · obtain ⟨v, v1, v2⟩ := eps_top w
      refine ⟨0, v, by omega, by rw [Dv.w, e1 h, val_cw k]; exact v2, raise_void v1 (a1.all hv fun x m => ?_)⟩
      obtain ⟨x', m', rfl⟩ := List.mem_map.mp m
      obtain ⟨_, _, e, _⟩ := e3.left x' m'
      exact weq (e h)
  rw [p2] at b1
  rw [show 3 = d1 + (3 - d1) by omega] at a1 b1
  obtain ⟨q, i, t, rfl, q1, q2, q3⟩ := a1.low w.G hv zn b1 p1 b2
  obtain ⟨_, rt⟩ := root_set (o := op) w.G hD (show 5 + t.length ≤ 8 by omega) t1 t2 ((by omega : 3 - t.length = 8 - (5 + t.length)) ▸ q3)
  exact der_graft d rfl rt hv q1 c2 c1 q2 b3
theorem live_n (o : X.Ok y) {u n j} (h : Un y u n j) : (X.k 1 :: (u.take n).map (add · (X.k 1))).map (ev y) = .replicate (j + 1) 1 ++ .replicate (n - j) 0 := by
  have : ((u.take n).map (add · (X.k 1))).map (ev y) = ((u.map (ev y)).take n).map (· ^^^ 1) := by
    rw [← List.map_take, List.map_map, List.map_map]; exact List.map_congr_left fun a _ => by simp only [Function.comp, ev_add, ev_k o]
  have l := h.1
  rw [List.map_cons, ev_k o, this, h.2, List.take_append, List.take_replicate, List.take_replicate, List.length_replicate, Nat.min_eq_right l, Nat.min_eq_left (by omega),
    List.map_append, List.map_replicate, List.map_replicate]
  rfl
theorem nf_eq (o : X.Ok y) : ∀ {a b : List Dv}, a.map (·.l.map (N X.m)) = b.map (·.l.map (N X.m)) → a.map (·.w y) = b.map (·.w y)
  | [], [], _ => rfl
  | p :: a, q :: b, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h1 := congrArg (List.map (ev y)) h1
    simp only [Dv.l, List.map_cons, o.m, List.cons.injEq] at h1
    rw [List.map_cons, List.map_cons, nf_eq o h2, weq (a := p) (b := q) (by rw [Dv.val, Dv.val, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1])]
theorem der_walk {avk m f rest l s o A p rs s'} (h : Der E C base (.loose (.auths s o A) [p])) (c : Ok E C (walk avk m f rest l s) (rs, s')) (n : rs.length ≤ 512) :
    Der E C base (.loose (.auths s' o 0) (p :: rs.map .word)) := h.one (wt := .authWalk avk m f rest l ⟨0, [], [], [], 0⟩)
  (ok_bind.mpr ⟨_, c, ok_bind.mpr ⟨_, ok_bind.mpr ⟨(), ok_need.mpr (by simp; omega), ok_pure.mpr rfl⟩, ok_pure.mpr rfl⟩⟩)
theorem longWalk_ok : (r1 16 longWalk).Sound := fun X y E C base l _ h w _ hl _ => by
  have o := w.toOk
  refine (hh_ok o).bind ?_
  rintro ⟨q, s0⟩ ⟨⟨avk, _, (rfl : q = _), m, _, rfl, cur, _, rfl, pn, _, rfl, rfl⟩, cl⟩
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine (isInt_ok o).bind fun _ pi => (h1_ok w).bind fun s1 c1 => (gate_ok o).bind fun g hg => (eqd_ok o).bind fun _ es => (unary_ok o).bind fun u ⟨j, hu⟩ =>
    (linksG_ok w (live_n o hu)).bind fun p ⟨p1, zs, z1, z2, z3, z4⟩ => (chunksG_ok w).bind fun c ⟨_, _, tr⟩ => Sp.chk.bind fun _ ec => ?_
  have hj := hu.1
  have p5 : p.length = 512 := by rw [p1, List.length_cons, List.length_map, List.length_take, hu.len]; rfl
  have zr : zs.reverse ≠ [] := fun e => by rw [List.reverse_eq_nil_iff] at e; rw [e] at z1; cases z1
  rw [nf_eq o (of_decide_eq_true ec), z3, nz_append, nz_zero, List.append_nil, nz_self fun m => by
    obtain ⟨x, m, e⟩ := List.mem_map.mp m; obtain ⟨_, _, _, k⟩ := z2 x m; exact w.G.ne0 k e] at tr
  refine (graftG_ok (base := base) w (tr.perm ((List.reverse_perm zs).map _).symm) (by simpa using zr)).bind fun n fin => (pick_ok o hu (by rw [List.length_map, p5])).bind fun t ht =>
    (h1_ok w).bind fun v c2 => (gate_ok o).bind fun g' hg' => (eqd_ok o).bind fun _ e0 => (nzIf_ok o).bind fun _ nz => ?_
  have nb : ev y (add g'.1 (X.k 1)) = ev y g'.1 ^^^ 1 := by rw [ev_add, ev_k o]
  refine (by1_ok o (by rw [nb]; rcases hg' with e | e <;> rw [e.1]; exact .inr rfl; exact .inl rfl)).bind fun s' hs' => out_has o (ev_k o 16) ?_
  rw [hf16 (ev_k o 16)]; dsimp only
  simp only [List.map_cons, List.map_nil] at cl c1 c2 hg es
  rw [List.getElem!_cons_succ, ← w_eq ht] at z4
  rw [val_add, val_cw o] at hg' nz
  rw [val_add] at es hg
  obtain ⟨f, hf⟩ : ∃ f : Option W, (∃ p, f = some p ∧ p >>> 64 = 0 ∧ Hs E C .sg [avk.w y, m.w y, cur.w y, p, 0] (l.d.w y)) ∨ f = none ∧ Hs E C .wk [avk.w y, m.w y, cur.w y] (l.d.w y) := by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at es
    · rw [xz] at es
      exact ⟨_, .inl ⟨_, rfl, small_int (ev y pn.a), w_eq es ▸ cl.hs w ((fr_sg _ _ _ _ 0).trans (by rw [sw, sw, sw, pi, w4_one]))⟩⟩
    · rw [← BitVec.xor_assoc, xs, zx] at es
      exact ⟨_, .inr ⟨rfl, w_eq es ▸ c1⟩⟩
  have wk := walk_ok (s' := s'.w y) (zs := zs.reverse) (fun e => by rw [List.reverse_eq_nil_iff] at e; rw [e] at z1; cases z1) (fun u m => z2 u (List.mem_reverse.mp m)) z4 hf (c0_hs w) (by
    rw [nb] at hs' nz
    rcases hg' with ⟨b, _⟩ | ⟨b, e⟩ <;> rw [b] at hs' nz
    · exact .inr ⟨fun e => absurd (nz (by rw [swap_inj e, xs])) (by decide), w_eq (hs'.trans (ite_eq_left rfl)) ▸ c2⟩
    · exact .inl ⟨congrArg swap (xeq (e.symm.trans (e0.trans val_d0))), by rw [Dv.w, hs', ite_eq_right (by decide), swap_zero]⟩)
  exact fin _ _ _ _ (der_walk ((kid16 hl).loose []) wk (by rw [List.length_map, List.length_reverse, z1]; omega))
theorem planWk_ok : Plan.Sound planWk := fun _ a ha => by cases List.mem_singleton.mp ha; exact go1_ok longWalk_ok
end PrimeDesign.CircuitLink.FundsRows
#print axioms PrimeDesign.CircuitLink.FundsRows.planWk_ok
