import LinkProofs.FramesHeaders
import Proofs.TreeGrowth
/-! Lists. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
attribute [local irreducible] swap Dv.val ev md
theorem cf_ok : cf.Ok := by unfold Cfg.Ok; decide
theorem map_w (l : List Dv) : (l.map (·.w y)).map swap = l.map (·.val y) := by simp only [List.map_map, Function.comp_def, Dv.w, swap_swap]
theorem w_eq {a b : Dv} (h : a.val y = b.val y) : a.w y = b.w y := congrArg swap h
theorem void_down : ∀ {n d v}, Ok E C (void cf (d + n)) v → ∃ u, Ok E C (void cf d) u
  | 0, _, v, h => ⟨v, h⟩
  | _ + 1, _, _, h => let ⟨_, h1, _⟩ := ok_bind.mp h; void_down h1
theorem void_val (w : Wd X y E C) : ∀ {d v}, Ok E C (void cf d) v → v = swap (em X.z d)
  | 0, _, h => (ok_h.mp h).2.symm.trans (w.fr _ (.replicate 16 0) (by
      show some ((List.replicate 16 (0 : W)).map swap) = _; rw [List.map_replicate, swap_zero]))
  | d + 1, _, h => by
    obtain ⟨u, h1, h2⟩ := ok_bind.mp h
    obtain rfl := void_val w h1
    exact (ok_h.mp h2).2.symm.trans (w.fr _ [em X.z d, em X.z d] (by show some [swap (swap _), swap (swap _)] = _; rw [swap_swap]))
theorem em_void (w : Wd X y E C) {d} (hd : d ≤ 12) : Ok E C (void cf d) (swap (em X.z d)) := by
  obtain ⟨v, h, _⟩ := ok_bind.mp w.fix
  obtain ⟨u, hu⟩ := void_down (d := d) (n := 12 - d) (by rwa [Nat.add_sub_cancel' hd])
  exact void_val w hu ▸ hu
theorem list_frame (k : Kind) {j : Nat} (hj : j ≤ 9) (r : W) : frame (.list, [k.w, num j, swap r]) = some [w4 (lo k.w + 1) (.ofNat 64 j) 0 0, r] := by
  have := fr_list k (.ofNat 64 j) (swap r)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), swap_swap] at this
theorem eps_mem (w : Wd X y E C) {k l} (h : Ok E C ((Op.list k l).name cf) (swap (eps X.z k))) : nz l = [] := by
  have f := w.fix
  simp only [fixed, ok_bind, ok_mapM] at f
  obtain ⟨_, _, ns, f, _⟩ := f
  obtain ⟨n, _, hn, _⟩ := f.left k (by cases k <;> simp)
  obtain ⟨d, r, h1, h2, h3⟩ := list_open (name_op hn).1
  have e : 16 = 16 * 2 ^ d := chunks_len h2
  obtain rfl : d = 0 := by cases d with | zero => rfl | succ d => have := Nat.two_pow_pos d; rw [Nat.pow_succ] at e; omega
  obtain ⟨_, _, h2⟩ := ok_bind.mp h2
  obtain rfl := void_val w (d := 0) h2
  obtain rfl := h3.2.symm.trans (w.fr _ _ (list_frame k (Nat.zero_le 9) _))
  exact name_mem w.G cf_ok hn h
abbrev Nd (y : Tab) (E : Env) (C : Ev → Prop) (h : Nat) (x : Form × Dv) (m : List W) : Prop := Tre cf E C h (x.2.w y) m
def Rise (y : Tab) (l : List Form) : Prop := (∀ b ∈ l, Bit (ev y b)) ∧ l.Pairwise fun a b => ev y a = 1 → ev y b = 1
/-- What waits for the next node: nothing, or the node before; if its bit is on its words are pending, if off nothing is. -/
def Pend (y : Tab) (E : Env) (C : Ev → Prop) (h : Nat) (e : Dv) (pv : List (Form × Dv)) (mp : List W) : Prop := (pv = [] ∧ mp = []) ∨
  ∃ v : Form × Dv, pv = [(v.1, v.2.add e)] ∧ ((ev y v.1 = 0 ∧ mp = []) ∨ (ev y v.1 = 1 ∧ Nd y E C h v mp))
theorem x1 {r e : W} (h : r ^^^ e = 0) : r = e := BitVec.xor_eq_zero_iff.mp h
theorem x2 {v r e : W} (h : (v ^^^ e) ^^^ (r ^^^ e) = 0) : r = v := (BitVec.xor_left_inj e).mp (x1 h).symm
theorem k01 : ¬ (0 : K) = 1 := by decide
theorem Pend.last (w : Wd X y E C) {h e pv mp} {a : Dv} (he : Tre cf E C h (e.w y) []) (hp : Pend y E C h e pv mp)
    (h1 : (pv ++ [(X.k 1, a.add e)]).foldr (fun p s => (if ev y p.1 = 1 then p.2.val y else 0) ^^^ s) 0 = 0) : Tre cf E C h (a.w y) mp := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨v, rfl, ⟨b, rfl⟩ | ⟨b, t⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.foldr_cons, List.foldr_nil, ev_k w.toOk, ite_true, val_add, BitVec.ofNat_eq_ofNat, BitVec.xor_zero] at h1
  · rw [w_eq (x1 h1)]; exact he
  · rw [ite_eq_right (by rw [b]; exact k01), BitVec.zero_xor] at h1; rw [w_eq (x1 h1)]; exact he
  · rw [ite_eq_left (show ev y v.1 = 1#64 from b)] at h1; rw [w_eq (x2 h1)]; exact t
theorem level_ok (w : Wd X y E C) {h e} (he : Tre cf E C h (e.w y) []) : ∀ {l pv ms mp}, All2 (Nd y E C h) l ms → Rise y ((pv ++ l).map (·.1)) → l.length % 2 = 1 →
    Pend y E C h e pv mp → Sp (level X e pv l) fun r => (∃ ns, All2 (Nd y E C (h + 1)) r.1 ns ∧ ns.flatten.Perm (mp ++ ms.flatten)) ∧ (r.1.map (·.1)).Sublist (l.map (·.1)) ∧
      2 * r.1.length = l.length + 1 ∧ r.2.length = r.1.length ∧ Hs E C .nd [(l.headD default).2.w y, (r.2.headD d0).w y] ((r.1.headD default).2.w y) ∧
      Hs E C .nd [(l.getLastD default).2.w y, (r.2.getLastD d0).w y] ((r.1.getLastD default).2.w y)
  | [], _, _, _, _, _, hl, _ => by simp at hl
  | [_, _], _, _, _, _, _, hl, _ => by simp at hl
  | [x], pv, [m], mp, .cons h1 .nil, hr, _, hp => by
    refine (hh_ok w.toOk).bind ?_
    rintro ⟨q, o⟩ ⟨⟨_, (rfl : q = _), a, _, rfl, rfl⟩, cl⟩
    refine (dot0_ok w.toOk).bind fun _ hd => ?_
    have hs := cl.w w
    have := hp.last w he (a := a) (hd fun p m => (List.mem_append.mp m).elim (fun m => hr.1 _ (List.mem_map_of_mem (List.mem_append_left _ m)))
      fun m => List.mem_singleton.mp m ▸ .inr (ev_k w.toOk 1))
    exact Sp.pure ⟨⟨[_], .cons (h1.node this hs) .nil, by simpa using List.perm_append_comm⟩, .refl _, rfl, rfl, hs, hs⟩
  | x :: v :: u :: l, pv, m :: n :: ms, mp, .cons h1 (.cons h2 h3), hr, hl, hp => by
    refine (hh_ok w.toOk).bind ?_
    rintro ⟨q, o⟩ ⟨⟨_, (rfl : q = _), a, _, rfl, rfl⟩, cl⟩
    refine (dot0_ok w.toOk).bind fun _ hd => ?_
    have hs := cl.w w
    have bv : Bit (ev y v.1) := hr.1 _ (by simp)
    have nv : ev y (add v.1 (X.k 1)) = ev y v.1 ^^^ 1 := by rw [ev_add, ev_k w.toOk]
    replace hd := hd fun p m => (List.mem_cons.mp m).elim (fun e => by rw [e, nv]; rcases bv with b | b <;> rw [b]; exact .inr rfl; exact .inl rfl) fun m =>
      (List.mem_append.mp m).elim (fun m => hr.1 _ (List.mem_map_of_mem (List.mem_append_left _ m))) fun m => List.mem_singleton.mp m ▸ .inr (ev_k w.toOk 1)
    have sub : (([(v.1, v.2.add e)] ++ u :: l).map (·.1)).Sublist ((pv ++ x :: v :: u :: l).map (·.1)) := by
      rw [List.map_append (l₁ := pv)]; exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)
    obtain ⟨ma, mq, t1, t2, t3⟩ : ∃ ma mq, Tre cf E C h (a.w y) ma ∧ Pend y E C h e [(v.1, v.2.add e)] mq ∧ (ma ++ mq).Perm (mp ++ n) := by
      rw [List.cons_append, List.foldr_cons, nv] at hd
      rcases bv with b | b <;> rw [b] at hd
      · refine ⟨n, [], ?_, .inr ⟨v, rfl, .inl ⟨b, rfl⟩⟩, ?_⟩ <;> rcases hp with ⟨rfl, rfl⟩ | ⟨p, rfl, ⟨c, rfl⟩ | ⟨c, _⟩⟩
        · exact Pend.last w he (.inr ⟨(X.k 1, v.2), rfl, .inr ⟨ev_k w.toOk 1, h2⟩⟩) (by rw [List.cons_append, List.foldr_cons, ev_k w.toOk]; exact hd)
        · rw [List.cons_append, List.foldr_cons, ite_eq_right (show ¬ ev y (p.1, p.2.add e).1 = 1 from fun z => k01 (c.symm.trans z)), zx, zx] at hd
          exact Pend.last w he (.inr ⟨(X.k 1, v.2), rfl, .inr ⟨ev_k w.toOk 1, h2⟩⟩) (by rw [List.cons_append, List.foldr_cons, ev_k w.toOk]; exact hd)
        · exact absurd (b.symm.trans ((List.pairwise_cons.mp hr.2).1 v.1 (by simp) c)) k01
        · simp
        · simp
        · exact absurd (b.symm.trans ((List.pairwise_cons.mp hr.2).1 v.1 (by simp) c)) k01
      · rw [ite_eq_right (by decide), zx] at hd
        exact ⟨mp, n, hp.last w he hd, .inr ⟨v, rfl, .inr ⟨b, h2⟩⟩, .refl _⟩
    refine (level_ok w he h3 ⟨fun b m => hr.1 b (sub.subset m), hr.2.sublist sub⟩ (by simp only [List.length_cons] at hl ⊢; omega) t2).bind
      fun ⟨r1, r2⟩ ⟨⟨ns, k1, k2⟩, k3, k4, k5, _, k7⟩ => Sp.pure ⟨⟨_, .cons (h1.node t1 hs) k1, ?_⟩, .cons_cons _ (.cons _ k3), by simp only [List.length_cons] at k4 ⊢; omega,
        congrArg (· + 1) k5, hs, ?_⟩
    · simp only [List.flatten_cons, List.append_assoc]
      exact (((k2.append_left ma).trans (by simpa only [List.append_assoc] using t3.append_right ms.flatten)).append_left m).trans (List.perm_append_comm_assoc ..)
    · cases r1 with
      | nil => simp at k4
      | cons _ _ => cases r2 with
        | nil => cases k5
        | cons _ _ => exact k7
def Ch (y : Tab) (E : Env) (C : Ev → Prop) : W → List (Dv × Dv) → W → Prop
  | s, [], t => s = t
  | s, p :: l, t => p.1.w y = s ∧ ∃ s', Hs E C .nd [p.1.w y, p.2.w y] s' ∧ Ch y E C s' l t
theorem em_tre (w : Wd X y E C) {h} (hh : h ≤ 12) : Tre cf E C h ((X.cw (em X.z h)).w y) [] := by rw [Dv.w, val_cw w.toOk]; exact void_tre (em_void w hh)
theorem levels_ok (w : Wd X y E C) : ∀ {n h l ms}, h + n ≤ 12 → All2 (Nd y E C h) l ms → Rise y (l.map (·.1)) → l.length = 2 ^ n + 1 →
    Sp (levels X h l n) fun t => t.1.length = n ∧ Ch y E C ((l.headD default).2.w y) (t.1.map (·.1)) (t.2.1.w y) ∧ Ch y E C ((l.getLastD default).2.w y) (t.1.map (·.2)) (t.2.2.w y) ∧
      ∃ a b, Tre cf E C (h + n) (t.2.1.w y) a ∧ Tre cf E C (h + n) (t.2.2.w y) b ∧ (a ++ b).Perm ms.flatten
  | 0, _, [_, _], [a, b], _, .cons h1 (.cons h2 .nil), _, _ => Sp.chk.bind fun _ _ => Sp.pure ⟨rfl, rfl, rfl, a, b, h1, h2, by simp⟩
  | n + 1, h, l, ms, hn, h1, hr, hl => (level_ok (pv := []) w (em_tre w (by omega)) h1 hr (by rw [hl, Nat.pow_succ]; omega) (.inl ⟨rfl, rfl⟩)).bind
    fun r ⟨⟨ns, k1, k2⟩, k3, k4, _, k6, k7⟩ => (levels_ok w (n := n) (by omega) k1 ⟨fun b m => hr.1 b (k3.subset m), hr.2.sublist k3⟩ (by rw [hl, Nat.pow_succ] at k4; omega)).bind
      fun t ⟨j1, j2, j3, a, b, j4, j5, j6⟩ => Sp.pure ⟨congrArg (· + 1) j1, ⟨rfl, _, k6, j2⟩, ⟨rfl, _, k7, j3⟩, a, b,
        (by omega : h + 1 + n = h + (n + 1)) ▸ j4, (by omega : h + 1 + n = h + (n + 1)) ▸ j5, j6.trans k2⟩
theorem ch_down (G : Good E C) {top : Dv} {m} : ∀ {l : List (Dv × Dv)} {s h j}, Ch y E C s l (top.w y) → Tre cf E C (h + l.length) (top.w y) m → j ≤ l.length →
    (∀ i p, l[i]? = some p → j ≤ i → Tre cf E C (h + i) (p.2.w y) []) → Tre cf E C (h + j) ((l.map (·.1) ++ [top])[j]!.w y) m ∧ (j = 0 → Tre cf E C h s m)
  | [], _, _, 0, h1, h2, _, _ => ⟨h2, fun _ => h1 ▸ h2⟩
  | p :: l, _, h, 0, ⟨e0, s', h0, h1⟩, h2, _, h4 => by
    subst e0
    obtain ⟨u, a, b⟩ := (ch_down G (h := h + 1) (j := 0) h1 ((by simp only [List.length_cons]; omega : h + (p :: l).length = h + 1 + l.length) ▸ h2) (Nat.zero_le _)
      fun i q e _ => (by omega : h + (i + 1) = h + 1 + i) ▸ h4 (i + 1) q e (Nat.zero_le _)).2 rfl
    obtain ⟨f, g, _, _, rfl, c1, c2, c3⟩ := chunks_cut a
    have e := (G.hs h0 c3).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨u', a', b'⟩ := h4 0 p rfl (Nat.le_refl _)
    cases chunks_inj G c2 a'
    rw [nz_append, b'.eq_nil, List.append_nil] at b
    exact ⟨⟨f, c1, b⟩, fun _ => ⟨f, c1, b⟩⟩
  | p :: l, _, h, j + 1, ⟨_, s', _, h1⟩, h2, h3, h4 => ⟨(by omega : h + 1 + j = h + (j + 1)) ▸
      (ch_down G (h := h + 1) (j := j) h1 ((by simp only [List.length_cons]; omega : h + (p :: l).length = h + 1 + l.length) ▸ h2) (Nat.le_of_succ_le_succ h3)
      fun i q e m => (by omega : h + (i + 1) = h + 1 + i) ▸ h4 (i + 1) q e (Nat.succ_le_succ m)).1, nofun⟩
theorem Un.len {u n j} (h : Un y u n j) : u.length = n + 1 := by have := congrArg List.length h.2; have := h.1; simp at *; omega
theorem Un.on {u n j i} (h : Un y u n j) (h1 : j ≤ i) (h2 : i ≤ n) : ∃ b, u[i]? = some b ∧ ev y b = 1 := by
  have := congrArg (·[i]?) h.2
  simp only [List.getElem?_map] at this
  rw [List.getElem?_append_right (by simpa using h1), List.getElem?_replicate, ite_eq_left (by simp; omega)] at this
  exact Option.map_eq_some_iff.mp this
theorem Un.rise {u n j} (h : Un y u n j) : Rise y ([] :: u) := by
  refine ⟨fun b m => (List.mem_cons.mp m).elim (fun e => e ▸ .inl ev_nil) fun m => ?_, List.pairwise_cons.mpr ⟨fun _ _ e => absurd (ev_nil.symm.trans e) k01, ?_⟩⟩
  · exact (List.mem_append.mp (h.2 ▸ List.mem_map_of_mem m)).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
  · rw [← List.pairwise_map (f := ev y) (R := fun a b => a = 1 → b = 1), h.2]
    exact List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr id), List.pairwise_replicate.mpr (.inr id), fun _ _ _ m _ => List.eq_of_mem_replicate m⟩
theorem named_ok (w : Wd X y E C) {k l s m} {top : Dv} (hl : l.length ≤ 9) (h1 : Ch y E C s l (top.w y)) (h2 : Tre cf E C l.length (top.w y) m) :
    Sp (named X k l top) fun n => ∃ u, Ok E C ((Op.list k u).name cf) (n.w y) ∧ (nz u).Perm m :=
  (unary_ok w.toOk).bind fun u ⟨j, hu⟩ => (pick_ok w.toOk hu (by simp)).bind fun r hr => (Sp.mapM fun _ _ => dot0_ok w.toOk).bind fun _ hz =>
    (hh_ok w.toOk).bind fun ⟨q, o⟩ ⟨f, cl⟩ => Sp.pure (by
      obtain ⟨_, (rfl : q = _), _, rfl, rfl⟩ := f
      have hj := hu.1
      obtain ⟨v, a, b⟩ := (ch_down w.G (h := 0) h1 (by rwa [Nat.zero_add]) hj fun i p e m => by
        have hi := (List.getElem?_eq_some_iff.mp e).1
        obtain ⟨b, b1, b2⟩ := hu.on m (Nat.le_of_lt hi)
        obtain ⟨_, _, z, _⟩ := hz.left ((b, p), i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨b1, e⟩))
        have z := z fun q m => List.mem_singleton.mp m ▸ .inr b2
        simp only [List.foldr_cons, List.foldr_nil, b2, ite_true, val_add, BitVec.ofNat_eq_ofNat, BitVec.xor_zero] at z
        rw [Nat.zero_add, w_eq (x1 z)]; exact em_tre w (by omega)).1
      rw [Nat.zero_add, ← w_eq hr] at a
      have hs := cl.hs w (m := [k.w, num j, r.w y]) (by
        rw [Dv.w, list_frame k (by omega)]; simp only [List.map_cons, List.map_nil, Dv.val, ev_k w.toOk, numF_ok w.toOk hu, ev_nil])
      refine ⟨v, ?_, b⟩
      simp only [Op.name, ok_bind, ok_need, ok_h, chunks_len a, Nat.mul_div_cancel_left _ cf_ok.2.1, lg_two]
      exact ⟨(), show j ≤ 9 by omega, _, a, hs⟩)
theorem chunks_nd (w : Wd X y E C) : ∀ {c : List (List Dv × Dv)} {u : List Form}, c.length = u.length →
    (∀ r ∈ c, r.1.length = 16 ∧ Cl X y .ch (r.1.map (·.val y)) (r.2.val y)) → ∃ ms, All2 (Nd y E C 0) (u.zip (c.map (·.2))) ms ∧
      ms.flatten = nz ((c.flatMap (·.1)).map (·.w y)) ∧ (c.flatMap (·.1)).length = 16 * c.length
  | [], [], _, _ => ⟨[], .nil, rfl, rfl⟩
  | r :: c, _ :: u, e, h => by
    obtain ⟨ms, a, b, d⟩ := chunks_nd w (c := c) (u := u) (Nat.succ.inj e) fun r m => h r (List.mem_cons_of_mem _ m)
    obtain ⟨h1, h2⟩ := h r List.mem_cons_self
    exact ⟨nz (r.1.map (·.w y)) :: ms, .cons ⟨_, ok_bind.mpr ⟨(), ok_need.mpr (by rw [List.length_map, h1]; rfl), ok_h.mpr (h2.w w (by rw [h1]; rfl))⟩, .refl _⟩ a,
      by rw [List.flatten_cons, b, List.flatMap_cons, List.map_append, nz_append], by rw [List.flatMap_cons, List.length_append, h1, d, List.length_cons]; omega⟩
theorem pair_ok (w : Wd X y E C) {d k} (hd : d ≤ 9) : Sp (pair X d k) fun r => ∃ l m, Ok E C ((Op.list k l).name cf) (r.1.w y) ∧ Ok E C ((Op.list k m).name cf) (r.2.1.w y) ∧
    (nz (r.2.2.map (·.w y))).Perm (nz l ++ nz m) ∧ r.2.2.length = 16 * (2 ^ d + 1) :=
  (Sp.mapM fun _ _ => chunk_ok w.toOk).bind fun c hc => (unary_ok w.toOk).bind fun u ⟨j, hu⟩ => by
    have l1 : c.length = 2 ^ d + 1 := hc.len.symm.trans List.length_range
    have l2 : c.length = ([] :: u).length := by have := Nat.two_pow_pos d; rw [List.length_cons, hu.len]; omega
    obtain ⟨ms, a1, a2, a3⟩ := chunks_nd w l2 fun r m => let ⟨_, _, h, _⟩ := hc.right r m; h
    refine (levels_ok w (by omega) a1 (by rw [List.map_fst_zip (by rw [List.length_map]; omega)]; exact hu.rise) (by rw [List.length_zip, List.length_map]; omega)).bind
      fun t ⟨j1, j2, j3, a, b, j4, j5, j6⟩ => ?_
    rw [Nat.zero_add] at j4 j5
    exact (named_ok w (by rw [List.length_map]; omega) j2 (by rw [List.length_map, j1]; exact j4)).bind fun _ ⟨l, p1, p2⟩ =>
      (named_ok w (by rw [List.length_map]; omega) j3 (by rw [List.length_map, j1]; exact j5)).bind fun _ ⟨m, q1, q2⟩ =>
        Sp.pure ⟨l, m, p1, q1, a2 ▸ j6.symm.trans (p2.append q2).symm, l1 ▸ a3⟩
end PrimeDesign.CircuitLink
