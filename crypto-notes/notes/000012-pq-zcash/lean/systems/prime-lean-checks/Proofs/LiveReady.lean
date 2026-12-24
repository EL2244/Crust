import Proofs.ByteSwap
import Proofs.LiveLines
import Proofs.DeviceOpenings
/-! Lemmas on ready, joins and closed bundles. -/
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {o : Order} {ob : Nat → Option (Obj Hi)}
variable {K : HHost Hi} {bd : Nat → W} {Pos : W → Nat → Prop} {k : Nat}
theorem All2.appL {R : α → β → Prop} : ∀ {l m l' m'}, All2 R l m → All2 R l' m' → All2 R (l ++ l') (m ++ m')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons a b, h => .cons a (b.appL h)
theorem roots_ok (G : Good E C) {m e} {f : Ln} {as : List Ln} (hf : LnF c E C o m e f) (hf' : f.it.role = .fee)
    (h2 : ∀ x ∈ as, LnF c E C o m e x ∧ x.it.role ≠ .fee) (h3 : (as.map (·.w)).Nodup) : (rootsOf f as).Nodup ∧ 0 ∉ rootsOf f as := by
  have a : All2 (fun (x : Tag × W) r => ∃ l, Hs E C x.1 (x.2 :: l) r) ((.fee, f.w) :: (.af, f.w) :: (as.map (fun l => (.dg, l.w)) ++ as.map fun l => (.au, l.w)))
      (rootsOf f as) := .cons ⟨_, ok_h.mp (hf.fe hf').2.2⟩ <| .cons ⟨_, by simpa [aRoot, Ln.fee, hf'] using hf.ar⟩ <|
    (all2_map fun x hx => ⟨_, ok_h.mp ((h2 x hx).1.d (h2 x hx).2)⟩).appL (all2_map fun x hx => ⟨_, by simpa [aRoot, Ln.fee, (h2 x hx).2] using (h2 x hx).1.ar⟩)
  refine ⟨a.pairwise (P := (· ≠ ·)) (fun x y r s ⟨_, p⟩ ⟨_, q⟩ n (e : r = s) => n (Prod.ext (G.hs (e ▸ p) q).1 (List.cons.inj (G.hs (e ▸ p) q).2).1)) ?_,
    fun h => let ⟨_, _, ⟨_, p⟩, _⟩ := a.right 0 h; G.ne0 p rfl⟩
  · have := List.pairwise_map.mp h3
    simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_map, List.mem_cons, List.mem_append, List.mem_map]
    refine ⟨by grind, by grind, this.imp (by simp), this.imp (by simp), by grind⟩
theorem joins_mk (G : Fine E C) (hc : c.Ok) {a m : W} {e : Nat} {fin : List W} (f0 : 0 ∉ fin) (f1 : fin.length ≤ c.room) : ∀ (r : List Gp) {b : Bld Hi} {cur last n},
    (r = [] → cur = fin) → (cur ++ r.flatMap (·.ls.map (·.ar))).Perm fin → (last :: r.map (·.u)).Pairwise (swap · < swap ·) → (∀ p ∈ r, GpF c E C o m e p) →
    Mk c E C ob b (fun x => ∃ A, x = some (.bun a last A) ∧ Nm c E C .act cur A) n →
    Mk c E C ob (joins c fin b cur r) (fun x => ∃ u A, x = some (.bun a u A) ∧ Nm c E C .act fin A) (n + (r.flatMap (·.ls)).length * 2 ^ 23)
  | [], _, _, _, _, h1, _, _, _, h5 => h5.mono fun _ ⟨A, x, y⟩ => ⟨_, A, x, h1 rfl ▸ y⟩
  | g :: r, b, cur, last, n, _, h2, h3, h4, h5 => by
    obtain ⟨p, ⟨rfl, _, pu⟩, ⟨M, hM, s1, s2, s3⟩, ne, pl⟩ := h4 g List.mem_cons_self
    have wf := p.wf
    have pos := List.length_pos_iff.mpr ne
    have len := h2.length_eq
    rw [List.flatMap_cons, ← List.append_assoc] at h2
    simp only [List.flatMap_cons, List.length_append, List.length_map] at len
    have au := auths_mk (ob := ob) G hc p (fun l h => (pl l h).1) (fun l h => (pl l h).2.1) ne (by omega) hM g.sg .nil 0 0 (Nat.zero_le _) (by omega) s2
      (fun k hk => ⟨Nat.zero_le _, s3 k hk⟩) (Mk.nil.mono fun _ h => .inl ⟨h, rfl, s1⟩)
    rw [s1] at au
    simp only [joins]
    generalize hx : (if r.isEmpty then fin else cur ++ g.ls.map (·.ar)) = nx
    have px : (cur ++ g.ls.map (·.ar)).Perm nx := by
      subst hx; split
      · rename_i k; rw [List.isEmpty_iff.mp k] at h2; simpa using h2
      · exact .refl _
    have h2' := (px.symm.append_right _).trans h2
    have l2 := h2'.length_eq
    rw [List.length_append] at l2
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp h3
    refine (joins_mk G hc f0 f1 r (fun k => by rw [← hx, k]; rfl) h2' o2 (fun q hq => h4 q (List.mem_cons_of_mem _ hq))
      ((h5.node au (k := 2 ^ 22) (R := fun x => ∃ A, x = .bun a g.u A ∧ Nm c E C .act nx A) fun _ _ hx hy => ?_).mono
        (fun _ ⟨_, x, A, y, z⟩ => ⟨A, y ▸ x, z⟩) (Nat.le_refl _))).mono (fun _ h => h) (by rw [List.flatMap_cons, List.length_append]; omega)
    obtain ⟨A, rfl, hA⟩ := hx
    obtain ⟨u, A', rfl, hu, hA'⟩ := hy
    cases hu.fn pu
    simp only [bind_assoc, pure_bind]
    refine sets_ hc (fun h => f0 (h2'.subset (List.mem_append_left _ h))) (by omega) fun A2 h8 => ?_
    simp only [step]
    exact Tot.need_ ⟨trivial, o1 _ List.mem_cons_self⟩ <| (same_nm G hc [(A, _), (A', _)] [(A2, nx)] [] (by simpa using ⟨hA, hA', h8⟩) (by simp) (by simpa using px)
      (by simp; omega)).then (fun _ _ _ => .pure ⟨A2, rfl, h8⟩) (by simp)
theorem rank_ok (G : Good E C) {m e} {zs : List Gp} (h1 : ∀ p ∈ zs, GpF c E C o m e p) (h2 : (zs.map (·.a)).Nodup) :
    (rank zs).Perm zs ∧ (0 :: (rank zs).map (·.u)).Pairwise (swap · < swap ·) := by
  have p : (rank zs).Perm zs := List.mergeSort_perm _ _
  refine ⟨p, List.pairwise_cons.mpr ⟨fun u hu => ?_, List.pairwise_map.mpr ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu; exact swap_pos (G.ne0 (h1 q (p.subset hq)).avk.2.2)
  · refine ((List.pairwise_mergeSort (le := fun a b : Gp => swap a.u ≤ swap b.u) (fun a b c h g => by simp only [decide_eq_true_eq] at *; exact BitVec.le_trans h g)
      (fun a b => by simpa using BitVec.le_total _ _) zs).and (List.pairwise_map.mp ((p.map (·.a)).nodup_iff.mpr h2))).imp_of_mem fun {x y} hx hy h => ?_
    refine BitVec.lt_of_le_ne (of_decide_eq_true h.1) fun k => h.2 ?_
    obtain ⟨_, a1, a2⟩ := (h1 x (p.subset hx)).avk
    obtain ⟨_, b1, b2⟩ := (h1 y (p.subset hy)).avk
    exact AuthorityProofs.avk_inj G a1 ((List.cons.inj (G.hs a2 (swap_inj k ▸ b2)).2).1 ▸ b1)
theorem closed_mk (G : Fine E C) (hc : c.Ok) {B s} (L : HLaws c K E C B s bd Pos) (hn : K.now s < c.emax) {zs : List Gp} {as : List Ln} {f : Ln} {m : W}
    (hz : ∀ p ∈ zs, GpF c E C o m (K.now s) p) (nd : (zs.map (·.a)).Nodup) (hp : (zs.flatMap (·.ls)).Perm (f :: as)) (hr : 2 * as.length + 2 ≤ c.room)
    (hf : f.it.role = .fee) (em : K.now s ≤ f.it.em)
    (h2 : ∀ x ∈ as, x.it.role ≠ .fee ∧ (x.it.role = .spend → Aged c E C Hi.room B o.R (K.now s) k x)) (h3 : (as.map (·.w)).Nodup)
    (h4 : o.fee ≤ f.it.fm ∧ o.x.vb.natAbs ≤ MAX ∧ (as.map (·.sv)).sum = o.x.vb + f.it.o.v ∧ (as = [] → o.x.vb = 0)) :
    Mk c E C ob (closed c K B s o zs f as) (fun x => ∃ A wd Y, x = some (.stamp (K.tip s (K.now s)) Y) ∧ Ok E C (name c .act (sorted (rootsOf f as))) A ∧
      Hs E C .wd [A] wd ∧ Ok E C (name c .wd [wd]) Y) ((as.length + 1) * ((k + 2) * (8 * unit c B) + 2 ^ 22) + (as.length + 1) * 2 ^ 23 + 2 ^ 23) := by
  have hl : ∀ l ∈ f :: as, LnF c E C o m (K.now s) l := fun l h => let ⟨p, a, b⟩ := List.mem_flatMap.mp (hp.symm.subset h); ((hz p a).ls l b).1
  have lf := hl f List.mem_cons_self
  have la := fun x hx => hl x (List.mem_cons_of_mem _ hx)
  obtain ⟨r1, r2⟩ := roots_ok G.toGood lf hf (fun x hx => ⟨la x hx, (h2 x hx).1⟩) h3
  obtain ⟨k1, k2⟩ := rank_ok G.toGood hz nd
  replace hp := (k1.flatMap_right (·.ls)).trans hp
  have len := hp.length_eq
  have r3 : (sorted (rootsOf f as)).length = 2 * as.length + 2 := by rw [(sorted_perm _).length_eq]; simp [rootsOf]; omega
  have r2 : 0 ∉ sorted (rootsOf f as) := fun h => r2 (mem_sorted.mp h)
  rw [List.length_cons] at len
  have a := joins_mk (ob := ob) G hc r2 (by omega) (rank zs) (fun e => by rw [e] at len; cases len) (by
    rw [← List.map_flatMap]
    exact (((List.perm_append_singleton _ _).append (hp.map _)).trans (.cons _ List.perm_middle)).trans (sorted_perm _).symm) k2 (fun p h => hz p (k1.subset h))
    (bundle_mk G hc L hn (by omega) lf hf em (fun x hx => ⟨la x hx, h2 x hx⟩) h4)
  rw [len] at a
  refine (Mk.fix a .nil (k := 7)
    (R := fun x => ∃ A wd Y, x = .stamp (K.tip s (K.now s)) Y ∧ Ok E C (name c .act (sorted (rootsOf f as))) A ∧ Hs E C .wd [A] wd ∧ Ok E C (name c .wd [wd]) Y)
    fun _ _ hx hy => ?_).mono fun _ ⟨_, a, A, wd, Y, b, d⟩ => ⟨A, wd, Y, b ▸ a, d⟩
  obtain ⟨u, A, rfl, hA⟩ := hx
  subst hy; simp only [step]
  exact Tot.h_ fun wd h1 => (name_one hc (G.ne0 h1)).then fun Y hY _ => .pure ⟨A, wd, Y, rfl, ok_bind.mpr ⟨(), ok_need.mpr ⟨sorted_lt r1, r2⟩, hA.1⟩, h1, hY⟩
def Ln.wd (l : Ln) : List W := if l.it.role = .fee then [l.pair.1] else [l.pair.1, l.pair.2]
theorem wd_ne (G : Good E C) {m e} {l : Ln} (h1 : LnF c E C o m e l) : 0 ∉ l.wd := by
  cases hr : l.it.role <;> simp only [Ln.wd, hr, reduceCtorEq, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false, not_or]
  · exact ⟨(G.ne0 (ok_h.mp (h1.sp hr).2.2.2.1)).symm, (G.ne0 (ok_h.mp (h1.sp hr).2.2.2.2)).symm⟩
  · exact ⟨(G.ne0 (ok_h.mp (h1.ou hr).2.1)).symm, (G.ne0 (h1.ou hr).2.2).symm⟩
  · exact let ⟨_, _, h⟩ := (h1.fe hr).2.1; (G.ne0 (ok_h.mp h)).symm
theorem ep_le {a b : Nat} (h : a ≤ b) : c.ep a ≤ c.ep b := Nat.div_le_div_right h
/-- What ready gives before the lines are known, and of any lines. -/
structure Rdy (c : Cfg) (E : Env) (C : Ev → Prop) (v : View Hi) (o : Order) (now : Nat) (wss : List (List Link)) (m id : W) : Prop where
  p1 : All2 (Gr c E C o) o.gs wss
  p5 : Ok E C o.x.m m
  nd : (o.gs.map (·.1.acct)).Nodup
  hold : c.hold ≤ v.ch.len % 2 ^ c.lgE ∨ 0 < c.ep v.ch.len
  pw : wss.flatten.Perm ((true, o.x.fcw) :: o.x.rks.map (false, ·))
  rk : o.x.rks.Pairwise (· < ·)
  t1 : Ok E C (Tx.mk ⟨o.x, o.x.rks.map fun _ => (1, 1), o.fee, 1⟩ o.tsg none).ok id
  sm : Small o.x o.tsg
  cm : Cost E o.x.m (2 ^ 16)
  ids : ((v.ch.all.flatMap (·.2.eff.ins) ++ o.x.ins).map (·.id)).Nodup
  bd : c.ep v.ch.len < c.emax ∧ 2 * o.x.rks.length + 2 ≤ c.room
  ex : o.x.exp = 0 ∨ v.ch.len ≤ o.x.exp
  vb : o.x.vb.natAbs ≤ MAX ∧ (o.x.rks = [] → o.x.vb = 0)
  ls : ∀ {zs : List Gp} {ls as : List Ln} {f}, All2 (fun g p => GpF c E C o m now p ∧ p.a = g.1.acct ∧ p.ls.map (·.it) = g.1.items) o.gs zs →
    ls = zs.flatMap (·.ls) → ls.map (fun l => (l.fee, l.w)) = wss.flatten → ls.filter (·.fee) = [f] → f.it.role = .fee → ls.Perm (f :: as) →
    (∀ x ∈ ls, x.it.role = .spend → Aged c E C Hi.room v.arch o.R now (v.ch.len / 2 ^ c.lgE) x) ∧ now ≤ f.it.em ∧ o.fee ≤ f.it.fm ∧
    (as.map (·.sv)).sum = o.x.vb + f.it.o.v ∧
    (ls.flatMap (·.wd)).Nodup ∧ ∀ u ∈ v.ch.bodies, c.ep v.ch.len ≤ c.ep u.1 + 1 → ∀ w ∈ u.2.words, w ∉ ls.flatMap (·.wd)
theorem All2.flat {γ : Type} {R : γ → β → Prop} {f : α → List γ} : ∀ {l m}, All2 (fun a b => All2 R (f a) b) l m → All2 R (l.flatMap f) m.flatten
  | _, _, .nil => .nil
  | _, _, .cons a b => a.appL b.flat
theorem All2.to_map {γ : Type} {R : γ → β → Prop} {f : α → γ} : ∀ {l m}, All2 (fun a b => R (f a) b) l m → All2 R (l.map f) m
  | _, _, .nil => .nil
  | _, _, .cons a b => .cons a b.to_map
theorem rdy {v : View Hi} (A : Accepted c Hi E C v v.arch) (g12 : ∀ b ∈ v.arch, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) {s : List Seed} {now : Nat}
    (nw2 : c.ep v.ch.len ≤ now + 1) (nw3 : now ≤ c.ep v.ch.len) (h0 : Ok E C (ready c Hi v s o) ()) :
    ∃ wss m id, Rdy c E C v o now wss m id := by
  simp only [ready, ok_bind, ok_need] at h0
  obtain ⟨wss, p1, id, t1, olds, o1, new, n1, _, ⟨on, g1, g2, pw, g4, g5⟩, _, ⟨g6, g7⟩, _, ⟨g8, g9, g10⟩, _, g11, gx, g14, gm, gh⟩ := h0
  simp only [Eff.links, on, ite_true] at pw
  have sm : Small o.x o.tsg := ⟨on, g11⟩
  have cm : Cost E o.x.m (2 ^ 16) := (c_m _).le (by clear g4; omega)
  have t2 := t1
  simp only [Tx.ok, ok_bind, ok_need] at t2
  obtain ⟨_, ⟨_, _, rk, _⟩, m, hm, _, _, t2⟩ := t2
  obtain ⟨vb1, vb2, _⟩ := txid_wf t2
  refine ⟨wss, m, id, ?_, hm, g2, gh.imp_right (·.1), pw, rk, t1, sm, cm, g8, ⟨g9, g10⟩, gx, ⟨vb1, vb2⟩, fun {zs ls as f} z3 z5 z7 f1 ff f3 => ?_⟩
  · rw [← List.map_snd_zip (l₁ := s) (Nat.le_of_eq g1.symm)]
    refine All2.to_map ((ok_mapM.mp p1).imp fun g ws h => ?_)
    simp only [press, ok_bind, ok_need, ok_pure, ok_h] at h
    obtain ⟨_, ⟨_, _, ws, a3, _, _, _, _, _, _, _, _, c0, p5, M, p6, _, _, rfl⟩, _, ⟨b1, b2, b3⟩, _, s1, rfl⟩ := h
    refine ⟨c0, M, a3, p5, p6, b3, b2, b1, fun y hy => ?_⟩
    obtain ⟨_, _, h, _⟩ := (ok_mapM.mp s1).left y hy
    simp only [ok_bind, ok_get, ok_h, ok_sig] at h
    obtain ⟨key, a1, _, a2, _, a3, a4, _⟩ := h
    cases a2.fn p5; cases a3.fn p6; exact ⟨key, a1, a4⟩
  have z4 : ls.map (·.it) = o.items := by
    rw [z5, List.map_flatMap, Order.items, List.flatMap_def, List.flatMap_def]; exact congrArg _ (All2.map_eq.mp (z3.flip.imp fun _ _ h => h.2.2))
  have z6 : ∀ l ∈ ls, LnF c E C o m now l := fun l h => let ⟨p, a, b⟩ := List.mem_flatMap.mp (z5 ▸ h); let ⟨_, _, q, _⟩ := z3.right p a; (q.1.ls l b).1
  have o2 : All2 (fun l k => k.cm = l.cm ∧ k.e0 = l.e0 ∧ ∀ f, f < c.ep v.ch.len + 2 → ∃ x, k.nfs[f]? = some x ∧ Ok E C (nf l.mk' f) x)
      (ls.filter ((fun x : Item => decide (x.role = .spend)) ∘ (·.it))) olds.flatten := by
    rw [z5, List.filter_flatMap]
    refine All2.flat ((z3.flip.comp (ok_mapM.mp o1).flip).imp fun p ks ⟨g, ⟨a, b, d⟩, h⟩ => ?_)
    rw [← d, List.filter_map] at h
    exact (ok_mapM.mp h).of_map.impm fun l hl k _ h => let q := a.ls l (List.mem_filter.mp hl).1
      look_line q.1 (by simpa using (List.mem_filter.mp hl).2) ((q.2.2.trans b).symm ▸ h)
  generalize olds.flatten = old at *
  have fee := gm _ (z4 ▸ List.mem_map_of_mem (f3.symm.subset List.mem_cons_self)) ff
  have sum : (as.map (·.sv)).sum = o.x.vb + f.it.o.v := by
    have a := sv_sum ls
    have b := perm_sum (f3.map (·.sv))
    rw [z4] at a
    simp only [List.map_cons, List.sum_cons, show f.sv = -f.it.o.v by simp [Ln.sv, ff]] at b
    clear g11; omega
  clear gx g11 g4 g10 g2 vb1 vb2 sm cm t1 p1 o1 z3 z5
  have ey : c.ep v.ch.len = v.ch.len / 2 ^ c.lgE := rfl
  generalize v.ch.len / 2 ^ c.lgE = k at ey ⊢
  rw [← z4, ← z7, List.zip_map', List.filter_map] at n1
  have n1 := (ok_mapM.mp n1).of_map
  have hit : ∀ k ∈ old, ∀ b ∈ v.ch.bodies, ∀ w ∈ b.2.words, w ∉ k.nfs := fun k hk => by simpa [Look.hit] using fun a b h => List.all_eq_true.mp (g6 k hk).2 (a, b) h
  have aged : ∀ x ∈ ls, x.it.role = .spend → Aged c E C Hi.room v.arch o.R now k x := fun x hx hs => by
    obtain ⟨q, hq, ⟨q1, q2, q3⟩, _⟩ := o2.left x (List.mem_filter.mpr ⟨hx, by simpa using hs⟩)
    obtain ⟨b, hb, hw⟩ := List.mem_flatMap.mp (g6 q hq).1
    obtain ⟨hb, he⟩ := List.mem_filter.mp hb
    have he : c.ep b.1 = x.e0 := q2 ▸ of_decide_eq_true he
    have := ep_le (c := c) (Nat.le_of_lt (A.ht.2 b (List.mem_filter.mp hb).1))
    have th := @thin_of _ _ _ _ _ g12 (List.all_eq_true.mp g14 q hq)
    rw [q1, q2] at th
    refine ⟨g12, A.len.1 ▸ gh.imp_right fun h => q2 ▸ h.2 q hq, by omega, ⟨mem_epw.mpr ⟨_, he, (A.filed _ _).mpr ⟨b, hb, rfl, q1 ▸ hw⟩⟩,
      fun h => th List.mem_cons_self (Nat.le_refl _) (by omega)⟩, fun e h' h => ?_⟩
    obtain ⟨y, y1, y2⟩ := q3 e (by omega)
    have y0 := th (List.mem_cons_of_mem _ (List.mk_mem_zipIdx_iff_getElem?.mpr y1)) h' (by omega)
    have y1 := List.mem_of_getElem? y1
    refine ⟨y, y2, y0, fun h => ?_⟩
    obtain ⟨t, _, h⟩ := mem_epw.mp h
    obtain ⟨b, hb, _, h⟩ := (A.filed _ _).mp h
    exact hit q hq b hb y h y1
  have w2 : ((ls.filter ((fun x : Item => decide (x.role = .spend)) ∘ (·.it)) ++ ls.filter ((fun x : Item => decide (x.role ≠ .spend)) ∘ (·.it))).flatMap (·.wd)).Sublist (old.flatMap (·.nfs) ++ new.flatten) := by
    rw [List.flatMap_append, ← List.flatMap_id]
    refine (All2.sub (o2.impm fun l hl q _ h => ?_)).append (All2.sub (n1.impm fun l hl q _ h => ?_)) <;> obtain ⟨hl, hr⟩ := List.mem_filter.mp hl
    · have hr : l.it.role = .spend := by simpa using hr
      obtain ⟨_, a1, a2⟩ := h.2.2 now (by omega)
      obtain ⟨_, a3, a4⟩ := h.2.2 (now + 1) (by omega)
      cases a2.fn ((z6 l hl).sp hr).2.2.2.1; cases a4.fn ((z6 l hl).sp hr).2.2.2.2
      simpa [Ln.wd, hr] using pair_sub a1 a3
    · simp only [ok_ite, ok_bind, ok_pure, ok_h, ok_mapM, t2.fn (z6 l hl).tx.1] at h
      obtain ⟨a, a1⟩ | ⟨a, _, a1, _, a2, rfl⟩ := h
      · obtain ⟨x, hx, ⟨_, a2, a3⟩, _⟩ := a1.left now (by rw [List.mem_range'_1]; omega)
        obtain ⟨_, a4, a5⟩ := ((z6 l hl).fe a).2.1
        cases a2.fn a4; cases a3.fn a5; simpa [Ln.wd, a] using hx
      · have ho : l.it.role = .out := (by intro x; cases x <;> simp : ∀ x : Role, x ≠ .spend → ¬ x = .fee → x = .out) _ (by simpa using hr) a
        cases a1.fn ((z6 l hl).ou ho).2.1; cases a2.fn ((z6 l hl).ou ho).2.2; simp [Ln.wd, a]
  have w3 := (List.filter_append_perm ((fun x : Item => decide (x.role = .spend)) ∘ (·.it)) ls).symm.flatMap_right (·.wd)
  simp only [Function.comp_def, ← decide_not] at w2 w3
  refine ⟨aged, Nat.le_trans nw3 fee.1, fee.2, sum, w3.nodup_iff.mpr (g5.sublist w2), fun q hq h w hw hw' => ?_⟩
  · rcases List.mem_append.mp (w2.subset (w3.subset hw')) with x | x
    · obtain ⟨j, hj, x⟩ := List.mem_flatMap.mp x; exact hit j hj q hq w hw x
    · have := ep_le (c := c) (Nat.le_of_lt (A.ht.2 q (List.mem_filter.mp hq).1))
      refine g7 w x (List.mem_append.mpr ((by omega : c.ep q.1 = c.ep v.ch.len ∨ c.ep q.1 = c.ep v.ch.len - 1).imp ?_ ?_)) <;>
        exact fun e => List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true e⟩, hw⟩
end PrimeDesign
