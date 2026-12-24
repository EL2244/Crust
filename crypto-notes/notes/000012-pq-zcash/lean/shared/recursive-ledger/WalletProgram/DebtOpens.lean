import WalletProgram.DebtInputCases
/-! A debt opens; one input keeps the invariant. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k n m : Nat} {bk : Bool} {co : N.I} {X X' : Nat → Xs P} {x : In N P.Msg P.Req P.Rep}
attribute [local irreducible] close feed emit answer
theorem slp_eq : (slp w h).sm = h.sm ∧ (slp w h).on = h.on ∧ ((slp w h).armed = [] ∨ (slp w h).armed = h.armed ∧ w.now ≤ h.last + N.gap) := by unfold slp; split; exact ⟨rfl, rfl, .inl rfl⟩; exact ⟨rfl, rfl, .inr ⟨rfl, by omega⟩⟩
theorem Sx.opened {y lg u ag hd} (s : Sx O κ i co (.act a.id (.pay y false lg u) ag hd) w v h g n m) {hs al g0 sn fl} {Z : Xs P}
    (e : v = { (P.step h.st w.now co (.act a.id (.pay y false lg u) ag hd)).2.foldl (emit E i co) { w with hosts := hs, alarm := al } with snaps := sn, files := fl }) (a0 : hs[i]? = some g0)
    (k0 : g0.st = g.st ∧ g0.own = h.own ∧ g0.grp = h.grp ∧ g0.on = h.on ∧ g0.shown = h.shown) (t : The g0.armed a) (fa : a.top = 0 ∧ a.t0 = w.best.length ∧ (a.owe = none ∨ a.owe = debt E w (slp w h) a.id (.pay y false lg u) ag))
    (ac : w.acts[a.id]? = some (.pay y false lg u)) (tk : O.tk a.id) (sh : h.shown.isSome) (cl : CleanL w i a.id) (op : Opens E w h co (.act a.id (.pay y false lg u) ag hd)) (hh : 0 ∈ h.on → hd = [] ∨ 0 ∈ hd) (z0 : ∀ s t k r c, Z s t k false (.ask r) c) : Jh O v Z i g a.id := by
  have mu := O.mute (i := a.id) (a := y) (ln := false) (lg := lg) (v := u) (ag := ag) (hd := hd) co s.b0 s.gr; have f := s.fed; have gv := f.new; rw [e] at gv; obtain ⟨e1, e2, e3, e4⟩ := s.same; have cx := s.cx
  have db (en) (q : a.owe = some en) : debt E w (slp w h) a.id (.pay y false lg u) ag = some en := (fa.2.2.resolve_left (by simp [q])).symm.trans q
  by_cases na : NoAsk (P.step h.st w.now co (.act a.id (.pay y false lg u) ag hd)).2 a.id
  · obtain ⟨g', l, b1, b2, -⟩ := emits_still (E := E) (co := co) (w := { w with hosts := hs, alarm := al }) _ a0 t (.inl na) fun _ _ q => absurd q (mu.2 _ _)
    cases gv.symm.trans b1.new; exact .inl fun b q j en o => let ⟨_, _, r, _⟩ := op en (db en (b2.2 b q j ▸ o)); absurd r (na _ _)
  obtain ⟨j, q, ak, hq⟩ : ∃ j q, .ask j a.id q ∈ (P.step h.st w.now co (.act a.id (.pay y false lg u) ag hd)).2 ∧ ∀ en ∈ a.owe, (h.own, a.id) ∈ w.means ∧ Fit E w h y q en := by
    cases o : a.owe; simp only [NoAsk, Classical.not_forall, Classical.not_not] at na; obtain ⟨j, q, r⟩ := na; exact ⟨j, q, r, nofun⟩
    obtain ⟨r1, q, r2, r3⟩ := op _ (db _ o); exact ⟨0, q, r2, fun _ o => by cases o; exact ⟨r1, r3⟩⟩
  obtain ⟨rfl, g', l, r, l', b, b1, b2, b3, b4, b5, b6, b7, b8⟩ := emits_ask (w := { w with hosts := hs, alarm := al }) a0 t ⟨k0.2.2.1.trans s.gr, k0.2.2.2.2 ▸ sh, by have := s.cs; rwa [e] at this⟩ ac mu ak
  cases gv.symm.trans b1.new; rw [k0.2.1] at b6 b7 b8; rw [k0.1] at b7 b8; have rc : v.recs = w.recs ++ (l ++ [r] ++ l') := e ▸ b1.recs
  refine (Classical.em (Ex O v g b)).imp (fun o c q j => b2.2 c q (j.trans b3.symm) ▸ o) fun o => ?_
  simp only [Ex, Classical.not_forall, not_or, Classical.not_not, e3, Nat.not_lt] at o; obtain ⟨en, o, -, o1, o2, o3⟩ := o
  have rd : (∃ s ∈ h.shown, s.2.1 = w.now ∧ s.1 = tipOf w.best) ∧ 0 ∈ h.on := by
    rcases b7 with b7 | ⟨_, _, u', h', _, -, c1, c2, c3⟩
    · have sl := slp_eq (w := w) (h := h); simp only [Host.sm, Prod.mk.injEq] at sl; simpa only [sl.1, sl.2.1] using ready_inv (debt_inv (db en (b7 ▸ o))).1 (sl.1.2.2.1.trans s.gr)
    · rw [c3] at o; have o := (Option.ite_none_right_eq_some.1 o).1; simp only [Bool.and_eq_true] at o; simpa only [c2, c1.same, c1.fix, k0] using ready_inv o.1.1 (c1.fix.2.1.trans (k0.2.2.1.trans s.gr))
  obtain ⟨l0, on⟩ := s.p0.now cx rd.1; have l1 := (s.stp.top l0).1; rw [(Y.lit l1).1, chain_eq (w := { w with hosts := hs, alarm := al }) (c := w.best) cx.uq cx.ch cx.best, Option.getD_some] at b7 b8
  have ft : (Fit E w h y q en ∧ en ≤ w.best.length + N.life) ∧ ∀ z y', devB E w h.own q N.gen = some (.pay z 0, y') → (∀ k ∈ keyOf E w z.src, h.own ∈ k.2.1) → (h.own, a.id) ∈ w.means := by
    rcases b7 with b7 | ⟨z, _, u', h', _, c0, c1, c2, c3⟩; exact ⟨⟨(hq en (b7 ▸ o)).2, (debt_inv (db en (b7 ▸ o))).2⟩, fun _ _ _ _ => (hq en (b7 ▸ o)).1⟩
    rw [c3] at o; replace o := Option.ite_none_right_eq_some.1 o; obtain ⟨o, ⟨⟩⟩ := o; simp only [Bool.and_eq_true, Option.any_eq_true, all_eq_true, contains_iff_mem, c1.key, c1.same] at o; change (devB E w _ _ _).map _ = _ at c0
    refine ⟨⟨⟨?_, fun z' _ _ q => by rw [q] at c0; cases c0; exact .inl (Nat.min_le_left ..)⟩, Nat.min_le_right ..⟩, fun z' _ q j => by rw [q] at c0; cases c0; exact let ⟨k, k1, k2⟩ := o.2; k2 _ (j k k1)⟩
    cases j : w.first (P.about q); rfl; have := c1.first (y := P.about q) (by show (w.first _).isSome; simp [j]); rw [this] at o; exact j ▸ o.1.2
  have mr : r ∈ v.recs := by simp [rc]
  obtain ⟨d, ρ, d1, d2, d3, d4, d5, d6, d9, d7, d8⟩ := O.opn co s.b0 s.gr cx s.bs.v s.p0.g s.u.1 (f.st ▸ s.ug) s.u.2.1 (b6.2.2.2.1 ▸ s.u.2.2.rq r mr _ b6.2.2.2.2.1) ac (s.u.2.2.act _ _ (e4 ▸ ac)) (hh rd.2) l0 on (f.st ▸ O.post s.b1 (e2 ▸ cx.best) l1) tk ak o1 ft.1.2 o2 ft.1.1
  obtain ⟨z, y', c1, -, -, -, c2⟩ := d8 _ s.u.2.2.gen; obtain ⟨j1, j2, j3, j4, j5⟩ := b8 z 0 (congrArg (Option.map (·.1)) c1); rw [← f.st, ← fa.1, ← j4] at d7; rw [fa.2.1, ite_self] at j5; subst d2 d5
  have := lim_pos Y b.top; have bt := s.bs.num.2
  refine ⟨b, d, (w.recs ++ l).length, false, b3, f.cfg.1 ▸ ⟨⟨r, by simp [rc], by simp [b6, d1, j1], b6.2.2.2.2.2.2.2.1, .inl ⟨rfl, b6.2.2.2.2.2.2.2.2, by simp only [Rec.pay, b6.2.2.2.2.2.1.trans (congrArg (Option.map (·.1)) c1)]; rfl,
      d1 ▸ f.rest.1 ▸ ft.2 z y' c1 c2, fun t q o1 o2 o3 => ?_⟩⟩, fun j t q o => ?_, fun c q => let ⟨z, y, s1, s2, s3, s4, _⟩ := d8 c q; ⟨z, y, s.le.dev s1, s2, s3, s4⟩, _, _, d1 ▸ e4 ▸ ac⟩,
    b2, ⟨b3.trans d1.symm, d4 ▸ o, j3, b4⟩, ⟨d1 ▸ j2, f.fix.2.1 ▸ rd.2, b1.sh (k0.2.2.2.2 ▸ sh), e3 ▸ o3⟩, by rw [e3, j5, Nat.sub_self]; have := ft.1.2; omega, f.st ▸ f.fix.1 ▸ d9 _ bt,
    fun t q o => by rw [e3] at q; rwa [q.eq_of_length_le (d3 ▸ o)], _, _, e1 ▸ O.mono (Nat.le_refl _) s.le.sig' d7, l1, e3 ▸ suffix_rfl, by omega, e1 ▸ e3 ▸ tm_top j5 (O.cap d7 l1).2.1 (Nat.le_refl _) (f.fix.1 ▸ bt) nofun, z0 ..⟩
  · rw [f.rest.2.1, d1]; exact (mem_append.1 (rc ▸ q)).elim (fun q => (cl t q (d1 ▸ o1)).2 o2 o3) fun q => by simp [Rec.yes, (b1.nw t q).1] at o2
  · rw [rc, ← append_assoc, ← append_assoc, append_assoc _ [r], getElem?_append] at q; rw [d1] at o; split at q
    · rcases mem_append.1 (mem_of_getElem? q) with q | q; exact absurd ((cl t q o.1).1 o.2.2.2 o.2.1) (by simp [o.2.2.1]); exact absurd o.1 (b5 t (mem_append_left _ q))
    · cases c : j - (w.recs ++ l).length; omega; rw [c] at q; exact absurd o.1 (b5 t (mem_append_right _ (mem_of_getElem? q)))
variable (O κ) in
/-- the premises, for the move that ends in z -/
structure Gl (z : World P) : Prop where (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z) (hb : ∀ v, Mid U E z v → .consent ∉ v.alarm ∧ ∀ h ∈ v.hosts, O.Base v h)
theorem Jw.feed {Z} (G : Gl O κ z) (J : Jw O w X) (I : Iw E Y κ w Z) (m0 : Mid U E z w) (m1 : Mid U E z (feed E i co w x)) (c : U.word co) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true) (pre : ∀ g ∈ w.hosts[i]?, Pre E w g x) (bw : ∀ g ∈ w.hosts[i]?, ∀ t k bk φ c, X i g.xv t k bk φ c → (∃ a ∈ g.armed, O.tk a.id ∧ a.owe.isSome) → w.now ≤ g.last + N.gap → w.now ≤ g.beat + N.gap) (o : ∀ j, j ≠ i → X' j = X j)
    (pa : ∀ h j y ag hd, w.hosts[i]? = some h → h.grp = none ∧ h.ln.edit = false → x = .act j y ag hd → w.acts[j]? = some y ∧ h.shown.isSome ∧ (O.tk j → Pool w j → CleanL w i j ∧ Opens E w h co x) ∧ (0 ∈ h.on → hd = [] ∨ 0 ∈ hd) ∧ ∀ s t k r c, X' i s t k false (.ask r) c)
    (ip : ∀ h d k bk s t φ c, Dr O w i h d k bk → X i s t k bk φ c → (∀ j y ag hd, x ≠ .act j y ag hd) → x ≠ .drop (O.id d) → (∀ g ∈ w.hosts[i]?, g.grp = none) → Inp U w (O.id d) (sigOk E w [·]) x)
    (cb : ∀ h g d k bk t t' φ ψ c c' n m, Dr O w i h.own d k bk → Stp Y w x h g n m → Tr O w x h g d t t' φ ψ c c' → X i h.xv t k bk φ c → X' i g.xv t' k bk ψ c') : Jw O (feed E i co w x) X' := by
  have fm := feed_fm (E := E) i co w x; have sm := fm.same; intro j g a gr ed id tk; cases ah : w.hosts[i]? with
  | none => have e : LedgerRules.HushGames.feed E i co w x = w := by unfold LedgerRules.HushGames.feed; rw [ah]
            rw [e] at a ⊢; exact o j (by rintro rfl; simp [ah] at a) ▸ J j g a gr ed id tk
  | some h =>
  obtain ⟨hs, al, g0, sn, fl, F, e, a0, k0, ar, hF⟩ := feed_split (E := E) (co := co) (x := x) ah; obtain ⟨g1, f⟩ := feed_fed (E := E) (co := co) (x := x) ah
  by_cases ji : j = i; rotate_left
  · obtain ⟨_, l, t⟩ := emits_xt (E := E) (co := co) (P.step h.st w.now co x).2 (w := { w with hosts := hs, alarm := al }) a0; rw [o j ji]
    exact (J j g (f.oth j ji ▸ a) gr ed id tk).imp (fun y b q u => (y b q u).to fm.le (sm.2.2.1 ▸ Nat.le_refl _) rfl ⟨rfl, .inr rfl⟩) fun ⟨b, d, k, bk, q, y, u⟩ => ⟨b, d, k, bk, q,
      y.app fm.le (t := l) (e ▸ t.recs) (fun r q => ⟨(t.nw r q).1, fun s => ji (s.2.1.symm.trans (t.nw r q).2.1)⟩) (f.rest.1 ▸ fun t => t) (f.rest.2.1 ▸ Nat.le_refl _),
      u.to fm.le sm.2.2.1 rfl u.the rfl ⟨Nat.le_refl _, u.num.2.2.1⟩ ⟨fun _ t => t, rfl, rfl, Nat.le_refl _⟩ fun _ _ t => t⟩
  subst ji; cases f.new.symm.trans a; rw [f.cfg.2.1] at gr; rw [f.ln.1] at ed; obtain ⟨g', n, m, f', s1, s2, s3, s4, s5, s6⟩ := I.stp G.f G.q G.kf m0 m1.le hd ah ed; cases f'.new.symm.trans a
  have S : Sx O κ j co x w _ h g n m := ⟨f, s1, s2, s4, s5, s6, m0.cx G.f G.q Y.wt, fm.le, sm, (G.hb w m0).2 h (mem_of_getElem? ah), (G.hb _ m1).2 g (mem_of_getElem? a),
    ⟨let ⟨s, y, e⟩ := s3.2; e ▸ (m0.fin.ins.st s (m0.le.snaps y)).1, c, m1.fin.ins.le m1.le⟩, gr, (G.hb _ m1).1⟩
  rw [← f.st] at k0 hF; have Fi (a) : (F a).id = a.id ∧ ((F a).owe = none ∨ (F a).owe = a.owe) := by rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  by_cases pl : ∃ y ∈ w.acts[id]?, ∀ x lg u, y ≠ .pay x false lg u; exact .inl fun b _ q _ _ => .inl (q ▸ sm.2.2.2 ▸ pl)
  rcases (book_arm (E := E) (w := w) (co := co) (x := x) (h := slp w h)).2 id with ⟨y, ag, hd, rfl, t⟩ | ⟨n1, n2, n3⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := pa h _ _ _ _ ah ⟨gr, ed⟩ rfl; obtain ⟨y, lg, u, rfl⟩ : ∃ x lg u, y = .pay x false lg u := Classical.byContradiction fun q => pl ⟨y, p1, fun _ _ _ e => q ⟨_, _, _, e⟩⟩
    have t := ar ▸ t.map fun a => (Fi a).1; obtain ⟨p3, p6⟩ := p3 tk ⟨_, _, _, p1⟩
    rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact S.opened e a0 (by simp only [k0, and_self]) t (by simp) p1 tk p2 p3 p6 p4 p5
  have nx (y ag hd) : x ≠ .act id y ag hd := fun q => let ⟨_, r⟩ := n1 _ _ _ q; pl ⟨y, (pa h _ _ _ _ ah ⟨gr, ed⟩ q).1, r ▸ nofun⟩
  have nil (q : ∀ b ∈ g0.armed, b.id = id → Ex O w h b) : Jh O (LedgerRules.HushGames.feed E j co w x) (X' j) j g id := by
    obtain ⟨g', t1, t2⟩ := emits_nil (E := E) (co := co) (id := id) _ (w := { w with hosts := hs, alarm := al }) a0 fun p ⟨b, s, t⟩ m r u => O.old (w := w) co x m id r S.b0 ah (pre h ah) c m1.le m1.fin (by
      obtain ⟨b, s', rfl⟩ := mem_map.1 (ar ▸ s); obtain ⟨_, y, -⟩ := n2 b s' ((Fi b).1 ▸ t); rcases (slp_eq (w := w) (h := h)).2.2 with sl | ⟨sl, -⟩ <;> rw [sl] at y; cases y; exact ne_nil_of_mem y) gr nx u p
    rw [e] at a; cases a.symm.trans t1; exact .inl fun b u y => (t2 b u y).elim (fun ⟨a, r1, r2, r3⟩ => (q a r1 r2).to fm.le (sm.2.2.1 ▸ Nat.le_refl _) f.cfg.2.2.2 ⟨y.trans r2.symm, .inr r3⟩) fun ⟨_, _, _, r⟩ => absurd ⟨_, r, nofun⟩ pl
  have nb (q : ∀ b ∈ (book E w co (slp w h) x).armed, b.id = id → Ex O w h b) := nil fun b u y => by obtain ⟨b, u', rfl⟩ := mem_map.1 (ar ▸ u); exact (q b u' ((Fi b).1 ▸ y)).to (.refl _) (Nat.le_refl _) rfl (Fi b)
  rcases (slp_eq (w := w) (h := h)).2.2 with sl | ⟨sl, aw⟩ <;> rw [sl] at n2 n3; exact nb fun b u y => let ⟨_, r, _⟩ := n2 b u y; nomatch r
  rcases J j h ah gr ed id tk with q | ⟨a, d, k, bk, rfl, y, u⟩; exact nb fun b u y => let ⟨a, r, t⟩ := n2 b u y; (q a r (t.1 ▸ y)).to (.refl _) (Nat.le_refl _) rfl t
  rcases n3 a u.the rfl with q | ⟨t, nd⟩; exact nb fun b u y _ r => by simp [q b u y] at r
  rcases hF with ⟨rfl, -⟩ | ⟨rfl, fk⟩; exact nil fun b u _ _ r => by obtain ⟨b, -, rfl⟩ := mem_map.1 (ar ▸ u); cases r
  obtain ⟨b, r1, r2, r3⟩ := S.held (Z' := fun t => X' j g.xv t k bk) e a0 (by simp only [k0, and_self]) (by rwa [ar, map_id]) y u aw (let ⟨_, _, _, _, _, _, _, r⟩ := u.ph; bw h ah _ _ _ _ _ r ⟨a, u.the.1, tk, by simp [u.arm]⟩ aw) (by
    by_cases q : ∃ j y ag hd, x = .act j y ag hd; rotate_left; exact let ⟨_, _, _, _, _, _, _, r⟩ := u.ph; ip _ _ _ _ _ _ _ _ y r (fun _ _ _ _ e => q ⟨_, _, _, _, e⟩) (u.arm.1 ▸ nd) fun _ e => Option.some.inj (ah.symm.trans e) ▸ gr
    obtain ⟨_, _, _, _, rfl⟩ := q; obtain ⟨p1, -, -, p4, -⟩ := pa h _ _ _ _ ah ⟨gr, ed⟩ rfl; exact ⟨fun e => nx _ _ _ (by rw [e, u.arm.1]), S.u.2.2.act _ _ (sm.2.2.2 ▸ p1), p4 u.hst.2.1⟩) fk fun _ _ _ _ _ => cb _ _ _ _ _ _ _ _ _ _ _ _ _ y s6
  exact .inr ⟨b, d, k, bk, r1, r2, r3⟩
end LedgerRules.HushGames
