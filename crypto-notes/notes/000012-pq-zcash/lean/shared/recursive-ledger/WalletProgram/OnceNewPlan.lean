import WalletProgram.OnceHostStep
/-! The once property: a new plan against what the line knows. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre sub)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {A : Prop} (Λ : Laws L S U G) (O : LawO L S U G Λ.A) {w v z : World L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat}
theorem Born.cfg {g g' : Cfg N} {k} (e : g'.born = g.born) : ∀ {c}, Born S g k c → Born S g' k c | [], _ => trivial | _ :: _, a => ⟨a.1.cfg e, e ▸ a.2⟩
theorem kept_length {g k c} : (keptOf L S g k c).length = c.length := Eq.trans (by have := congrArg length (kept_len (E := L.env g) k (chOf L S g c)); rw [length_map, length_map] at this; exact this) (chOf_len (S := S) (g := g) c)
theorem held_ids {k a c} (e : S.ks k = (h.e.accs G w).map (·.1)) : HushGames.held G w h a c = (ids S k 0 a c).map (·.1) := by unfold ids; rw [e, filter_map, flatMap_map]; rfl
theorem OnceProperty.accs_sub {e : HE L.prog} {g} (o : Own G w e g) : e.accs G w ⊆ HushGames.accs G w := fun k m => by
  unfold HE.accs at m; cases x : e.g G <;> rw [x] at m; exact mem_append_left _ (mem_flatMap.2 ⟨_, mem_range.2 o.own.1, m⟩); exact mem_append_right _ (mem_flatMap.2 ⟨_, e.mem x, m⟩)
theorem alive {g k c} {q : E.Q} (n : (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).void q = false) : Alive q.plan c.length := by
  have := mt (void_spec ..).2 (Bool.eq_false_iff.1 n); rw [kept_length] at this; simp only [not_or, Bool.not_eq_false] at this; exact ⟨by have := this.2.2.2.1; omega, this.2.2.2.2⟩
include Λ
theorem up_inj {a b} (e : L.up a = L.up b) : a = b := by rw [← Λ.C.du a, e, Λ.C.du]
theorem Hot.len (a : Hot S U G z w i h V) {k c} (l : Lit w h.st.2.s k) (m : c ∈ w.chains) (t : HushGames.tipOf c = L.up k.2.1.tip) : h.st.2.s.sig.mx = c.length := ((a.j.m.top k l.1).2.2 l.2.1 l.2.2.2.1).symm.trans (a.j.m.view Λ a.wi l.1 m t).2.1
theorem Hot.under (a : Hot S U G z w i h V) {c d n} (m : c ∈ w.chains) (u : d ∈ w.chains) (l : d.length ≤ c.length) (o : n ≤ N.fin) : d.drop N.fin <:+ c.drop n :=
  suffix_of_suffix_length_le (a.ci.under u m l) (drop_suffix ..) (by simp; omega)
/-- the first request of a new file: the act's known txids exclude it -/
theorem Nw.fst (a : Hot S U G z w i h V) {l l' k p c} (lt : Lit w h.st.2.s k) (pm : p ∈ h.st.2.s.sig.pl) (kl : KL S U G w h.e l') (n : Nw A w h.e h.st.2 l k p) (m : c ∈ w.chains) (t : HushGames.tipOf c = L.up k.2.1.tip) (np : ¬HushGames.pre w w.recs.length (L.nm p)) :
    (∃ a ch x ins pl co, (L.fn h.st.1).build a k.1 ch x ins pl co = some p.2.2 ∧ ch.length = c.length) ∧ HushGames.Fst U (HushGames.pre w w.recs.length) (L.nm p).1 (L.nm p).2 h.ln.know c := by
  obtain ⟨-, -, j, y, _, _, _, x, _, _, _, _, r, ac, ai, -, bd, -, nm, mt⟩ := n; have ua := (a.fin.ins.le a.le).act; have ej : L.unaid p.2.1 = j := by rw [ai, Λ.C.aid (ua _ _ ac)]
  obtain ⟨k1, k2⟩ := kl.2.pl k lt.1; have pl {f} (u : f ∈ h.st.2.s.sig.pl) : U.plan k.1 f.2.2 := (k1 f u).2.elim (·.1) (·.1)
  refine ⟨⟨_, _, _, _, _, _, bd, (a.j.m.view Λ a.wi lt.1 m t).2.2⟩, fun s ps => ?_⟩
  have nc : s ∉ mined c := fun o => by have := HushGames.pre_asked.1 ps; rw [show w.asked _ _ = _ from ej ▸ nm c m t s o] at this; cases this
  refine ⟨nc, fun kn d ch sx m1 m2 => ?_⟩; rcases (k2 _ kn).2 with ⟨f, f1, f2, rfl⟩ | ⟨e, e1, e2, e3, -⟩
  · obtain ⟨q, q1, rfl⟩ := mem_map.1 f1
    obtain ⟨n, n1, n2⟩ := mt q f1 (by rintro rfl; exact np ps) (.inl (((a.j.m.blt lt.1 f1).act Λ ua).1.symm.trans ((congrArg L.aid f2).trans ((a.j.m.blt lt.1 pm).act Λ ua).1)))
    exact np (by have := Λ.P.meet (pl f1) (pl pm) ch n1 n2 m1 m2; unfold Link.nm; rwa [← this])
  · have s := a.under Λ m e1 (a.len Λ lt m t ▸ e2) (Nat.le_refl _); exact nc (HushGames.mined_sfx (s.trans (drop_suffix ..)) (e3.shut Λ d ch (s.trans sx) m1))
include O
/-- an unsure plan meets every loose one -/
theorem Nw.duty (a : Hot S U G z w i h V) (go : GO S U G A w) (hA : A) {l l' k p c y x b d f r} (lt : Lit w h.st.2.s k) (kl : KL S U G w h.e l') (fa : ∀ f ∈ h.st.2.s.sig.pl, FndA L S U k.1 f.2.2) (n : Nw A w h.e h.st.2 l k p)
    (old : ∀ f ∈ h.st.2.s.sig.pl, f ≠ p → L.nm f ∈ h.ln.know) (m : c ∈ w.chains) (t : HushGames.tipOf c = L.up k.2.1.tip) (np : L.nm p ∉ h.ln.know) (ag : ∃ r ∈ h.armed.find? (·.id == L.unaid p.2.1), r.again = true)
    (ax : w.acts[L.unaid p.2.1]? = some (.pay x b d f)) (kn : y ∈ h.ln.know) (lo : HushGames.loose G w h c x.src y = true) (f0 : r ∈ w.first y.2) : ∃ j ∈ L.prog.ins r.1.q, j ∈ (E.ins p.2.2).map L.up := by
  obtain ⟨-, -, j, _, _, _, _, x', _, _, _, _, ar, ac, ai, is, -, fa', -, mt⟩ := n; have ua := (a.fin.ins.le a.le).act; cases show L.unaid p.2.1 = j by rw [ai, Λ.C.aid (ua _ _ ac)]
  cases ac.symm.trans ax; obtain ⟨k1, k2⟩ := kl.2.pl k lt.1; have pl {f} (u : f ∈ h.st.2.s.sig.pl) : U.plan k.1 f.2.2 := (k1 f u).2.elim (·.1) (·.1)
  obtain ⟨_, fr', u, um, uu, ub, s, _, us, l1, l2, n, l3, l4, l5, l6⟩ := HushGames.loose_inv lo; cases f0.symm.trans fr'
  obtain ⟨r1, r2, r3⟩ := HushGames.find_first (p := fun r => r.use && L.prog.about r.q == y.2) f0; simp only [Bool.and_eq_true, beq_iff_eq] at r2
  obtain ⟨-, g0, k0, _, _, _, p0, (e0 : r.1.q = _), -, ⟨-, u0, -⟩, -, -, b0⟩ := go.ur _ _ r1 r2.1
  have a0 : L.up (E.txid p0.2.2) = y.2 := by rw [← r2.2, e0]; exact (Λ.P.about ..).1.symm
  have i0 : L.prog.ins r.1.q = (E.ins p0.2.2).map L.up := by rw [e0]; exact (Λ.P.about ..).2
  obtain ⟨⟨_, ch0, _, _, _, _, b0, (c0 : _ = r.1.seen.length)⟩, -⟩ := b0 fun ⟨j, j1, t, j2, j3⟩ => by simpa [j3, a0] using r3 j j1 t j2
  obtain ⟨ju, um'⟩ := mem_iff_getElem?.1 um; obtain ⟨-, g1, k1, _, _, _, p1, (e1 : u.q = _), -, ⟨-, u1, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, w1, w2, w3, -⟩, -⟩, w4, w5, -⟩ := go.ur _ _ um' uu
  have a1 : E.txid p0.2.2 = E.txid p1.2.2 := up_inj Λ (by rw [a0, ← ub, e1]; exact (Λ.P.about ..).1)
  obtain ⟨pu, wu, _, dr⟩ := go.sb.scr u um _ us; rw [e1] at dr; obtain ⟨_, ⟨⟩, -, -, t1⟩ := Λ.P.fits (ua _ _ w1) w2 w3 u1 (w5 pu wu) w4 dr
  have t2 := (O.same u1 u0 a1.symm).2 _ (O.till (ua _ _ w1) w2 w3 u1 (w5 pu wu) w4 dr u0 b0 a1 (c0 ▸ l5) l4)
  have ky := (a.j.m.keys Λ a.wi a.j.own lt.1).1; rw [i0] at l1 l6 ⊢; rw [held_ids ky] at l1 l6; have hk := (a.j.m.key k lt.1).1
  have hon : ∀ y ∈ S.ks k.1, HushGames.Hon U G y := fun y u => by rw [ky] at u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact a.wi.hon (OnceProperty.accs_sub a.j.own u')
  have bo := born_ok Λ a.wi a.ci a.le a.fin a.snap a.j.own a.j.m lt.1; have mn := a.ci.sfx c m _ (drop_suffix n c); have vw := (a.j.m.view Λ a.wi lt.1 m t).1
  rcases (k2 _ kn).2 with ⟨f, f1, f2, f3⟩ | ⟨e, e1, e2, ⟨g, q, q1, q2, q3, q4, q5⟩, -⟩
  · obtain ⟨q, q1, rfl⟩ := mem_map.1 f1; have a2 := up_inj Λ (a0.trans f3.symm); have sm := O.same u0 (pl f1) a2; rw [HushGames.sub_permO (sm.1.map _)] at l1 l6
    have ac := O.acct hk hon (a.wi.ch _ mn) (bo _ mn) is (pl f1) (fa _ f1) l6
    refine (fun ⟨j, j1, j2⟩ => ⟨_, mem_map_of_mem (sm.1.symm.subset j1), mem_map_of_mem j2⟩) <| mt q f1 (by rintro rfl; exact np (by unfold Link.nm; rw [f2, f3]; exact kn)) (.inr ⟨?_, ?_, fun f' g1 g2 g3 => Bool.eq_false_iff.2 fun o => ?_, ac⟩)
    · obtain ⟨r, r1, r2⟩ := ag; rw [HushGames.Host.e, find?_map] at fa'; cases (congrArg (Option.map HushGames.Arm.e) r1).symm.trans fa'; exact r2
    · cases du : k.2.1.due q; exact .inl rfl; refine .inr ⟨hA, ?_⟩; rw [vw] at du; replace du := (Bool.and_eq_true_iff.1 du).imp_right (Bool.not_eq_true' _).mp; have al := alive du.2
      rcases l1 with o | o | o | ⟨o, _, _, _, o'⟩
      · have := t1 _ ((O.same (pl f1) u1 (a2.symm.trans a1)).2 _ al); omega
      · exact f2 ▸ o
      · exact nomatch o.symm.trans (O.held hk hon (a.wi.ch _ m) (bo _ m) is (pl f1) (fa _ f1) ac du.1)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, v1, v2, v3, v4, -⟩ := a.j.m.blt lt.1 f1; rw [← f2, v4, Λ.C.aid (ua _ _ v1), v1] at o'; cases o'
        exact nomatch al.2.symm.trans (O.cross v2 v3 (pl f1) u0 b0 a2 (c0 ▸ l5) (Nat.sub_le ..) (l5 ▸ o))
    · rw [vw, viewOf_eq] at o; obtain ⟨_, o1, o2⟩ := stamp_any.1 o; obtain ⟨o, o3, rfl⟩ := mem_map.1 o1
      exact l2 _ (O.seen hk (a.wi.ch _ m) o o3 o2) (by have := old f' g1 g2; unfold Link.nm at this; rwa [g3, show L.unaid q.aid = y.1 from f2] at this)
  · exfalso; have a2 := up_inj Λ (a0.trans q4.symm); have sm := O.same u0 q3 a2; obtain ⟨t, ht⟩ := a.under Λ m e1 (a.len Λ lt m t ▸ e2) l3
    have vd := void_up (Λ.P.lives q.plan) q5 ((keptOf L S g k.1 (c.drop n)).take t.length); rw [show e.drop N.fin = (c.drop n).drop t.length by rw [← ht]; simp, ← kept_drop t.length, take_append_drop] at vd
    have al := sm.2 _ t2; simp only [View.void, Bool.or_eq_true, Bool.and_eq_true, any_eq_true, decide_eq_true_eq, contains_iff_mem, Bool.not_eq_true'] at vd
    have ln : (viewOf (S := (L.env g).sys) k.1 (keptOf L S g k.1 (c.drop n))).chain.length = c.length - n := by rw [viewOf_eq]; simp only [length_map]; rw [kept_length, length_drop]
    rw [ln] at vd; rcases vd with (((⟨x, x1, x2, x3⟩ | ⟨x, x1, x2⟩) | ⟨x, x1, -⟩) | o) | o
    · exact O.dead q1 (a.wi.ch _ mn) ((bo _ mn).cfg (congrArg (·.2) q2)) x x1 x2 (HushGames.sub_mem l6 (mem_map_of_mem (sm.1.symm.subset x3)))
    · rw [viewOf_eq] at x1; obtain ⟨_, o1, o2⟩ := mem_stamp.1 ⟨x.2, x1⟩; obtain ⟨o, o3, rfl⟩ := mem_map.1 o1
      exact l2 _ (HushGames.mined_sfx (drop_suffix ..) (O.seen q1 (a.wi.ch _ mn) o o3 o2)) (by rw [Option.some.inj x2, q4]; exact kn)
    · rw [viewOf_eq] at x1; obtain ⟨_, -, o⟩ := mem_stamp.1 ⟨x.2, x1⟩; cases o
    · have := al.1; omega
    · exact nomatch o.symm.trans al.2
end LedgerRules.ConsentProgram
