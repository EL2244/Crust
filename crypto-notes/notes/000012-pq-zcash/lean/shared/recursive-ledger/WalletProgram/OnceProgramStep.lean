import WalletProgram.OnceHostStep
import WalletProgram.OnceFrames
/-! ONCE: the program's step. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {A : Prop} (Λ : Laws L S U G) {w : World L.prog} {V V' : List E.I} {g : Cfg N} {e : HE L.prog} {h0 b b' : Host L g} {x co i hs sg c}
def Ar (w : World L.prog) (e : HE L.prog) (b : Host L g) (V : List E.I) : Prop := ∀ c : Ctx (L.env g), c.now = 1000 * w.now → ∀ p, Act b.s.sig (if slept c b.s then [] else V) p → ∃ a ∈ e.armed, a.1 = L.unaid p.2.1
variable (S U A) in
structure QO (w : World L.prog) (e : HE L.prog) (h0 : Host L g) (x : GIn L) (b : Host L g) (V : List E.I) : Prop where
  fa : (∀ f ∈ b.fs, FO S U f) ∧ ∀ k ∈ b.s.sig.kv, ∀ p ∈ b.s.sig.pl, FndA L S U k.1 p.2.2
  fs : b.s.sig.kv = none → ∀ f ∈ b.fs, ∀ q ∈ f.2.2.2.1, Old w e q.id
  pl : (∃ j y a c d ag hd, x = .act j (.pay y a c d) ag hd ∧ (∃ o ∈ b.out, ¬Dull o) ∧ ∃ p ∈ b.s.sig.pl, p.2.1 = L.aid j) ∧ (∀ k ∈ b.s.sig.kv, ∀ p ∈ b.s.sig.pl, Old w e p ∨ Nw A w e b b.out k p) ∨
    (∀ k ∈ b.s.sig.kv, ∀ p ∈ b.s.sig.pl, Old w e p) ∧ ∀ j y a c d ag hd, x = .act j (.pay y a c d) ag hd → b.s.sig.kv = h0.s.sig.kv ∧ (∀ o ∈ b.out, Dull o) ∧ b.s.sig.pl ⊆ h0.s.sig.pl ∧ (A → Ar w e b V) ∧ (Z b.s ∨ ag = false ∧ ∀ p ∈ b.s.sig.pl, p.2.1 ≠ L.aid j)
theorem Gen.low {o y} (z : Gen b V o y) (l : o.low) : Dull y := by cases z <;> first | assumption | exact l.elim
theorem Gen.shp {o y x l co q i} (z : Gen b V o y) (s : o.low ∨ o = .planned x l co q ∨ ∃ m r z, o = .press m i r z) : Dull y ∨ ∃ m j x, y = .ask m j (g.grp, .press i x) := by
  cases z
  case dull d => exact .inl d
  case press => rcases s with s | s | ⟨_, _, _, s⟩ <;> cases s; exact .inr ⟨_, _, _, rfl⟩
  all_goals rcases s with s | s | ⟨_, _, _, s⟩ <;> cases s
theorem wk_mem {c : Ctx E} {s : State E} {p} (h : p ∈ s.sig.pl) : ∃ q ∈ (wk c s).pend, q.id = p := mem_map.1 (show p ∈ (wk c s).sig.pl from (wk_pl (c := c) (s := s)).1.symm ▸ h)
theorem mem_wk {c : Ctx E} {s : State E} {q} (h : q ∈ (wk c s).pend) : q.id ∈ s.sig.pl := wk_pl.1 ▸ mem_map_of_mem h
include Λ
theorem Mic.is {j y ln lg v ag hd} (cx : Cx U G w e h0 (.act j (.pay y ln lg v) ag hd) co) (m : M S U G w e b V) (a : Al h0 (1000 * w.now) b (.act j (.pay y ln lg v) ag hd) i hs sg) (kv : b.s.sig.kv = h0.s.sig.kv)
    {k z} (t : k ∈ b.s.sig.kv) (sy : Says (LedgerRules.ConsentProgram.wk c b.s) i z) : Is L k.1 j y ln lg v.isSome z := by
  have wa := cx.act rfl
  have old (f) (s : f ∈ (LedgerRules.ConsentProgram.wk c b.s).pend) (r : f.aid = L.aid j) : ∃ x g a ch ins pl co, Is L k.1 j y ln lg v.isSome x ∧ (L.fn g).build a k.1 ch x ins pl co = some f.plan := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, o4, -⟩ := m.blt t (mem_wk s); cases aid_inj Λ cx o1 wa (o4.symm.trans r); cases o1.symm.trans wa; exact ⟨_, _, _, _, _, _, _, o2, o3⟩
  cases a with
  | word ck ac s =>
    cases (kv_mem ck).symm.trans (kv.symm.trans t); have i0 := Is.act ac
    rcases s with rfl | ⟨q', s1, s2, rfl⟩ <;> rcases sy with ⟨y0, e1, sy⟩ | ⟨z, s, e1, -, r⟩
    · cases e1; rcases sy with rfl | ⟨z, s, r, rfl⟩; exact i0
      obtain ⟨_, _, _, _, _, _, _, o2, o3⟩ := old z s (r.trans (Λ.P.aid i0).1); exact .same o2 i0 o3
    · cases e1
    · cases e1
    · have := m.inv.sig.fn _ (mem_wk s) _ (mem_map_of_mem s1) (by injection e1 with e1; injection e1 with _ e1; exact e1.symm)
      obtain ⟨_, _, _, _, _, _, _, o2, o3⟩ := old z s ((congrArg (·.2.1) this).trans s2); exact .redo o2 o3 r
  | _ => rcases sy with ⟨_, s, -⟩ | ⟨_, -, s, -⟩ <;> simp_all
theorem QO.mic (cx : Cx U G w e h0 x co) (pre : ∀ j y a c d ag hd, x = .act j (.pay y a c d) ag hd → (∃ l, e.armed = (j, none, ag, []) :: l) ∧ h0.s.sig.kv ≠ none ∧ ∀ k ∈ h0.s.sig.kv, ∀ d ∈ w.chains, HushGames.tipOf d = L.up k.2.1.tip → ∀ t ∈ mined d, w.asked j t = false)
    (m0 : Fun h0.s.sig.pl) (m : M S U G w e b V) (m' : M S U G w e b' V') (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (h : QO S U A w e h0 x b V) : QO S U A w e h0 x b' V' := by
  obtain ⟨-, sm, l, eo, gn, pr⟩ := μ.em; have fs : b'.fs = b.fs := sm.rest.1
  obtain ⟨⟨_, _, _, _, _, _, _, rfl, ⟨o, o1, o2⟩, p, p1, p2⟩, -⟩ | ⟨old, D⟩ := h.pl
  · cases a with
    | lost d => exact absurd (d o o1) o2
    | word _ _ _ d => exact d.elim (fun d => absurd (d o o1) o2) fun d => absurd p2 (d p p1)
    | doubt d => obtain ⟨q, u, rfl⟩ := mem_map.1 p1; exact absurd p2 (d q u)
    | feed _ d => simp at d
    | plain d => exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
  cases z : b.s.sig.kv with
  | none =>
    suffices ∀ k ∈ b'.s.sig.kv, ∀ p ∈ b'.s.sig.pl, FndA L S U k.1 p.2.2 ∧ Old w e p from ⟨⟨fs ▸ h.fa.1, fun k u p t => (this k u p t).1⟩, fun _ => fs ▸ h.fs z, .inr ⟨fun k u p t => (this k u p t).2, fun _ _ _ _ _ _ _ t =>
      absurd ((D _ _ _ _ _ _ _ t).1.symm.trans z) (pre _ _ _ _ _ _ _ t).2.1⟩⟩
    rw [μ.sig]; intro k u; obtain ⟨k0, t, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨-, q, -, -, hk⟩ := μ.st.boot (kv_none.1 (μ.kv.trans z)) k0 t; rw [show (wk c b.s).load = _ from (congrArg Sig.load μ.wk.1).trans (m.nil (kv_none.1 z)).2.2] at q
    have pl : (step c b.s i).1.sig.pl = (((L.load g b.fs k0.k).map (·.2.1)).getD []).map (·.id) := by simp only [State.sig, q, shut_id]
    rw [pl]; cases y : L.load g b.fs k0.k with
    | none => exact nofun
    | some d =>
      obtain ⟨-, f, f1, f2, f3, -⟩ := load_ok Λ m.fs (cx.ci.sfx _ cx.ci.best [] nil_suffix) hk d y; simp only [Option.map_some, Option.getD_some, f3]
      intro s u; obtain ⟨s, u', rfl⟩ := mem_map.1 u; exact ⟨f2 ▸ h.fa.1 f f1 s u', h.fs z f f1 s u'⟩
  | some k0 =>
  have nn : (wk c b.s).core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans (μ.kv.trans z)
  obtain ⟨k, u, ek, mv⟩ := μ.key a.no.1 k0 z
  have nw (s) (t : s ∈ b'.s.sig.pl) := (μ.st.news nn s (μ.sig ▸ t)).imp_left (wk_pl.1 ▸ ·)
  have one {p : _ → Prop} (t : p k) : ∀ y ∈ b'.s.sig.kv, p y := fun _ v => by cases u.symm.trans v; exact t
  obtain ⟨_, lo, sb, lw⟩ := step_beat (c := c) (s := b.s) (i := i); have so := congrArg (·.2) sb; dsimp only at so; clear sb
  have sk {j y ag hd} (t : x = .act j y ag hd) : k = k0 ∧ b.s.sig.pl ⊆ b'.s.sig.pl := ⟨(mv.resolve_right fun s => a.chain s.1 _ _ _ _ t).1, fun p s => by
    obtain ⟨q, s', rfl⟩ := wk_mem (c := c) s; exact μ.sig ▸ (μ.st.keeps nn q s').resolve_right fun s => a.chain s.1 _ _ _ _ t⟩
  by_cases np : ∀ s ∈ b'.s.sig.pl, s ∈ b.s.sig.pl
  · refine ⟨⟨fs ▸ h.fa.1, one fun p t => ek ▸ h.fa.2 _ z p (np p t)⟩, fun t => (nomatch t.symm.trans u), ?_⟩
    have od : ∀ k ∈ b'.s.sig.kv, ∀ p ∈ b'.s.sig.pl, Old w e p := fun _ _ p t => old _ z p (np p t)
    refine Classical.or_iff_not_imp_left.2 fun nP => ⟨od, ?_⟩; rintro j y a1 a2 a3 ag hd rfl; obtain ⟨d1, d2, d3, d4, d5⟩ := D _ _ _ _ _ _ _ rfl; obtain ⟨rfl, up⟩ := sk rfl
    obtain ⟨⟨_, ar⟩, -⟩ := pre _ _ _ _ _ _ _ rfl
    have ai {x} (t : Says (wk c b.s) i x) := (Λ.P.aid (Mic.is Λ cx m a d1 z t)).1
    have pq {x l co} {q : E.Q} (t : .planned x l co q ∈ (step c b.s i).2) : q.aid = L.aid j := by
      obtain ⟨-, sy, -, k1, op, pl⟩ := (μ.st.outs _ t).resolve_left id; exact (plan_spec (TU_truth Λ) op.1 pl).choose_spec.2.2.1.trans (ai sy)
    refine ⟨u.trans (z.symm.trans d1), fun o t => Classical.byContradiction fun n => nP ⟨⟨_, _, _, _, _, _, _, rfl, ⟨o, t, n⟩, ?_⟩, fun k s p t => .inl (od k s p t)⟩, fun p t => d3 (np p t), fun hA c' cn p ac => ?_, ?_⟩
    · obtain ⟨r, r1, r2⟩ := gn o ((mem_append.1 (eo ▸ t)).resolve_left fun t => n (d2 o t)); have r3 := r1; rw [so] at r1; have r1 := (mem_append.1 r1).resolve_right fun t => n (r2.low (lw r t))
      have dl {u} (s : (∃ x, u = User.lost x) ∨ (∃ x, u = .drop x) ∨ ∃ j, u = .go .doubt j) (t : i = .user u) : False := by subst t; rcases dull s r r1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact n (r2.low trivial)
      have a' := a; cases a' with
      | lost => exact (dl (.inl ⟨_, rfl⟩) rfl).elim
      | doubt => exact (dl (.inr (.inr ⟨_, rfl⟩)) rfl).elim
      | feed _ d => simp at d
      | plain d => exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
      | word _ _ s =>
        rcases word_outO (c := c) (s := wk c b.s) (s.imp (⟨_, ·⟩) fun ⟨_, _, _, t⟩ => ⟨_, t⟩) with (v | ⟨_, _, _, q, v, v'⟩) | ⟨-, _, q, v, rfl, v'⟩
        · exact absurd (r2.low (v r r1)) n
        · have v := so ▸ mem_append_left lo v
          rcases μ.st.word with ⟨s1, -⟩ | ⟨-, s1⟩ | ⟨q', -, ⟨s1, s2⟩ | ⟨_, _, s1⟩, s3, -⟩
          · simpa using congrArg length (s1.symm.trans ((μ.st.outs _ v).resolve_left id).2.2.1)
          · exact nomatch s1.symm.trans ((μ.st.outs _ v).resolve_left id).2.2.1
          · rcases s2 with (s2 | s2) | ⟨_, s2, s4⟩; (cases s2; simp at s); (cases s2; simp at s)
            exact ⟨_, μ.sig ▸ s3, s4.trans (ai (.inl ⟨_, s2, .inl rfl⟩))⟩
          · exact ⟨_, μ.sig ▸ s3, pq s1⟩
        · exact ⟨_, up (mem_wk v), v'.trans (ai (.inl ⟨_, rfl, .inl rfl⟩))⟩
    · rw [if_neg (by unfold slept; rw [μ.seen, cn]; omega), μ.sig] at ac
      have bk (t : Act (wk c b.s).sig (if slept c b.s then [] else V) p) := d4 hA c μ.now p (by unfold Act at t ⊢; rwa [wk_pl.1, wk_pl.2] at t)
      rcases μ.st.act (absurd · nn) ac with ⟨-, t, -⟩ | ⟨q, -, s3, s1, t | ⟨t, -⟩⟩; exact bk t; rotate_left; exact bk t
      have s4 : q.aid = L.aid j := by
        rcases s1 with ⟨-, (rfl | rfl) | ⟨_, s2, s4⟩⟩ | ⟨_, _, s1⟩; (cases a <;> simp_all); (cases a <;> simp_all); exact s4.trans (ai (.inl ⟨_, s2, .inl rfl⟩)); exact pq s1
      obtain ⟨hu, u1, u2, -⟩ := cx.u0; have t1 := d3 (np _ (μ.sig ▸ ac.1)); have t2 := d3 (np _ (μ.sig ▸ s3)); have t3 := m0 _ t1 _ t2
      rw [← u2] at t1 t2; obtain ⟨f, f1, rfl⟩ := mem_map.1 t1; obtain ⟨f', f2, f3⟩ := mem_map.1 t2; rw [← f3] at t t3
      rw [t3 ((Λ.P.rid (k := k.1) u1 u1 f f1 f' f2).1 t).1, f3]; exact ⟨_, ar ▸ mem_cons_self, (s4 ▸ Λ.C.aid (cx.ua _ _ (cx.act rfl))).symm⟩
    · by_cases s : ∃ j, i = .user (.go .doubt j)
      · obtain ⟨_, rfl⟩ := s; generalize hi : In.user _ = i at a; cases a with
        | doubt d => exact .inr ⟨rfl, fun p t => by obtain ⟨q, t', rfl⟩ := mem_map.1 (np p t); exact d q t'⟩
        | word _ _ s => cases hi; simp at s
        | plain d => exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
        | _ => cases hi
      · exact d5.imp (fun t => (t.step (not_exists.1 s)).of sm.misc) (.imp_right fun t p r => t p (np p r))
  simp only [Classical.not_forall] at np; obtain ⟨_, n1, n2⟩ := np; obtain ⟨y0, ins, q, t1, rfl, n, r, _, t3⟩ := (nw _ n1).resolve_left n2
  obtain ⟨j, y, ln, lg, v, ag, hd, rfl⟩ := μ.plan a t1; obtain ⟨d1, d2, -, d4, d5⟩ := D _ _ _ _ _ _ _ rfl; obtain ⟨rfl, up⟩ := sk rfl; obtain ⟨⟨_, ar⟩, -, pm⟩ := pre _ _ _ _ _ _ _ rfl
  obtain ⟨-, sy, -, k1, op, pl⟩ := (μ.st.outs _ t1).resolve_left id; cases op.2.1.symm.trans (μ.kv.trans z); have is := Mic.is Λ cx m a d1 z sy
  obtain ⟨M, tk, bd, ai, -, su⟩ := plan_spec (TU_truth Λ) op.1 pl; have ax := (Λ.P.aid is).1; have vw := (cache (Tk_truth (TU_truth Λ) _) op.1 tk).1; have hk := (m.key _ z).1
  have sh : ∀ o ∈ (step c b.s i).2, o.low ∨ o = .planned y0 ins c.co q ∨ ∃ m r z, o = .press m q.rid r z := by
    obtain ⟨u, rfl, s⟩ : ∃ u, i = .user u ∧ ((∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) := sy.elim (fun ⟨_, s, _⟩ => ⟨_, s, .inl ⟨_, rfl⟩⟩) fun ⟨_, _, s, _⟩ => ⟨_, s, .inr ⟨_, rfl⟩⟩
    rw [so] at t1 ⊢; have t1 := (mem_append.1 t1).resolve_right (lw _)
    rcases word_outO (c := c) (s := wk c b.s) s with (v | ⟨_, _, _, _, -, v⟩) | ⟨v, -⟩; exact (v _ t1).elim; rotate_left; exact absurd t1 (v _ _ _ _)
    rcases v _ t1 with s | s | ⟨_, _, _, s⟩ <;> cases s; exact fun o s => (mem_append.1 s).elim (v o) fun s => .inl (lw o s)
  have two (s) (t : s ∈ b'.s.sig.pl) : s ∈ b.s.sig.pl ∨ s = q.id := (nw s t).imp_right fun ⟨_, _, _, s1, s2, _⟩ => by rcases sh _ s1 with s | s | ⟨_, _, _, s⟩ <;> cases s; exact s2
  have nd : ∃ o ∈ b'.out, ¬Dull o := ⟨_, eo ▸ mem_append_right _ (pr _ _ _ q.id (μ.sig ▸ n1) t3), id⟩
  refine ⟨⟨fs ▸ h.fa.1, one fun p t => (two p t).elim (h.fa.2 _ z p) ?_⟩, fun t => (nomatch t.symm.trans u), .inl ⟨⟨_, _, _, _, _, _, _, rfl, nd, _, n1, ai.trans ax⟩, one fun p t => (two p t).imp (old _ z p) ?_⟩⟩ <;> rintro rfl
  · obtain ⟨l0, _, _, pk, rfl, -⟩ := pl; simp only [St.pick, Option.ite_none_right_eq_some, Option.some.injEq] at pk; obtain ⟨-, rfl⟩ := pk
    obtain ⟨M0, tk', rfl⟩ := Option.map_eq_some_iff.1 tk; obtain ⟨d, ch, -, rfl⟩ := TU_inv tk'; refine ⟨g, d, g, _, _, _, _, _, _, hk, ch, bd, by rw [map_map]; exact (pick_nd ..).1, fun n s => ?_⟩
    obtain ⟨o, s', rfl⟩ := mem_map.1 s; obtain ⟨y, e2, e3⟩ := ((held_spec ..).1 o (vw ▸ (pick_nd ..).2 o s')).1; unfold kept at e2; split at e2; rotate_left; exact ⟨y, e2, e3⟩
    obtain ⟨y', e4, _, e5⟩ := thin_mem e2; rw [e5, (Λ.C.thin ‹_› hk ch).1.scan] at e3; exact ⟨y', e4, e3⟩
  refine ⟨nd, fun o s => (mem_append.1 (eo ▸ s)).elim (fun s => .inl (d2 o s)) fun s => ?_, j, y, ln, lg, v, y0, c.a, ins, _, _, (j, none, ag, []), cx.act rfl, ai.trans ax, is, by rw [vw, viewOf_eq]; exact bd, by simp [ar], pm _ (d1 ▸ z), fun f f1 f2 f3 => ?_⟩
  · obtain ⟨r, r1, r2⟩ := gn o s; exact r2.shp (sh r r1)
  have f4 := (two _ f1).resolve_right f2; obtain ⟨f', f5, f6⟩ := wk_mem (c := c) f4; have e1 : f'.aid = f.aid := congrArg (·.2.1) f6; have e2 : f'.plan = f.plan := congrArg (·.2.2) f6
  have zs : Z b.s := d5.resolve_right fun t => f3.elim (fun s => t.2 _ f4 (s.trans (ai.trans ax))) fun s => nomatch t.1.symm.trans s.1
  obtain ⟨o, o1, o2⟩ := su zs.wk.no f' f5 (f3.imp (fun s => e1.trans (s.trans ai)) fun ⟨_, s1, s2, s3⟩ => by
    simp only [owed, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨.inl (Bool.eq_false_iff.2 fun t => ?_), fun y t => Decidable.or_iff_not_imp_left.2 fun s => s2 _ (up (mem_wk t)) (fun r => n2 (r ▸ mem_wk t)) ((Decidable.not_not.1 s).trans e1)⟩, .inl (e2 ▸ s3)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at t; have t1 : k1.v.due f' = true := by simp only [t]
    have t2 : f'.stop = false := by simp only [t]
    obtain ⟨_, t3⟩ := Option.isSome_iff_exists.1 (show (k1.armed.lookup ((L.env g).sys.rid f')).isSome = true by simp only [t])
    rcases s1 with s1 | ⟨hA, s1⟩; (simp only [View.due, View.void, e2] at t1 s1; exact nomatch s1.symm.trans t1)
    obtain ⟨r, r1, r2⟩ := d4 hA c μ.now f'.id ⟨mem_wk f5, (wk_pl (c := c)).2 ▸ mem_map.2 ⟨f', f5, Prod.ext rfl t2⟩, (inv (Tk_truth (TU_truth Λ) _) op.1).2 _ (look t3)⟩; exact s1 r r1 (e1 ▸ r2))
  exact ⟨_, e2 ▸ o2, (Λ.P.ins bd).1.symm.subset (mem_map_of_mem o1)⟩
theorem KO.step {h b : HushGames.Host L.prog} {x co} (j : J S U G w h.e V) (k : KO S U A w h.e []) (ar : A → Armd h.e V) (pre : Pre G w h x) (bk : Book G w h x b) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x; ∀ a c, KO S U A w { b.e with st := ⟨_, t⟩, got := a, gots := c } t.out := fun cx m => by
  have od {p} (o : Old w h.e p) : Old w b.e p := by unfold Old; rw [bk.e]; exact o
  obtain ⟨V', -, -, q⟩ := pstep Λ (Q := QO S U A w b.e _ x) cx m
    (fun t p q d => ⟨by rw [p, q]; exact k.fa, by rw [p, q]; exact fun n f u y s => od (k.fs n f u y s), .inr ⟨by rw [p]; exact fun y u z s => od ((k.pl y u z s).resolve_right fun ⟨⟨_, r, _⟩, _⟩ => nomatch r), by
      rintro i _ _ _ _ _ _ rfl; refine ⟨p ▸ rfl, d, p ▸ fun _ => id, fun hA c cn y ac => ?_, .inl (p ▸ k.sure)⟩; rw [p] at ac; split at ac; exact nomatch ac.2.2
      rename_i n; obtain ⟨r, r1, r2⟩ := ar hA (Nat.le_of_not_lt fun z => n (.inr (Nat.lt_of_lt_of_le z (cn ▸ Nat.mul_le_mul_left _ j.own.last)))) y ac; have s := j.m.seen; have := Λ.C.gap; rw [bk.armed]; dsimp only
      rw [if_neg fun z => n (.inr (show h.st.2.s.seen + E.gap < c.now by have : h.st.2.s.seen ≤ 1000 * h.last := s; omega))]
      by_cases z : r.1 = i; exact ⟨_, mem_cons_self, z ▸ r2⟩; exact ⟨r, mem_cons_of_mem _ (mem_filter.2 ⟨r1, by simpa using z⟩), r2⟩⟩⟩)
    fun m1 _ q a _ μ m2 => q.mic Λ cx (by
      rintro _ _ _ _ _ _ _ rfl; refine ⟨⟨_, bk.armed⟩, fun n => ?_, fun k0 u d d1 d2 => ?_⟩
      · obtain ⟨s, u⟩ := Option.isSome_iff_exists.1 pre.2.2.1; obtain ⟨k0, u, -⟩ := j.m.shown s u; exact nomatch n.symm.trans u
      · have := pre.2.2.2; rwa [tip_kv (s := h.st) u, ← d2, HushGames.chain_eq Λ.uq cx.wi.ch d1] at this) m.inv.sig.fn m1 m2 a μ
  exact fun _ _ => ⟨Z.host (by exact k.sure) (fun t => (Λ.P.aid (.act t)).1) x, q.fa, q.fs, q.pl.elim (·.2) fun t y u z s => .inl (t.1 y u z s)⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.KO.step
