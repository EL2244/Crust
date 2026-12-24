import WalletProgram.Plans
/-! Laws of plans and forms, for any files, oracles and advice. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits List
variable {cf : Conf}
theorem gd {b : Bool} {u} (h : (guard (b = true) : Option Unit) = some u) : b = true := by cases b; cases h; rfl
theorem lives_anti (p : Pl) (l) (h : p.lives cf (l + 1) = true) : p.lives cf l = true := by
  have m : cf.d.hi l = true → cf.d.hi (l + 1) = true := by unfold Dial.hi; cases cf.d.up <;> simp; omega
  unfold Pl.lives at *; cases a : p.plan <;> cases b : p.sec <;> simp only [a, b, Option.all_some, Option.all_none] at h ⊢ <;> grind
/-- Build reads the chain's length only, and no oracle but for the cc words -/
theorem build_blind {cc o o' k ch ch' x i pl co} (l : ch.length = ch'.length) (c : cf.d.ccs = [] ∨ ∀ d, cc d o = cc d o') : build cf cc o k ch x i pl co = build cf cc o' k ch' x i pl co := by
  have z (e : cf.d.ccs = []) (n b) : (cf.at n).cc b = false := congrArg (·.contains b) e
  rcases c with c | c; simp only [build, buildPlan, l, z c, Bool.false_eq_true, ite_false]; simp only [build, buildPlan, l, c]
theorem build_act {cc o k l x i pl co p} (h : buildPlan cf cc o k l x i pl co = some p) : p.act = x ∧ p.y = l + 1 ∧ i ≠ [] ∧ (∀ n ∈ i, x.mine cf n = true) ∧ ∃ a, k[x.acct]? = some a ∧
    ((x.kind = .lane ∧ p.plan = none ∧ ∃ f, f ≤ x.cap ∧ (x.fee ≠ 0 → f = x.fee) ∧ Lane.vO x.outs + f ≤ Lane.vE p.ents ∧
        p.sec = some (draftL cf a x p.ents (l + 1) (l + 41) (Lane.vE p.ents - Lane.vO x.outs - f) co)) ∨
     x.kind ≠ .lane ∧ ∃ b y ys, ask cf a l x i pl co = some b ∧ p.sec = b.sec ∧ p.quo = b.quo ∧ p.cap = b.r.cap.toNat ∧ p.ev = ys.flatMap (b.V.s.putY cf.d.o) ∧ let d := cf.at l
        (DefaultFormat.build d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os = some (y, ys) ∨ d.sp < a.t ∧ DefaultFormat.buildW d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os a.t d.sp (tight d.sp (sfn (b.quo.getD []))) = some (y, ys)) ∧
        ∃ w, (d.cc d.P.branch = false → w = []) ∧ p.plan = some (y.withMemo (y.q.hd.memo ++ w)) ∧ b.shows cf a l x (y.withMemo (y.q.hd.memo ++ w)).q.hd ys = true) := by
  simp only [buildPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨a, ha, _, g, h⟩ := h; have g := gd g
  simp only [Bool.and_eq_true, all_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff] at g
  split at h <;> rename_i z
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, e, rfl⟩ := h; have e := gd e; have z := beq_iff_eq.1 z
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at e
    exact ⟨rfl, rfl, g.1.1, g.1.2, a, ha, .inl ⟨z, rfl, _, e.1.1.2, e.1.1.1.1.1.2.resolve_left, by have := e.1.1.1.1.1.1; dsimp only; generalize ite (x.fee = 0) _ _ = f; split <;> omega, rfl⟩⟩
  · simp only [Option.bind_eq_some_iff] at h; obtain ⟨b, hb, h⟩ := h
    split at h <;> rename_i q <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;> obtain ⟨⟨y, ys⟩, e, _, w, rfl⟩ := h <;>
      refine ⟨rfl, rfl, g.1.1, g.1.2, a, ha, .inr ⟨by simpa using z, b, y, ys, hb, rfl, rfl, rfl, rfl, ?_, _, fun c => if_neg (by simp [c]), rfl, gd w⟩⟩
    · exact .inr ⟨by simp at q; exact q.2, e⟩
    · exact .inl e
/-- the request is the act: payees read by getPub with her values, cap under hers, value balance, the section's digest under the coins -/
theorem ask_spec {a l x i pl co b} (h : ask cf a l x i pl co = some b) : b.r.to.map (·.2.1) = x.to.map (.ofNat ·.2.1) ∧ (∃ c ≤ x.cap, b.r.cap = .ofNat c) ∧
    b.r.pub = (if x.coins then - (x.amt : Int) else Lane.vO x.outs) ∧ b.r.lane = (b.sec.map dig).getD .z ∧ b.r.ext.till = (x.span cf l).1 ∧
    (∀ s ∈ b.sec, ∃ es e c, s = draftL cf a x es (l + 1) e c co) ∧ (b.sec = none → Lane.vO x.outs = 0) ∧ b.os = x.own.map .ofNat := by
  simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨to, e, _, -, rfl⟩ := h
  refine ⟨?_, ⟨_, Nat.min_le_left .., rfl⟩, by dsimp only; split <;> rfl, rfl, rfl, fun s m => ?_, fun m => ?_, rfl⟩
  · dsimp only; rw [map_map]; generalize x.to = u at e; generalize (Vs.s _).t = t; induction u generalizing to with
    | nil => cases e; rfl
    | cons c u ih => simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at e
                     obtain ⟨_, ⟨_, -, rfl⟩, _, e, rfl⟩ := e; exact congrArg _ (ih _ e)
  · dsimp only at m; split at m <;> cases m; exact ⟨_, _, _, rfl⟩
  · dsimp only at m; split at m; simp_all; cases m
/-- lane outputs: hers, then own change -/
theorem draft_outs (a x es y e c co) : let s := draftL cf a x es y e c co; s.vin = Lane.vE es ∧ s.exp = e ∧ ∃ r, s.outs = x.outs ++ r ∧ Lane.vO r = c ∧ ∀ q ∈ r, (a.lane cf.d).own FixedLane.prim q = true := by
  refine ⟨rfl, rfl, _, rfl, ?_⟩; split <;> simp_all [Lane.vO, TransparentLane.View.addr, TransparentLane.View.own]
theorem build_sane {cc o k ch x i pl co p} (h : build cf cc o k ch x i pl co = some p) : buildPlan cf cc o k ch.length x i pl co = some p ∧ (p.ins cf).Perm (i.map (·.id cf.d)) ∧
    (p.till ≠ 0 ∧ p.till ≤ x.late ∨ ∃ e < x.last, ∀ l, p.lives cf l = true → l ≤ cf.d.hs.exp e) := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h; have a := (Option.filter_eq_some_iff.1 a).1; simp only [Pl.sane, Bool.and_eq_true, Bool.or_eq_true, isPerm_iff, (build_act a).1] at b
  refine ⟨a, b.1.1, b.1.2.imp (by simp) fun c => ?_⟩; obtain ⟨y, u, v⟩ := (Option.any_eq_true _ _).1 c
  exact ⟨_, of_decide_eq_true v, fun l w => by simp only [Pl.lives, u, Bool.and_eq_true, Option.all_some] at w; exact of_decide_eq_true w.1.2⟩
theorem build_firm {cc o k ch x i pl co p} (h : build cf cc o k ch x i pl co = some p) : p.firm cf k = true ∧ p.says cf k = true ∧ p.plan.all (ownHd cf k ·.q.hd) = true :=
  (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).2).imp_right Bool.and_eq_true_iff.1
theorem redo_spec {p : Pl} {f x} (h : p.redo cf f = some x) : p.plan = none ∧ x = { p.act with fee := f, only := p.ins cf, again := true } := by
  unfold Pl.redo at h; split at h <;> simp_all
theorem retry_bump {p : Pl} {fee cs l s a y} (h : p.retry cf fee cs l s a = .bump y) : WalletRules.retry cf.m p.u p.cap fee cs l s (p.last cf a) = .bump y := by
  unfold Pl.retry at h; split at h <;> cases h; assumption
theorem pth {c : Bool} {f : Option (Path W Bool)} {p u : Pos W U Bool} (h : (if c then f.map ({ p with path := · }) else some p) = some u) : ∃ t, u = { p with path := t } := by
  split at h
  · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨t, rfl⟩
  · cases h; exact ⟨_, rfl⟩
theorem with_blind {o : Ops W} {P Hs} {an an' : Anc W} {find hist live find' hist' nk p fee x x'} (n : an.n = an'.n) (w : an.word o P = an'.word o P)
    (a : proveWith o P Hs an find hist live nk p [] fee = some x) (b : proveWith o P Hs an' find' hist' live nk p [] fee = some x') : x.1 = x'.1 := by
  have mm {α β γ : Type} {f g : α → Option β} (r : β → γ) (h : ∀ a x y, f a = some x → g a = some y → r x = r y) :
      ∀ {l : List α} {u v}, l.mapM f = some u → l.mapM g = some v → u.map r = v.map r := by
    intro l; induction l with
    | nil => intro u v a b; cases a; cases b; rfl
    | cons c l ih =>
      intro u v a b; simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a b
      obtain ⟨x, a1, _, a2, rfl⟩ := a; obtain ⟨y, b1, _, b2, rfl⟩ := b; rw [map_cons, map_cons, h _ _ _ a1 b1, ih a2 b2]
  simp only [proveWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a b
  obtain ⟨ws, hw, _, -, _, -, rfl⟩ := a; obtain ⟨ws', hw', _, -, _, -, rfl⟩ := b
  have e := mm (fun w : VWit W U Bool × SWit W U Bool => w.1.pos.map fun y => (y.g0 (val o) P Hs w.1.rho w.1.e, y.g1 (val o) P Hs w.1.rho w.1.e)) ?_ hw hw'
  · simp only [Plan.body, flatMap_def, e, n, w]
  · rintro ⟨⟨c, hx, lk, pv⟩, i⟩ u v a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a b
    obtain ⟨q, a, _, _, rfl⟩ := a; obtain ⟨q', b, _, _, rfl⟩ := b
    rw [← n] at b ⊢; refine mm _ ?_ a b
    rintro ⟨bl, j⟩ u v a b
    obtain ⟨_, rfl⟩ := pth a; obtain ⟨_, rfl⟩ := pth b; rfl
theorem prove_inv {hy o k ch p sg fee an f} (h : prove cf hy o k ch p sg fee an = some f) : ∃ a, k[p.act.acct]? = some a ∧ p.sec.mapM (signedL cf a p sg) = some f.sec ∧
    (p.plan = none ∧ f.pack = none ∨ ∃ y w A fi hi, p.plan = some y ∧ f.pack = some w ∧ A.n = an ∧ let e := cf.of y
      f.anc = A.word e.o e.P ∧ proveWith e.o e.P e.hs A fi hi (fun _ => true) (fun j => (a.pk e j).nk) y [] fee = some w) := by
  replace h := (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).1; simp only [proveRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨a, u, s, v, h⟩ := h; refine ⟨a, u, ?_⟩
  split at h <;> rename_i z <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  · obtain ⟨_, -, _, -, rfl⟩ := h; exact ⟨v, .inl ⟨z, rfl⟩⟩
  · obtain ⟨g, a, w, b, rfl⟩ := h; exact ⟨v, .inr ⟨_, w, _, _, _, z, rfl, beq_iff_eq.1 (Option.filter_eq_some_iff.1 a).2, rfl, b⟩⟩
/-- any history source, any chain: one file, fee, length and anchor word give one public form -/
theorem prove_blind {hy hy' o o' k ch ch' p sg fee an f f'} (h : prove cf hy o k ch p sg fee an = some f) (h' : prove cf hy' o' k ch' p sg fee an = some f') (e : f.anc = f'.anc) :
    f.pack.map (·.1) = f'.pack.map (·.1) ∧ f.sec = f'.sec ∧ ∀ w, isF w f = isF w f' := by
  obtain ⟨a, u, s, x⟩ := prove_inv h; obtain ⟨a', u', s', x'⟩ := prove_inv h'; cases u.symm.trans u'; have s := Option.some.inj (s.symm.trans s')
  rcases x with ⟨z, k⟩ | ⟨y, w, A, _, _, z, k, n, c, g⟩ <;> rcases x' with ⟨z', k'⟩ | ⟨y', w', A', _, _, z', k', n', c', g'⟩ <;> cases z.symm.trans z'
  · exact ⟨by rw [k, k'], s, fun w => by cases w <;> simp only [isF, k, k', s]⟩
  · have := with_blind (n.trans n'.symm) (c.symm.trans (e.trans c')) g g'
    exact ⟨by rw [k, k']; exact congrArg some this, s, fun w => by cases w <;> simp only [isF, k, k', Fm.wire, s, this]⟩
/-- a section leaves with the signed digest, the planned coins and outputs -/
theorem signed_spec {a p sg x y} (h : signedL cf a p sg x = some y) : dig y = dig x ∧ y.ins.map (·.id) = x.ins.map (·.id) ∧ y.outs = x.outs ∧ y.exp = x.exp ∧ ∀ q ∈ p.plan, q.q.hd.lane = dig y := by
  obtain ⟨e, g⟩ := Option.filter_eq_some_iff.1 h; simp only [Bool.and_eq_true, beq_iff_eq] at g
  refine ⟨congrArg (·.1) g.1.1.1, g.1.1.2, by cases e; rfl, by cases e; rfl, fun q m => ?_⟩; have := g.1.2; rw [m] at this; simpa using this
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.build_act
#print axioms WalletNet.PlanLaws.ask_spec
#print axioms WalletNet.PlanLaws.build_sane
#print axioms WalletNet.PlanLaws.prove_blind
