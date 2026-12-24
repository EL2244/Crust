import PrunedLedger.TermPlayEvaluated
/-! `simulation_bound` for the ledger. -/
namespace PrunedLedger
open Hide
variable {P : Params} {S : Scheme Nat} {U : Nat} {ω : K Tag Nat → Nat} {H H' : Hash Nat}

theorem climbCalls_eq {t} : ∀ {π x}, Agree H H' (climbCalls H t x π) → climbCalls H' t x π = climbCalls H t x π
  | [], _, _ => rfl
  | s :: π, x, h => by
    have h := ag_cons.1 h; simp only [climbCalls, h.1, climbCalls_eq h.2]
theorem Full.calls_eq {N : Full Nat} {fs} (h : Agree H H' (N.calls H fs)) : N.calls H' fs = N.calls H fs := by
  have l := Full.loc h
  have t : (N.note H).tri H' = (N.note H).tri H := by have := l.tri; rwa [Full.tri, l.note] at this
  simp only [Full.calls, l.note, l.mk', (ag_cons.1 h).1, Note.calls, t]
theorem Wit.calls_eq {x : Inst} {w : Wit} (h : Agree H H' (w.calls P H x)) : w.calls P H' x = w.calls P H x := by
  have l := Wit.loc h
  simp only [Wit.calls, List.cons_append, ag_cons, ag_append, ag_flat, List.nil_append] at h
  obtain ⟨an, rk, ac, ⟨⟨⟨⟨pr, op⟩, rh⟩, la⟩, as⟩, sp⟩ := h
  have ba : w.bArgs P H' x.last.isSome = w.bArgs P H x.last.isSome := by
    unfold Cell.bArgs; congr 1
    · exact List.map_congr_left fun a ha => by
        have := Act.loc (as a ha); rw [this.1, this.2.1, this.2.2.1]
    · cases hl : x.last with
      | none => rfl
      | some l => rw [hl] at la; exact (ag_cons.1 la).1
  have op' : w.opening P H' (x.first.getD 0) x.last.isSome = w.opening P H (x.first.getD 0) x.last.isSome := by
    unfold Cell.opening Cell.rk; rw [ba, ac, rk]
  have a1 : w.acts.flatMap (·.calls H' w.ρ [x.e, x.e + 1]) = w.acts.flatMap (·.calls H w.ρ [x.e, x.e + 1]) :=
    List.flatMap_congr fun a ha => by
      have := as a ha
      cases a with
      | spend N θ => have h := ag_cons.1 this; simp only [Act.calls, Full.calls_eq h.2, (Full.loc h.2).cm]
      | out ak v θ κ s => simp only [Act.calls, ag_cons] at this; simp only [Act.calls, this.1, Tri.loc this.2.2]
  have a2 : w.spends.flatMap (fun s => s.2.calls P H' s.1) = w.spends.flatMap fun s => s.2.calls P H s.1 :=
    List.flatMap_congr fun s hs => by
      have i := l.ins s.1 (List.of_mem_zip hs).1
      have := sp s hs
      simp only [Evid.calls, ag_append, ag_flat, ag_cons] at this
      simp only [Evid.calls, i.cm, i.mk', climbCalls_eq this.1]; congr 1
      exact List.flatMap_congr fun r hr => by rw [(this.2 r hr).2.1, climbCalls_eq (this.2 r hr).2.2]
  simp only [Wit.calls, ba, op', Opening.calls, (Opening.loc pr).1, (Opening.loc op).1, a1, a2]
theorem SWit.calls_eq {s : SWit Nat} {tx} (h : Agree H H' (s.calls H tx)) : s.calls H' tx = s.calls H tx := by
  simp only [SWit.calls, ag_append, ag_cons] at h
  have := rk_loc h.1
  simp only [SWit.calls, this.2, rkCalls]; rw [rkArgs, List.map_congr_left this.1]; rfl
theorem addV_eq {D} (h : Agree H H' D) (B : Box) (x w) : B.addV P H' x w D = B.addV P H x w D := by
  have key : ∀ {H H'}, Agree H H' D → ((.pub, [x.id]) :: w.calls P H x ⊆ D ∧ V P H x w) →
      ((.pub, [x.id]) :: w.calls P H' x ⊆ D ∧ V P H' x w) := fun h g => by
    have a := ag_cons.1 (fun c hc => h c (g.1 hc))
    rw [Wit.calls_eq a.2, (Wit.loc a.2).v a.1]; exact g
  exact if_congr (or_congr ⟨key fun c hc => (h c hc).symm, key h⟩ (forall₂_congr fun y _ =>
    exists_congr fun c => and_congr_right fun hc => by rw [Call.val, Call.val, h c hc])) rfl rfl
theorem addS_eq {D} (h : Agree H H' D) (B : Box) (x s) : B.addS P S H' x s D = B.addS P S H x s D := by
  have key : ∀ {H H'}, Agree H H' D → (s.calls H x.2.2 ⊆ D ∧ Sj P H S x.1 x.2.1 x.2.2 s) →
      (s.calls H' x.2.2 ⊆ D ∧ Sj P H' S x.1 x.2.1 x.2.2 s) := fun h g => by
    have a : Agree _ _ _ := fun c hc => h c (g.1 hc)
    rw [SWit.calls_eq a, (SWit.loc a).2]; exact g
  exact if_congr ⟨key fun c hc => (h c hc).symm, key h⟩ rfl rfl

local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
def HOk (P : Params) (S : Scheme Nat) (ω : K Tag Nat → Nat) (h : Hon U T) : Prop := ∀ e ∈ h.plans, EOk P S ω e
variable {h : Hon U T}
theorem ev_get (h : Hon U T) (p : Nat) : (h.ev ω).plans[p]? = h.plans[p]?.map (Entry.ev ω) := by simp [Hon.ev]
theorem HOk.note (ok : HOk P S ω h) (N : NoteName) : (N.get P ET h).map (Tm.ev ω) = N.get P ER (h.ev ω) := by
  cases N with
  | plain => rfl
  | out p i =>
    simp only [NoteName.get, ev_get]
    cases e : h.plans[p]? with
    | none => rfl
    | some x => simp only [Option.bind_some, Option.map_some, ← (ok x (List.mem_of_getElem? e)).out]; cases x.out ET i <;> rfl
  | change p fee =>
    simp only [NoteName.get, ev_get]
    cases e : h.plans[p]? with
    | none => rfl
    | some x => exact (ok x (List.mem_of_getElem? e)).change fee
theorem payee_ev (x : Payee U) : (x.get ET).ev ω = x.get ER := by
  cases x with
  | word => rfl
  | addr a k => simp only [Payee.get, ← K_map]; exact (homω.pk _).trans (by rw [show (ET).H = Tm.h from rfl, homω.full]; rfl)
theorem HOk.ask (ok : HOk P S ω h) (q : Ask U) : (q.get P ET h).map (Tm.ev ω) = q.get P ER (h.ev ω) := by
  simp only [Ask.get, Req.map, List.map_map, Function.comp_def, ok.note, payee_ev]
theorem HOk.shows (ok : HOk P S ω h) (m : Move U) : m.shows P ER (h.ev ω) =
    (m.shows P ET h).map (fun x => (x.1.map (Tm.ev ω), x.2.map (Entry.ev ω))) ∧
    ∀ l e, m.shows P ET h = some (l, some e) → EOk P S ω e := by
  have c : ∀ e : Entry U T, (e.ev ω).q.c P = e.q.c P := fun e => Req.c_map _
  cases m with
  | address a k => simp [Move.shows, payee_ev]
  | opn N => simp [Move.shows, ← ok.note, Note.map, homω.n]
  | list a k N f =>
    simp [Move.shows, ← ok.note, homω.n, ← K_map, show (ET).H = Tm.h from rfl, homω.nf, homω.full]; rfl
  | corrupt a =>
    simp only [Move.shows]
    by_cases g : a ∈ h.chosen
    · rw [if_pos g, if_pos (show a ∈ (h.ev ω).chosen from g)]; simp
    · rw [if_neg g, if_neg (show a ∉ (h.ev ω).chosen from g)]; exact ⟨rfl, by simp⟩
  | job p j =>
    simp only [Move.shows, ev_get]
    cases e : h.plans[p]? with
    | none => simp
    | some x => have := ok x (List.mem_of_getElem? e); by_cases g : j < x.q.c P <;> simp [c, g, this.job]
  | jobS p j =>
    simp only [Move.shows, ev_get]
    cases e : h.plans[p]? with
    | none => simp
    | some x => have := ok x (List.mem_of_getElem? e); by_cases g : j < x.q.c P <;> simp [c, g, this.jobS, this]
  | steal p =>
    simp only [Move.shows, ev_get]
    cases e : h.plans[p]? with
    | none => simp
    | some x =>
      have := ok x (List.mem_of_getElem? e)
      have g' : (x.ev ω).a ∈ (h.ev ω).corrupt ↔ x.a ∈ h.corrupt := Iff.rfl
      by_cases g : x.a ∈ h.corrupt <;> simp [g, g', this.steal, this]
  | _ => simp [Move.shows]
theorem den_shows (ok : HOk P S ω h) (B : Box) (m : Move U) : ∃ r : Reply × Hon U T × Box, Den ω
    (match m.shows P ET h with
    | none => pure (.refuse, h, B)
    | some (l, e) => do
      let l ← each shw l
      let sg ← each (fun e : Entry U T => do return S.sign ((rsOf ω U).getD e.a 0) (← shw ((e.plan P ET).run.msg .h))) e.toList
      return (.words (l ++ sg), m.after h, B)) r ∧ HOk P S ω r.2.1 ∧
    (match m.shows P ER (h.ev ω) with
    | none => (.refuse, h.ev ω, B)
    | some (l, e) => (.words (l ++ (e.map (·.sig P S ER)).toList), m.after (h.ev ω), B)) = (r.1, r.2.1.ev ω, r.2.2) := by
  obtain ⟨a, b⟩ := ok.shows m
  rw [a]
  cases e : m.shows P ET h with
  | none => exact ⟨_, .pure rfl, ok, rfl⟩
  | some x =>
    obtain ⟨l, x⟩ := x
    refine ⟨(.words (l.map (Tm.ev ω) ++ x.toList.map fun e => (e.ev ω).sig P S ER), m.after h, B),
      Den.bind (Den.each _ _ fun x _ => .shw x) (Den.bind (Den.each (fun e : Entry U T => (e.ev ω).sig P S ER) _ fun y hy =>
      Den.bind (Den.shw _) (.pure ?_)) (.pure rfl)), by cases m <;> exact ok, ?_⟩
    · have : x = some y := by simpa using hy
      rw [(b l y (this ▸ e)).msg, rs_get]; rfl
    · cases x <;> cases m <;> rfl

theorem decT_coin (K q z mask ord r i) : decT mask ord (coin Tm.h K q z r i) =
    if 8 * i + r = 7 then mask else ord.getD ((8 * i + r) / 8) 0 := by
  simp only [coin, coinArgs, decT, List.getLast?_concat]
theorem Den.proveT (hP : P.Ok) {e : Entry U T} (ok : EOk P S ω e) {ch} (hc : RulesM P ch) (ℓ fee) :
    Den ω (proveT P ET e ch ℓ fee) (prove P (ER).H ((ER).K e.a) ((e.ev ω).plan P ER) ((e.ev ω).sig P S ER) ch ℓ fee).isSome :=
  (Den.each _ _ fun _ _ => .acceptT _ _ _ _).bind ((Den.each _ _ fun _ _ => Den.each _ _ fun _ _ => .evidT _ _).bind (.pure (by
    rw [Bool.eq_iff_iff]
    simp only [prove, Option.isSome_ite, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp_apply, id,
      List.forall_mem_map, List.map_map]
    refine and_congr_right fun hl => and_congr ?_ ?_
    · simp only [K_map, Entry.plan, plan, Entry.ev, Req.map, List.forall_mem_map]; rfl
    · have := build_iff (z := e.z.ev ω) (dec := id) (memo := e.q.text) (sig := (e.ev ω).sig P S ER) (fee := fee) hP (hc.take ℓ) ok.2
      refine Iff.trans ?_ this.symm
      have c := ok.cells
      simp only [Entry.plan, Entry.ev] at c
      erw [← c]
      simp only [List.forall_mem_map, Cell.ins_map, List.map_map, List.length_take, Nat.min_eq_left hl, evidOk, Found]
      rfl)))

theorem Den.allEq : ∀ l l', Den ω (allEq l l') (decide (l.map (Tm.ev ω) = l'))
  | [], [] => .pure (by simp)
  | [], _ :: _ => .pure (by simp)
  | _ :: _, [] => .pure (by simp)
  | x :: l, v :: l' => (Den.eqT x (.w v)).bind (by
      by_cases e : x.ev ω = v
      · simpa [Tm.ev, e] using Den.allEq l l'
      · simpa [Tm.ev, e] using Den.pure rfl)
theorem EOk.terms {e : Entry U T} (ok : EOk P S ω e) (ep fee) :
    (e.terms P ET ep fee).map (Tm.ev ω) = (e.ev ω).terms P ER ep fee := by
  simp only [Entry.terms, ← ok.pairs, ← ok.change, List.map_append, List.map_flatMap, List.flatMap_map, List.map_cons,
    List.map_nil, show (ET).H = Tm.h from rfl, homω.cm, homω.tri]; rfl
theorem den_move (hP : P.Ok) (hS : S.Correct) (ok : HOk P S ω h) (B : Box) (m : Move U) :
    ∃ r, Den ω (moveT P S (rsOf ω U) h B m) r ∧ HOk P S ω r.2.1 ∧ moveR P S ER (h.ev ω) B m = (r.1, r.2.1.ev ω, r.2.2) := by
  cases m with
  | walk p Y =>
    refine ⟨_, Den.bind (a := decide (Terms P ER (h.ev ω) p Y)) ?_ (.pure rfl), ok, rfl⟩
    simp only [walkT, Terms, ev_get]
    cases he : h.plans[p]? with
    | none => exact .pure (by simp)
    | some e =>
      have w : (e.ev ω).q.w = e.q.w := rfl
      simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', w,
        ← (ok e (List.mem_of_getElem? he)).terms]
      split
      · exact (Den.allEq _ _).eq (by simp [*])
      · exact .pure (by simp [*])
  | credit a k N ch =>
    refine ⟨_, (Den.acceptT _ _ _ _).bind (.pure rfl), ok, ?_⟩
    simp only [moveR, K_map, ok.note]; rfl
  | plan a q z =>
    have al : z.Allowed (h.ev ω) a ↔ z.Allowed h a := by cases z <;> rfl
    have zz : (z.get ET).ev ω = z.get ER := by cases z <;> rfl
    by_cases g : z.Allowed h a ∧ (q.get P ER (h.ev ω)).Ok P (Hω ω) ((ER).K a)
    · refine ⟨_, (Den.okT _ _).bind (by
        rw [if_pos ⟨g.1, by rw [decide_eq_true_eq, K_map, ok.ask]; exact g.2⟩]
        exact (Den.dec _).bind ((Den.each _ _ fun _ _ => .dec _).bind (.pure rfl))), ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact ok e he
        · rw [List.mem_singleton.1 he]
          refine ⟨⟨fun i hi => ?_, ?_⟩, by rw [ok.ask]; exact g.2⟩
          · dsimp only at hi ⊢; rw [decT_coin, if_neg (by omega), ← homω.coin]; simp [hi]
          · dsimp only; rw [decT_coin, ← homω.coin]; rfl
      · simp only [moveR]; rw [if_pos ⟨al.2 g.1, g.2⟩]
        simp only [Hon.add, Hon.ev, List.map_append, List.map_cons, List.map_nil, Entry.ev, zz, ok.ask]
    · refine ⟨(.refuse, h, B), (Den.okT _ _).bind (by
        rw [if_neg fun x => g ⟨x.1, by have := x.2; rwa [decide_eq_true_eq, K_map, ok.ask] at this⟩]
        exact .pure rfl), ok, ?_⟩
      simp only [moveR]; rw [if_neg fun x => g ⟨al.1 x.1, x.2⟩]
  | release p ch ℓ fee =>
    simp only [moveR, moveT, ev_get]
    cases he : h.plans[p]? with
    | none => exact ⟨_, .pure rfl, ok, rfl⟩
    | some e =>
      have eo := ok e (List.mem_of_getElem? he)
      simp only [Option.map_some, Option.bind_some]
      by_cases hc : RulesM P ch
      · have d := Den.proveT hP eo hc ℓ fee
        rw [if_pos hc]
        cases hy : prove P (ER).H ((ER).K (e.ev ω).a) ((e.ev ω).plan P ER) ((e.ev ω).sig P S ER) ch ℓ fee with
        | none =>
          erw [hy] at d
          exact ⟨(.refuse, h, B), d.bind (by rw [if_neg (by simp)]; exact .pure rfl), ok, rfl⟩
        | some Y =>
          erw [hy] at d
          refine ⟨_, d.bind (by
            rw [if_pos ⟨hc, rfl⟩]
            exact (Den.each _ _ fun _ _ => .shw _).bind ((Den.each (fun p => (p.1.ev ω, p.2.ev ω)) _ fun _ _ =>
              (Den.shw _).bind ((Den.shw _).bind (.pure rfl))).bind ((Den.shw _).bind ((Den.shw _).bind
                ((Den.shw _).bind (.pure rfl)))))), ok, ?_⟩
          simp only [prove, Option.ite_none_right_eq_some, Option.some.injEq] at hy
          obtain ⟨⟨hl, _, hv⟩, hy⟩ := hy
          have hs : Y.WitS P (ER).H S := hy ▸ build_S hS rfl rfl
          rw [hy] at hv
          have c0 := Req.c_pos hP eo.2
          have f : Y.toForm = ⟨(e.eff P ET).map (Tm.ev ω), ℓ, ep P ℓ, (e.pairs P ET (ep P ℓ)).map fun p => (p.1.ev ω, p.2.ev ω),
              fee, (((e.change P ET fee).tri .h).cm .h).ev ω⟩ := by
            rw [homω.cm, homω.tri, eo.change, eo.pairs, eo.eff, ← hy]
            simp only [build, List.length_take, Nat.min_eq_left hl]
            have l : (e.ev ω).q.c P - 1 + 1 = (e.ev ω).q.c P := by change 0 < (e.ev ω).q.c P at c0; omega
            have l' : (e.ev ω).q.c P - 1 < (e.ev ω).q.c P := by omega
            congr 1
            simp [Entry.plan, Entry.change, Entry.eff, plan, Eff.c, l', pcell, l, Note.tri, Entry.co]; rfl
          simp only []
          rw [List.filter_eq_self.2 fun j hj => decide_eq_true (hv j (List.mem_range.1 hj)),
            List.filter_eq_self.2 fun j hj => decide_eq_true (hs j (List.mem_range.1 hj)), ev_anchor, homω.tx, f]
          rfl
      · obtain ⟨b, d⟩ : ∃ b, Den ω (proveT P ET e ch ℓ fee) b := ⟨_, (Den.each _ _ fun _ _ => .acceptT _ _ _ _).bind
          ((Den.each _ _ fun _ _ => Den.each _ _ fun _ _ => .evidT _ _).bind (.pure rfl))⟩
        rw [if_neg hc]
        exact ⟨(.refuse, h, B), d.bind (by rw [if_neg fun x => hc x.1]; exact .pure rfl), ok, rfl⟩
  | address a k => exact den_shows ok B (.address a k)
  | opn N => exact den_shows ok B (.opn N)
  | list a k N f => exact den_shows ok B (.list a k N f)
  | job p j => exact den_shows ok B (.job p j)
  | jobS p j => exact den_shows ok B (.jobS p j)
  | corrupt a => exact den_shows ok B (.corrupt a)
  | steal p => exact den_shows ok B (.steal p)

theorem game_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) : ∀ (h : Hon U T) B, HOk P S ω h →
    (gameT P S (rsOf ω U) A h B).run ω = gameR P S ER A (h.ev ω) B := by
  induction A with
  | out b => intros; rfl
  | ask c k ih => exact fun h B ok => ih _ h B ok
  | boxV x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameT, d, addV_eq a]; exact ih h _ ok
  | boxS x w D k ih =>
    intro h B ok; obtain ⟨H', d, a⟩ := Den.askAll (ω := ω) D
    rw [gameT, d, addS_eq a]; exact ih h _ ok
  | look k ih => exact fun h B ok => ih _ h B ok
  | move m k ih =>
    intro h B ok; obtain ⟨r, d, ok', e⟩ := den_move hP hS ok B m
    rw [gameT, d, gameR, e]; exact ih _ _ _ ok'
theorem play_eq (hP : P.Ok) (hS : S.Correct) (A : Adv U) :
    (play P S A).run ω = gameR P S ER A ⟨[], [], []⟩ ⟨[], []⟩ :=
  (Den.each _ _ (fun _ _ => .dec _) _).trans (game_eq hP hS A _ _ (by simp [HOk]))

/-- ω is uniform on any list s of points that holds a finite list s₀ (those that a run can ask). -/
theorem simulation_bound (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat} (hN : 0 < N) (A : Adv U)
    (hb : Bounded N Q Z (ideal (play P S A) .init) fun _ => none) : ∃ s₀, ∀ s, s₀ ⊆ s →
    |Ex N s (fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0)
      - pr N true (ideal (play P S A) .init) (fun _ => none)| ≤ Q * Z / N :=
  ⟨_, fun s hs => by have := sound_eager hN _ hb s hs; simp only [play_eq hP hS] at this; exact this⟩
end PrunedLedger
