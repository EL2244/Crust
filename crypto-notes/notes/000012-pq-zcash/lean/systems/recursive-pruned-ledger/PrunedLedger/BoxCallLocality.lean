import PrunedLedger.StepBox
import PrunedLedger.SupplyLocality
import PrunedLedger.AuthorityResults
/-! The checks of the box read only the listed calls -/
namespace PrunedLedger.M
variable {P : Params} {T : Table} {S : Scheme Nat} {G : Tokens} {dc : Nat} {H H' : Hash Nat} {r : Row} {b : Bx}
theorem climbCalls_eq {t} : ∀ {π x}, Agree H H' (climbCalls H t x π) → climbCalls H' t x π = climbCalls H t x π
  | [], _, _ => rfl
  | s :: π, x, h => by
    have h := ag_cons.1 h; simp only [climbCalls, h.1, climbCalls_eq h.2]
theorem full_eq {N : Full Nat} {fs} (h : Agree H H' (N.calls H fs)) : N.calls H' fs = N.calls H fs := by
  have l := Full.loc h
  have t : (N.note H).tri H' = (N.note H).tri H := by have := l.tri; rwa [Full.tri, l.note] at this
  simp only [Full.calls, l.note, l.mk', (ag_cons.1 h).1, Note.calls, t]
theorem wit_eq {x : Inst} {w : Wit} (h : Agree H H' (w.calls P H x)) : w.calls P H' x = w.calls P H x := by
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
      | spend N θ => have h := ag_cons.1 this; simp only [Act.calls, full_eq h.2, (Full.loc h.2).cm]
      | out ak v θ κ s => simp only [Act.calls, ag_cons] at this; simp only [Act.calls, this.1, Tri.loc this.2.2]
  have a2 : w.spends.flatMap (fun s => s.2.calls P H' s.1) = w.spends.flatMap fun s => s.2.calls P H s.1 :=
    List.flatMap_congr fun s hs => by
      have i := l.ins s.1 (List.of_mem_zip hs).1
      have := sp s hs
      simp only [Evid.calls, ag_append, ag_flat, ag_cons] at this
      simp only [Evid.calls, i.cm, i.mk', climbCalls_eq this.1]; congr 1
      exact List.flatMap_congr fun r hr => by rw [(this.2 r hr).2.1, climbCalls_eq (this.2 r hr).2.2]
  simp only [Wit.calls, ba, op', Opening.calls, (Opening.loc pr).1, (Opening.loc op).1, a1, a2]
theorem flat_eq {α} {l : List α} {f g : α → List Call} (h : Agree H H' (l.flatMap f)) (k : ∀ x, Agree H H' (f x) → g x = f x) :
    l.flatMap g = l.flatMap f := List.flatMap_congr fun x m => k x (ag_flat.1 h x m)
theorem tree_eq {t} : ∀ {d l}, Agree H H' (treeCalls H t d l) → treeCalls H' t d l = treeCalls H t d l
  | _, [], _ => by simp [treeCalls]
  | 0, _ :: _, _ => rfl
  | d + 1, x :: l, h => by
    have := tree_halves h; simp only [treeCalls, tree_loc this.1, tree_loc this.2, tree_eq this.1, tree_eq this.2]
theorem forest_eq {t ls} (h : Agree H H' (forestCalls P H t ls)) : forestCalls P H' t ls = forestCalls P H t ls := by
  have g := ag_append.1 h
  rw [forestCalls, flat_eq g.1 fun _ => tree_eq, List.map_congr_left fun l m => tree_loc (ag_flat.1 g.1 l m), tree_eq g.2, forestCalls]
theorem an_eq {ch} (h : Agree H H' (anCalls T H ch)) : anCalls T H' ch = anCalls T H ch := by
  refine List.flatMap_congr fun ℓ m => ?_
  have a := an_loc h ℓ (Nat.lt_succ_iff.1 (List.mem_range.1 m))
  have g := ag_flat.1 h ℓ m
  simp only [List.cons_append, ag_cons, ag_append] at g
  obtain ⟨-, ⟨h2, -, h4⟩, h5⟩ := g
  have f : files T.P H' _ _ = files T.P H _ _ := (tail_loc h2).files
  simp only [anchorCalls, List.cons_append, List.tail_cons, ag_append] at h2
  have s := a.span; rw [a.ancs] at s
  simp only [a.rt, a.hist, a.ancs, s, anchorCalls, List.cons_append, List.tail_cons, f, forest_eq h2.1.1, forest_eq h2.1.2,
    tree_eq h4, tree_eq h5, spanArgs, ancs_len, tree_loc h4, tree_loc h5]
theorem lift_eq (l : Lift) (h : Agree H H' (l.calls H)) : l.calls H' = l.calls H := by
  rw [Lift.calls, climb_loc (ag_cons.1 h).2, climbCalls_eq (ag_cons.1 h).2, Lift.calls]
theorem lifts_loc : ∀ {l a c}, Agree H H' (l.flatMap (·.calls H)) → Lifts T H a l c → Lifts T H' a l c
  | [], _, _, _, k => k
  | _ :: _, _, _, h, k => ⟨k.1, k.2.1, Lift.loc (ag_append.1 h).1 ▸ lifts_loc (ag_append.1 h).2 k.2.2⟩
theorem slot_eq (s : Slot) (h : Agree H H' (s.calls H)) : s.calls H' = s.calls H := by
  rw [Slot.calls, (ag_cons.1 h).1, climbCalls_eq (ag_cons.1 h).2, Slot.calls]
theorem adds_loc {x m n' t'} : ∀ {l n t}, Agree H H' (l.flatMap (·.calls H)) → Adds H S x m l n t n' t' → Adds H' S x m l n t n' t'
  | [], _, _, _, k => k
  | _ :: _, _, _, h, k => ⟨⟨(Slot.loc (ag_append.1 h).1 _).2 k.1.1, k.1.2⟩, k.2.1, k.2.2.1, adds_loc (ag_append.1 h).2 k.2.2.2⟩
theorem auP_eq {a : Au} {ζ} (k : a.avk H' = a.avk H) (h : Agree H H' (a.callsP H ζ)) : a.callsP H' ζ = a.callsP H ζ := by
  simp only [Au.callsP, ag_cons, Au.rk'] at h ⊢; simp only [k, h.1, h.2.1, h.2.2.1]
theorem au_eq {a : Au} {j} (h : Agree H H' (a.calls H r j)) : a.avk H' = a.avk H ∧ a.calls H' r j = a.calls H r j := by
  simp only [Au.calls, ag_append] at h
  have k := (Au.locAuth (P := ToySizeRuns.P) h.1.1).1
  have q := rk_loc (ag_append.1 (ag_append.1 h.1.1).1).2
  refine ⟨k, ?_⟩
  rw [Au.calls, flat_eq h.1.2 slot_eq, Au.calls]; congr 1
  · rw [Au.calls1, k, q.2, rkCalls, rkArgs, List.map_congr_left q.1]; rfl
  split; swap; rfl
  have w := h.2; rw [if_pos ‹_›] at w
  unfold Au.callsW at w ⊢; split; swap; rfl
  simp only [if_pos ‹_ < _›, ag_append, ag_cons] at w
  rw [w.1.1, w.1.2.2.1, auP_eq k w.2]
theorem take_loc (t : Take) (h : Agree H H' (t.calls H r)) : t.calls H' r = t.calls H r ∧ t.adds H' = t.adds H ∧
    ∀ tk, t.Ok T H S G r tk → t.Ok T H' S G r tk := by
  cases t <;> simp only [Take.calls, List.cons_append, ag_cons, ag_append, Pol.calls] at h
  case join => exact ⟨rfl, congrArg (· :: []) h.1, fun _ => id⟩
  case split => exact ⟨rfl, rfl, fun _ k => by rwa [Take.Ok, h.1]⟩
  case grow => exact ⟨rfl, congrArg (· :: []) h.1, fun _ k => by rwa [Take.Ok, okW, h.2.1]⟩
  case dr => exact ⟨rfl, congrArg (· :: []) h.1, fun _ k => ⟨k.1, (Tok.loc h.2).2 k.2⟩⟩
  case ok p m x l n t =>
    have k : p.avk H' = p.avk H := h.2.1.2.1
    refine ⟨by simp only [Take.calls, k, flat_eq h.2.2 slot_eq], by simp only [Take.adds, okW, k, h.1], fun _ q => ?_⟩
    cases x; exact ⟨q.1, q.2.1, adds_loc h.2.2 q.2.2⟩
    exact ⟨q.1, by rw [okW, k, (ag_cons.1 h.2.1.1).1]; exact q.2.1, adds_loc h.2.2 q.2.2⟩
  case si A tx j Ap a t =>
    obtain ⟨k, e⟩ := au_eq h.2.2.1
    have m : a.msg H' tx = a.msg H tx := h.2.1
    have g := h.2.2.1; simp only [Au.calls, ag_append, ag_flat] at g
    have s : a.SRange (T.par r) H A j → a.SRange (T.par r) H' A j := And.imp_left ((Au.locAuth g.1.1).2 _).2
    have al : a.AllSign H S tx → a.AllSign H' S tx := fun q s ms => ⟨(Slot.loc (g.1.2 s ms) _).2 (q s ms).1, m ▸ (q s ms).2⟩
    refine ⟨by simp only [Take.calls, k, e, m], congrArg (· :: []) h.1, fun _ => .imp (fun q => ⟨q.1, s q.2.1, q.2.2.1,
      al q.2.2.2.1, q.2.2.2.2⟩) (.imp (fun q => ⟨q.1, s q.2.1, q.2.2.1, al q.2.2.2.1, q.2.2.2.2.imp_right fun w =>
        ⟨w.1, (Au.locW k (by simpa [q.1] using g.2) w.1).2 w.2⟩⟩) fun q => ⟨q.1, s q.2.1, ?_⟩)⟩
    have := h.2.2.2; rw [if_pos q.1] at this
    rw [okW, k, m, (ag_cons.1 this).1]; exact q.2.2
  case dl A j Ap cc a =>
    obtain ⟨k, e⟩ := au_eq h.2.2.1
    have m : gItem H' A j Ap = gItem H A j Ap := h.2.1
    have g := h.2.2.1; simp only [Au.calls, ag_append, ag_flat] at g
    refine ⟨?_, by simp only [Take.adds, m, h.1], fun _ q => ⟨q.1, (Au.locL g.1.1 g.1.2 (by simpa [q.1] using g.2) h.2.2.2).2 q.2⟩⟩
    have l := h.2.2.2; simp only [Au.callsL, List.cons_append, ag_append, ag_cons, ag_map] at l
    simp only [Take.calls, m, e, Au.callsL, List.map_congr_left (f := Slot.ot H') (g := Slot.ot H) l.2.2.1]
    split; swap; rfl
    rw [auP_eq k (by simpa only [if_pos ‹_›] using l.2.2.2)]
theorem takes_loc {W} : ∀ {l tk}, Agree H H' (l.flatMap (·.calls H r)) → Takes T H S G r W l tk → Takes T H' S G r W l tk
  | [], _, _, k => k
  | t :: _, _, h, k => have q := take_loc (T := T) (S := S) (G := G) t (ag_append.1 h).1
    ⟨q.2.2 _ k.1, q.2.1 ▸ takes_loc (ag_append.1 h).2 k.2⟩
theorem fact_loc {x : Fact} (h : Agree H H' x.calls) : x.word H' = x.word H := by
  cases x; exacts [rfl, (ag_cons.1 h).1, (ag_cons.1 h).1]
theorem child_loc {o : Child} (h : Agree H H' (o.calls H)) : o.calls H' = o.calls H ∧ ∀ {l}, o.Ok H dc l → o.Ok H' dc l := by
  have h := ag_cons.1 h
  refine ⟨congrArg _ (flat_eq h.2 fun x g => by rw [fact_loc (ag_append.1 g).1, climbCalls_eq (ag_append.1 g).2]),
    fun k => ⟨h.1 ▸ k.1, fun x m => ?_⟩⟩
  have g := ag_append.1 (ag_flat.1 h.2 x m)
  rw [fact_loc g.1, climb_loc g.2]; exact k.2 x m
theorem trail_loc {ω} : ∀ {l f}, Agree H H' (trailCalls H ω f l) → trail H' ω f l = trail H ω f l ∧ trailCalls H' ω f l = trailCalls H ω f l
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, _, h => by have h := ag_cons.1 h; have := trail_loc h.2; simp only [trail, trailCalls, this, h.1, and_self]
theorem nfs_loc {a c χ} (h : Agree H H' (Fact.un a c χ).swept) : nfs H' χ a c = nfs H χ a c :=
  List.map_congr_left (ag_map.1 h)
theorem cstep_loc (s : CStep) (h : Agree H H' (s.calls H dc)) (sw : Agree H H' s.swept) :
    (s.cache H').args H' dc = (s.cache H).args H dc ∧
    s.calls H' dc = s.calls H dc ∧ ∀ l, s.Ok T H dc l → s.Ok T H' dc l := by
  obtain ⟨g, h⟩ := ag_append.1 h
  have c : s.cache H' = s.cache H := by cases s; exacts [by rw [CStep.cache, (ag_cons.1 h).1, CStep.cache], rfl, rfl]
  simp only [Cache.calls, List.cons_append, ag_cons, ag_append, ag_flat] at g
  have w := List.map_congr_left fun x m => fact_loc (g.2.2 x m)
  have a : (s.cache H).args H' dc = (s.cache H).args H dc := by rw [Cache.args, w, tree_loc g.2.1, Cache.args]
  unfold CStep.calls; rw [c, Cache.calls, Cache.calls, a, w, tree_eq g.2.1, List.append_right_inj]
  refine ⟨rfl, ?_⟩
  cases s <;> simp only [List.cons_append, ag_cons, ag_append] at h ⊢
  case update => exact ⟨by rw [(child_loc (dc := 0) h.1).1, (child_loc (dc := 0) h.2).1],
    fun _ k => ⟨(child_loc h.1).2 k.1, (child_loc h.2).2 k.2.1, k.2.2⟩⟩
  case bind =>
    refine ⟨by
      rw [(child_loc (dc := 0) h.1).1]
      refine congrArg _ (List.flatMap_congr fun x m => ?_)
      have g := ag_flat.1 h.2 x m; have n := ag_flat.1 sw x m
      obtain ⟨_ | _ | _, _⟩ := x <;> try rfl
      simp only [nfs_loc n, (trail_loc g).2],
      fun _ k => ⟨(child_loc h.1).2 k.1, fun x m => (k.2 x m).imp_right (.imp_right ?_)⟩⟩
    have g := ag_flat.1 h.2 x m; have n := ag_flat.1 sw x m
    obtain ⟨_ | _ | _, _⟩ := x <;> try exact id
    simp only [Bound, nfs_loc n, (trail_loc g).1]; exact id
  case read =>
    refine ⟨by
      rw [flat_eq h.2.1 lift_eq, flat_eq h.2.2]
      intro x g
      rw [flat_eq (ag_append.1 g).2 fun y q => by
        rw [PrunedLedger.Read.calls, (ag_cons.1 q).1, climbCalls_eq (ag_cons.1 q).2, PrunedLedger.Read.calls]]
      obtain ⟨_ | _ | _, _⟩ := x <;> try rfl
      exact congrArg (· ++ _) (trail_loc (ag_append.1 g).1).2,
      fun _ k => ⟨h.1 ▸ lifts_loc h.2.1 k.1, fun x m => ?_⟩⟩
    obtain ⟨g1, g2⟩ := ag_append.1 (ag_flat.1 h.2.2 x m)
    have q := k.2 x m; have n := ag_flat.1 sw x m
    have s : ∀ {f e hist}, Sweep T H f e hist x.2.2 → Sweep T H' f e hist x.2.2 := fun q =>
      ⟨q.1, fun y m => AnchorClaims.loc (ag_flat.1 g2 _ (zip_fst m)) (q.2 y m)⟩
    obtain ⟨_ | _ | _, _, _⟩ := x
    exacts [q, ⟨q.1, s q.2.1, q.2.2.trans (q.1 ▸ (nfs_loc n).symm)⟩, ⟨q.1, s q.2.1, q.2.2.trans (trail_loc g1).1.symm⟩]
theorem chain_eq : ∀ {l W}, Agree H H' (chainCalls H W l) → chain H' W l = chain H W l ∧ chainCalls H' W l = chainCalls H W l
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, _, h => by have h := ag_cons.1 h; have := chain_eq h.2; simp only [chain, chainCalls, this, h.1, and_self]
theorem word_eq (Y) (h : Agree H H' (wordCalls T H r Y)) : wordCalls T H' r Y = wordCalls T H r Y ∧
    word T H' r Y :: (drCalls H' r Y).map (·.val H') = word T H r Y :: (drCalls H r Y).map (·.val H) := by
  simp only [wordCalls, List.cons_append, ag_cons, ag_append] at h
  obtain ⟨tx, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have tx : Y.eff.tx H' = Y.eff.tx H := tx
  have eo : r.file = .Eo → ∀ j ∈ List.range Y.eff.c, _ ∧ _ := fun f j m => by
    rw [if_pos f] at h4; exact ag_cons.1 (ag_flat.1 h4 j m)
  have i : itemCalls T H' r Y = itemCalls T H r Y := List.flatMap_congr fun j m => by
    split; exacts [by rw [gItem, (eo ‹_› j m).1, gItem], by rw [tx]]
  have d : drCalls H' r Y = drCalls H r Y := by
    unfold drCalls; split; swap; rfl
    exact List.map_congr_left fun j m => by rw [Eff.s, tx, sItem, (ag_cons.1 (eo ‹_› j m).2).1]; rfl
  have v : items T H' r Y = items T H r Y := by rw [items, i]; exact List.map_congr_left h1
  exact ⟨by simp only [wordCalls, i, d, v, tx, tree_eq h3], by
    rw [word, v, tree_loc h3, d, List.map_congr_left (f := Call.val H') (g := Call.val H) h2, word]⟩
theorem root_eq {l a} (h : Agree H H' (rootCalls T H r l a)) : rootCalls T H' r l a = rootCalls T H r l a := by
  obtain ⟨h1, h2⟩ := ag_append.1 h
  have w : words T H' r l = words T H r l := List.flatMap_congr fun Y m => (word_eq Y (ag_flat.1 h2 Y m)).2
  have c := chain_eq (ag_cons.1 h1).2
  have t : top H' (words T H r l) = top H (words T H r l) := by unfold top; split; exacts [rfl, c.1]
  simp only [rootCalls, rootCall, w, t, c.2, flat_eq h2 fun Y g => (word_eq Y g).1]
theorem put_loc {P : Rows} (x : Put) (h : Agree H H' (x.calls T dc H r)) : x.calls T dc H' r = x.calls T dc H r ∧
    (x.Ok P T S dc H b r → x.Ok P T S dc H' b r) := by
  obtain s | _ | _ | _ := x
  rotate_left
  · exact ⟨congrArg (· ++ _) (root_eq (ag_append.1 h).1), by
      simp only [Put.Ok, List.map_congr_left (f := Call.val H') (g := Call.val H) (ag_append.1 h).2]; exact id⟩
  · exact ⟨by simp only [Put.calls, (ag_cons.1 (ag_cons.1 h).2).1], id⟩
  · simp only [Put.calls, ag_cons, Eff.s, sItem, Eff.tx] at h ⊢; exact ⟨by simp only [h.2.2.1, h.2.1], id⟩
  cases s <;> simp only [Put.calls, Step.calls, Step.call, List.cons_append, ag_cons, ag_append] at h ⊢
  case cache s => have q := cstep_loc (T := T) s h.2.1 h.2.2; exact ⟨by rw [q.1, q.2.1], q.2.2 _⟩
  case node a kids l W =>
    refine ⟨by rw [flat_eq h.2.1.1 fun k g => congrArg _ (flat_eq (ag_cons.1 g).2 lift_eq),
      flat_eq h.2.1.2 fun t g => (take_loc (T := T) (S := S) (G := b.G) t g).1], fun k => ⟨fun y m => ?_, takes_loc h.2.1.2 k.2⟩⟩
    have g := ag_cons.1 (ag_flat.1 h.2.1.1 y m)
    exact ⟨g.1 ▸ (k.1 y m).1, (k.1 y m).2.imp (.imp_right (lifts_loc g.2)) fun ⟨n, u, v, w, w', a, e⟩ =>
      ⟨n, u, v, w, w', a, e.trans (ag_cons.1 (ag_cons.1 (ag_flat.1 h.2.1.2 _ a)).2).1.symm⟩⟩
  case pay x w sp c =>
    obtain ⟨-, h1, h2, ⟨h3, h4⟩, h5, h6, -⟩ := h
    have g : Agree H H' (w.calls (T.par r) H x) := ag_cons.2 ⟨h6, h3⟩
    have e := wit_eq g
    obtain ⟨v2, v3, v5, v6, v7, v8⟩ := v_loc g
    have v : VRest H (T.par r) x w sp → VRest H' (T.par r) x w sp := fun ⟨a, b, c, d, e, f, k⟩ => ⟨h2 ▸ a, v2.2 b, v3.2 c,
      ((Wit.loc g).v4 h5).2 d, v5.2 e, v6.2 f, v7.2 k⟩
    refine ⟨by rw [h1, e, flat_eq h4 fun c g => by
      rw [(child_loc (dc := 0) (ag_append.1 g).1).1, flat_eq (ag_append.1 g).2 lift_eq]], fun k => ?_⟩
    cases c with
    | none => exact ⟨v k.1, v8.2 k.2⟩
    | some c =>
      have q := ag_append.1 (ag_flat.1 h4 c (.head _))
      exact ⟨v k.1, (child_loc q.1).2 k.2.1, lifts_loc q.2 k.2.2.1, fun s m => by
        rw [show s.1.mk' H' = _ from ((Wit.loc g).ins _ (List.of_mem_zip m).1).mk']; exact k.2.2.2 s m⟩
theorem put_eq {P : Rows} (g : Agree H H' b.L) (x) : b.put P T S dc H' r x = b.put P T S dc H r x := by
  have k : ∀ {H H'}, Agree H H' b.L → x.calls T dc H r ⊆ b.L ∧ x.Ok P T S dc H b r → (x.calls T dc H' r ⊆ b.L ∧
      x.Ok P T S dc H' b r) ∧ x.out T dc H' r = x.out T dc H r := fun {H H'} g q => by
    obtain ⟨a, c⟩ := put_loc (P := P) (S := S) (b := b) x fun c m => g c (q.1 m)
    refine ⟨⟨a ▸ q.1, c q.2⟩, ?_⟩
    cases x <;> exact (congrArg (Call.val H') (List.cons.inj a).1).trans (g _ (q.1 (.head _)))
  by_cases q : x.calls T dc H r ⊆ b.L ∧ x.Ok P T S dc H b r
  · unfold Bx.put; rw [if_pos q, if_pos (k g q).1, (k g q).2]
  · unfold Bx.put; rw [if_neg q, if_neg fun q' => q (k (fun c m => (g c m).symm) q').1]
theorem derived_loc {P : Rows} {c ch} (g : Agree H H' b.L) (d : Derived P T H b c ch) : Derived P T H' b c ch := by
  have a : Agree H H' (anCalls T H ch) := fun c m => g c (d.2.1 m)
  refine ⟨d.1, an_eq a ▸ d.2.1, fun x m => (d.2.2 x m).imp (fun ⟨κ, k, e, s⟩ => ?_) fun ⟨p, s, k, y, l, u, v⟩ => ?_⟩
  · have m1 : H' _ _ = H _ _ := g _ (s (.head _)); have m2 : H' _ _ = H _ _ := g _ (s (.tail _ (.head _)))
    exact ⟨κ, k, ⟨e.1, e.2.trans (by simp only [mint, Tri.cm, Nat.cast_id, m1, m2])⟩, m1 ▸ s⟩
  · have e := root_eq fun c m => g c (u m)
    refine ⟨p, s, k, y, l, ?_⟩
    rw [(an_loc a _ (l.trans (forms_lt m).le)).an, e, (List.cons.inj e).1, show Call.val H' _ = Call.val H _ from g _ (u (.head _))]
    exact ⟨u, v⟩
end PrunedLedger.M
