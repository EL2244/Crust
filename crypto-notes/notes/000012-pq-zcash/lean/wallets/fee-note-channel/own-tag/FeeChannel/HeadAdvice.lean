import FeeChannel.HeadSessions
/-! Advice stays good under any blocks; after the fork test one true session is exact. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {k G : Nat} {dg : Lst → W} {cap : Ft W → Nat}
  {bs : List (Rwf W)} {ms : Ms W} {b : Rwf W} {a a' : WalH W} {tip tr : Nat} {s : SrvH W} {lazy : Ft W → Nat → Bool} {up : Ft W → Nat} {h : Nat}
local notation "YH" => FeePay.sysH o P Hs X au vr
local notation "V" => vw o P X k
theorem mem_heads {y} : y ∈ heads a ↔ Ft.own y ∈ a.S := mem_filterMap.trans ⟨fun ⟨x, m, e⟩ => by cases x <;> cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem sess_index (lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E) (u : ∀ x t, (x.rx = true → t < (tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up x) :
    SessH o P X k G cap bs ms tr (X.indexH o P G dg k tip bs ms) lazy up h :=
    ⟨fun _ _ _ e _ => let ⟨z, m, e⟩ := mem_map.1 (mem_of_getElem? e); ⟨z, (mem_filter.1 m).1, e⟩, fun _ _ _ e _ => let ⟨z, m, e⟩ := mem_map.1 (mem_of_getElem? e); ⟨z, (mem_filter.1 m).1, e⟩,
      fun _ _ _ e _ => by
        obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.some.inj e)
        have t := find?_some ‹find? _ _ = some b›
        exact ⟨b, mem_of_find?_eq_some ‹_›, rfl, contains_iff_mem.1 (Bool.and_eq_true_iff.1 t).2⟩,
      fun _ _ _ e _ => by obtain ⟨b, t, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some t; exact ⟨b, mem_of_find?_eq_some t, beq_iff_eq.1 u, rfl⟩,
      fun _ _ e _ => by obtain ⟨b, t, rfl⟩ := Option.map_eq_some_iff.1 e; have u := find?_some t; exact ⟨b, mem_of_find?_eq_some t, beq_iff_eq.1 u, rfl⟩,
      fun _ m _ => m, fun _ _ e b m f _ u => by simpa [f, u] using find?_eq_none.1 (Option.map_eq_none_iff.1 (Option.some.inj e)) b m, lz, u⟩
variable (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
include on
theorem OkH.heads (g : OkH o P Hs X au vr k G cap bs ms tr a) : ∀ y ∈ heads a, y.t < tr → ∃ b ∈ bs, X.hed o b = y := fun y m l => by
  obtain ⟨x, _, e⟩ | ⟨b, u, _, e⟩ := rcH_sound on ((g 0 (by omega) nofun).1.rc _ (mem_heads.1 m) l)
  · cases x <;> cases e
  · exact ⟨b, u, Ft.own.inj e⟩
include nd G0 al T
theorem syncH_ok {c} (ab : ∀ f w, s.nf f w = some none → ∀ b ∈ bs, b.1 / P.E = f → b.1 < c → w ∉ filed P b) (g : OkH o P Hs X au vr k G cap bs ms tr a) (S : SessH o P X k G cap bs ms tr s lazy up h) (e0 : X.SyncH o P Hs au vr G dg cap lazy up h s a a') :
    a'.h = h ∧ OkH o P Hs X au vr k G cap bs ms tr a' ∧ (a.dead ⊆ a'.dead ∧ a.S ++ (X.mintI o P au vr s.mints).map (·.ft o) ⊆ a'.S) ∧
    (∀ u ≤ s.tip / G, ∃ l, a'.seen[u]? = some l ∧ (a.seen[u]? = some l ∧ dg l = s.dig u ∨ s.lst u = some l)) ∧
    ∀ x ∈ a'.S, ∀ b ∈ bs, x.rx = false → (lazy x (b.1 / P.E) = true → Ft.own (X.hed o b) ∈ a.S ∧ (filed P b).head? = some (X.wordF o P Hs x (b.1 / P.E))) →
      min a.h (cap x) ≤ b.1 → b.1 < min c (P.x tr * P.E) → b.1 / P.E < up x → (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead ∧ (YH).next x (V b) ⊆ a'.S := by
  unfold SyncH at e0
  generalize ew : length (takeWhile _ _) = w0 at e0
  have dw : ∀ u < w0, ∃ l, a.seen[u]? = some l ∧ dg l = s.dig u := fun u l => by
    have l1 := ew ▸ l
    have e := (takeWhile_prefix _).getElem l1
    have := all_eq_true.1 all_takeWhile _ (getElem_mem l1)
    rw [e, getElem_zipIdx] at this
    exact ⟨_, getElem?_eq_getElem _, by simpa using this⟩
  have wl : w0 ≤ a.seen.length := ew ▸ by simpa using (takeWhile_prefix (l := a.seen.zipIdx) _).length_le
  obtain ⟨rs, e, v, e1, rfl⟩ := e0
  obtain ⟨n, e1⟩ := Sys.Sync.iff.1 e1
  rw [on] at e1
  have wr : ∀ r ∈ rs, (w0 ≤ r.1.1 ∧ r.1.1 ≤ s.tip / G) ∧ X.winM o P au vr G s r.1.1 = some r := fun r m => by
    obtain ⟨u, v, t⟩ := ((Sys.mapM_mem e).2 r).1 m
    have := mem_range'_1.1 v
    rw [(winM_some on nd S G0 t).1]; exact ⟨by omega, t⟩
  have hi {u} (l : w0 ≤ u) : (a.seen.take w0 ++ rs.map (·.1.2))[u]? = rs[u - w0]?.map (·.1.2) := by
    rw [getElem?_append_right (by simp; omega), length_take, Nat.min_eq_left wl, getElem?_map]
  have ix {u r} (l : w0 ≤ u) (t : rs[u - w0]? = some r) : r.1.1 = u := by
    obtain ⟨v, t1, t2⟩ := (mapM_idx e).2 _ _ t
    obtain ⟨_, t1⟩ := List.getElem?_eq_some_iff.1 t1
    rw [getElem_range'] at t1; rw [(winM_some on nd S G0 t2).1]; omega
  have lo {u} (l : u < w0) : (a.seen.take w0 ++ rs.map (·.1.2))[u]? = a.seen[u]? := by rw [getElem?_append_left (by simp; omega), getElem?_take_of_lt l]
  have sp w (wt : w * G ≤ tr) (tw : ∀ u < w, (a.seen.take w0 ++ rs.map (·.1.2))[u]? = some (X.lists o P G bs u)) := And.intro
    (g (min w w0) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left ..)) wt) fun u l => (lo (Nat.lt_min.1 l).2).symm.trans (tw u (Nat.lt_min.1 l).1))
    (show ∀ u, w0 ≤ u → u < w → ∃ r ∈ rs, r.1 = (u, X.lists o P G bs u) from fun u l1 l2 =>
      let ⟨r, p, q⟩ := Option.map_eq_some_iff.1 ((hi l1).symm.trans (tw u l2)); ⟨r, mem_of_getElem? p, Prod.ext (ix l1 p) q⟩)
  have sq w wt tw := Sys.sync_any (neat on T) (boxH (a := a) (w := w) on nd S G0 al T ab (g.heads on) (forall_mem_map.2 fun r m => (wr r m).1) wt fun u l1 l2 => mem_map.2 ((sp w wt tw).2 u l1 l2))
    ((sp w wt tw).1.1.mono fun x r _ c => by
      have c2 : r.t < if x.rx then w0 * G else min a.h (cap x) := c.2
      have c1 := c.1
      unfold curH at c1 ⊢; cases q : x.rx <;> simp only [q, Bool.false_eq_true, ite_false, ite_true, Bool.true_eq_false, false_and, or_false, ← Nat.mul_min_mul_right] at c1 c2 ⊢ <;> omega)
    (fun x m => (mem_append.1 m).elim (fun m => by
        obtain ⟨r, mr, m⟩ := mem_flatMap.1 m
        obtain ⟨t1, t2⟩ := (winM_some on nd S G0 (wr r mr).2).2.2.1 x m
        refine ⟨t2, ?_⟩
        split; swap; exact Nat.zero_le _
        exact (Nat.le_div_iff_mul_le G0).1 (t1 ▸ (wr r mr).1.1))
      fun m => by
        obtain ⟨_, m, rfl⟩ := mem_map.1 m; obtain ⟨y, u, v, t, rfl⟩ := mem_mintI.1 ‹_ ∈ X.mintI o P au vr s.mints›
        exact ⟨fun l => mem_append_right _ (mem_map_of_mem (mem_mintI.2 ⟨y, S.mints y u l, v, t, rfl⟩)), Nat.zero_le _⟩)
    (fun x => by split; exact Nat.le_refl _; exact Nat.zero_le _) e1
  obtain ⟨t1, ⟨t2, t0, _⟩, t3⟩ := sq 0 (by omega) nofun
  simp only [append_subset] at t2
  refine ⟨t1, fun w wt tw => ⟨(sq w wt tw).2.2.mono fun _ _ _ c => .inl (t1 ▸ c), fun y my l => ?_⟩, ⟨t0, append_subset.2 ⟨t2.1, t2.2.2⟩⟩,
    fun u l => (Nat.lt_or_ge u w0).elim (fun l => let ⟨z, p, q⟩ := dw u l; ⟨z, (lo l).trans p, .inl ⟨p, q⟩⟩) fun l' => ?_, fun x m b mb c1 c2 c5 c6 c7 u =>
      have c := Or.inr ⟨c1, fun z => (c2 z).imp mem_heads.2 w0_hed.trans, c5, c6, c7⟩
      ⟨t3.all x m _ (mem_map_of_mem mb) c u, t3.step (neat on T) m (mem_map_of_mem mb) c (cert_lt (Nat.lt_min.1 c6).2 rfl) u⟩⟩
  · obtain l' | l' := Nat.lt_or_ge y.1.1 (w0 * G)
    · exact ((sp w wt tw).1.2 y my (Nat.mul_min_mul_right .. ▸ Nat.lt_min.2 ⟨l, l'⟩)).trans t2.1
    · have l := (Nat.div_lt_iff_lt_mul G0).2 l
      obtain ⟨r, mr, e2⟩ := (sp w wt tw).2 _ ((Nat.le_div_iff_mul_le G0).2 l') l
      have := (winM_some on nd S G0 (wr r mr).2).2.2.2
      rw [e2] at this
      exact fun x m => t2.2.1 (mem_flatMap.2 ⟨r, mr, this (Nat.le_trans (Nat.mul_le_mul_right _ l) wt) rfl y my rfl m⟩)
  · have lt : u - w0 < rs.length := by rw [(mapM_idx e).1, length_range']; omega
    have p := getElem?_eq_getElem lt
    exact ⟨_, by rw [hi l', p]; rfl, .inr (ix l' p ▸ (winM_some on nd S G0 (wr _ (getElem_mem lt)).2).2.1)⟩
theorem syncO_ok (g : OkH o P Hs X au vr k G cap bs ms tr a) (S : SessH o P X k G cap bs ms tr s lazy up 0) (e0 : X.SyncO o P Hs au vr G dg cap lazy up s a a') :
    OkH o P Hs X au vr k G cap bs ms tr a' := by
  unfold SyncO at e0
  generalize length (takeWhile _ _) = w0 at e0
  obtain ⟨v, e1, rfl⟩ := e0
  obtain ⟨n, e1⟩ := Sys.Sync.iff.1 e1
  rw [on] at e1
  have wr : ∀ r ∈ (range' w0 (s.tip / G + 1 - w0)).filterMap (X.winM o P au vr G s), (w0 ≤ r.1.1 ∧ r.1.1 ≤ s.tip / G) ∧ X.winM o P au vr G s r.1.1 = some r := fun r m => by
    obtain ⟨u, v, t⟩ := mem_filterMap.1 m
    have := mem_range'_1.1 v
    rw [(winM_some on nd S G0 t).1]; exact ⟨by omega, t⟩
  have B := boxH (a := a) (w := 0) (c := 0) on nd S G0 al T nofun (g.heads on) (forall_mem_map.2 fun r m => (wr r m).1) (by omega) nofun
  obtain ⟨_, ⟨t1, t2, _⟩, t4⟩ := Sys.sync_any (cov := fun _ _ => False) (neat on T) ⟨fun f x b e => B.row f x b (Option.join_eq_some_iff.1 (Option.some.inj e)), nofun, B.low, nofun⟩
    ((g 0 (by omega) nofun).1.mono nofun) (fun x m => (mem_append.1 m).elim (fun m => by
        obtain ⟨r, mr, m⟩ := mem_flatMap.1 m
        obtain ⟨t1, t2⟩ := (winM_some on nd S G0 (wr r mr).2).2.2.1 x m
        refine ⟨t2, ?_⟩
        split; swap; exact Nat.zero_le _
        exact (Nat.le_div_iff_mul_le G0).1 (t1 ▸ (wr r mr).1.1))
      fun m => by
        obtain ⟨_, m, rfl⟩ := mem_map.1 m; obtain ⟨y, u, v, t, rfl⟩ := mem_mintI.1 ‹_ ∈ X.mintI o P au vr s.mints›
        exact ⟨fun l => mem_append_right _ (mem_map_of_mem (mem_mintI.2 ⟨y, S.mints y u l, v, t, rfl⟩)), Nat.zero_le _⟩)
    (fun x => by split; exact Nat.le_refl _; exact Nat.zero_le _) e1
  intro w wt tw
  obtain ⟨k1, k2⟩ := g w wt tw
  have N := neat (k := k) on T
  have old {x} (r : RcH o P Hs X au vr k bs ms x) (q : x.rx = true) (l : x.t < w * G) : x ∈ a.S := by
    induction r with
    | base m =>
      obtain m | m := mem_append.1 m
      · obtain ⟨y, my, m⟩ := mem_flatMap.1 m; exact k2 y my ((At.seed.get _ m).1 ▸ l :) m
      · obtain ⟨_, m, rfl⟩ := mem_map.1 m; obtain ⟨_, _, _, _, rfl⟩ := mem_mintI.1 ‹_ ∈ X.mintI o P au vr ms›; cases q
    | next _ m u v ih =>
      obtain ⟨e, p⟩ := At.next.get _ v
      rw [e] at l
      exact k1.step N (ih (p q) (Nat.lt_trans (N.ord _ _ (N.hit u)) l)) m (by rw [curH, ite_eq_left (p q)]; exact l) (Nat.lt_of_lt_of_le l wt) u v
  have fm (l : List (Ft W)) : l.foldr (min ·.t) a.h ≤ a.h ∧ ∀ x ∈ l, l.foldr (min ·.t) a.h ≤ x.t := by
    induction l with
    | nil => exact ⟨Nat.le_refl _, nofun⟩
    | cons y l ih => exact ⟨Nat.le_trans (Nat.min_le_right ..) ih.1, forall_mem_cons.2 ⟨Nat.min_le_left .., fun x m => Nat.le_trans (Nat.min_le_right ..) (ih.2 x m)⟩⟩
  obtain ⟨f1, f2⟩ := fm (v.S.filter fun x => !P.off (.slot 142) && !a.S.contains x)
  refine ⟨⟨t4.rc, t4.tru, fun x m r mr c u => ?_⟩, fun y my l => (k2 y my l).trans (append_subset.1 t1).1⟩
  dsimp only [curH] at c
  refine t2 (k1.all x (Classical.byContradiction fun n => ?_) r mr (by dsimp only [curH]; revert c; split <;> omega) u)
  have := f2 x (mem_filter.2 ⟨m, by simp [on, n]⟩)
  have : x.t < r.t := N.ord _ _ (N.hit u)
  split at c; exact n (old (t4.rc x m (show x.t < tr by omega)) ‹_› (by omega)); omega
theorem StoredH.ok (g : StoredH o P Hs X au vr k G dg cap bs ms tr a) : OkH o P Hs X au vr k G cap bs ms tr a := by
  induction g with
  | born e => exact fun w _ t => ⟨⟨nofun, nofun, nofun⟩, fun y m l => e y m (Nat.lt_of_lt_of_le l (Nat.mul_le_mul_right _ (Nat.le_of_not_lt fun u =>
      Nat.lt_irrefl _ (List.getElem?_eq_some_iff.1 (t _ u)).1))) ▸ Subset.refl _⟩
  | sess _ S e ih => exact (syncH_ok (c := 0) on nd G0 al T nofun ih S e).2.1
  | owed _ S e ih => exact syncO_ok on nd G0 al T ih S e
  | @feed tr a l _ t ih =>
    intro w wt tw
    obtain ⟨k1, k2⟩ := ih w wt tw
    have fm (l : List (Ft W)) : l.foldr (min ·.t) a.h ≤ a.h ∧ ∀ x ∈ l, l.foldr (min ·.t) a.h ≤ x.t := by
      induction l with
      | nil => exact ⟨Nat.le_refl _, nofun⟩
      | cons y l ih => exact ⟨Nat.le_trans (Nat.min_le_right ..) ih.1, forall_mem_cons.2 ⟨Nat.min_le_left .., fun x m => Nat.le_trans (Nat.min_le_right ..) (ih.2 x m)⟩⟩
    obtain ⟨f1, f2⟩ := fm (l.filter (!a.S.contains ·))
    refine ⟨⟨forall_mem_append.2 ⟨k1.rc, fun x m => (t x m).2⟩, fun m u v => let ⟨b, p, q, r, s⟩ := k1.tru m u v; ⟨b, p, q, r, s.trans (subset_append_left ..)⟩, fun x m r mr c u => ?_⟩,
      fun y my v => (k2 y my v).trans (subset_append_left ..)⟩
    dsimp only [curH, FeePay.feed] at c
    refine k1.all x (Classical.byContradiction fun n => ?_) r mr (by dsimp only [curH]; revert c; split <;> omega) u
    have m := (mem_append.1 m).resolve_left n
    have := f2 x (mem_filter.2 ⟨m, by simpa using n⟩)
    have : x.t < r.t := (neat (k := k) on T).ord _ _ ((neat (k := k) on T).hit u)
    rw [(t x m).1, ite_eq_right nofun] at c; omega
  | @fork tr a h tr' _ l ih =>
    intro w wt tw
    simp only [backH, getElem?_take, Option.ite_none_right_eq_some] at tw
    have wh : w * G ≤ h := (Nat.le_div_iff_mul_le G0).1 (Nat.le_of_not_lt fun l => Nat.lt_irrefl _ (tw _ l).1)
    obtain ⟨k1, k2⟩ := ih w (by omega) fun u l => (tw u l).2
    refine ⟨(k1.cut (neat on T) l).mono fun x r _ c => ?_, fun y my l x m =>
      mem_filter.2 ⟨k2 y my l m, decide_eq_true (show x.t < h from (At.seed.get x m).1 ▸ show y.1.1 < h by omega)⟩⟩
    have mo {a b} (l : a ≤ b) : P.x a * P.E ≤ P.x b * P.E := Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
    have := @cert_lt P h r.t r.t; have := @mo h tr; have := @mo tr' tr
    simp only [curH, backH, on, Bool.false_eq_true, ite_false] at c ⊢
    show _ ∧ r.t < h
    split at c <;> simp only [*, ite_true, Bool.false_eq_true, ite_false, true_and] <;> omega
omit G0 al T in
theorem view_true {w} (m : b ∈ bs) : Vle (V b) (view o P (X.indexH o P G dg k tip bs ms) w (X.hed o b)) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun c : Rwf W => c.2.A o == b.2.A o).2 ⟨b, m, beq_iff_eq.2 rfl⟩)
  have e' := find?_some e
  cases inj_on_of_nodup_map nd (mem_of_find?_eq_some e) m (beq_iff_eq.1 e')
  refine ⟨rfl, fun p => ?_, ?_⟩ <;> rintro _ ⟨⟩ <;> simp only [view, indexH, hed, e, Option.map_some, Option.filter_some, beq_self_eq_true, Bool.or_true, ite_true, ents_take]
variable (o P Hs X au vr k cap bs ms lazy up h) in
/-- a' after a true session from a: all of Cr; only facts of the record and true marks; all that lists and mints give; and what follows from each hit on a receipt,
    below min h (cap x), or in an epoch asked (if lazily: at place 0 of an own head that a held) -/
structure Exact (a a' : WalH W) : Prop where
  got : ∀ y ∈ X.got o P Hs au vr bs, X.rcvF o au vr (X.hed o y.1) y.2 ⊆ a'.S
  tru : ∀ x ∈ a'.S, RcH o P Hs X au vr k bs ms x
  dead : ∀ m ∈ a'.dead, ∃ b ∈ bs, b.1 = m.1 ∧ (YH).hit m.2 (V b) = true
  old : ∀ x ∈ a'.S, ∀ b ∈ bs, (YH).hit x (V b) = true → ∀ t, (t, x) ∈ a.dead → (b.1, x) ∈ a'.dead ∧ (YH).next x (V b) ⊆ a'.S      -- a marked fact need not be asked
  base : a.S ++ baseH o P X au vr k bs ms ⊆ a'.S
  step : ∀ x ∈ a'.S, ∀ b ∈ bs, (YH).hit x (V b) = true → x.rx = true ∨ b.1 < min h (cap x) ∨ min a.h (cap x) ≤ b.1 ∧ b.1 / P.E < up x ∧ (lazy x (b.1 / P.E) = true →
    Ft.own (X.hed o b) ∈ a.S ∧ (filed P b).head? = some (X.wordF o P Hs x (b.1 / P.E))) → (b.1, x) ∈ a'.dead ∧ (YH).next x (V b) ⊆ a'.S
/-- EXACT, on heads, after ANY servers and blocks. The wallet cuts its advice where its headers leave the chain's; a session on the true tables ends and is exact,
    or a list once served collides with the true one. -/
theorem exactH (g : StoredH o P Hs X au vr k G dg cap bs ms tr a) (lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E)
    (u : ∀ x t, (x.rx = true → t < (tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up x) : let a0 := X.backH o P Hs au vr G tr a
    ∃ a', X.syncH o P Hs au vr G dg cap lazy up h (X.indexH o P G dg k tip bs ms) a0 = some a' ∧ (Exact o P Hs X au vr k cap bs ms lazy up h a0 a' ∨
      ∃ w l, a.seen[w]? = some l ∧ l ≠ X.lists o P G bs w ∧ dg l = dg (X.lists o P G bs w)) := by
  intro a0
  have S t : SessH o P X k G cap bs ms t (X.indexH o P G dg k tip bs ms) lazy up h := sess_index lz u
  have g0 t := (g.fork (tr' := t) (Nat.min_le_right ..)).ok on nd G0 al T
  have nb : bs.Nodup := .of_map _ nd
  have hj {b c} (m : b ∈ bs) (n : c ∈ bs) (e : X.hed o b = X.hed o c) : b = c := inj_on_of_nodup_map nd m n (congrArg Hed.A e)
  obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (show (X.syncH o P Hs au vr G dg cap lazy up h (X.indexH o P G dg k tip bs ms) a0).isSome = true by
    unfold syncH
    generalize length (takeWhile _ _) = w0
    obtain ⟨rs, e⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.2 fun w (_ : w ∈ range' w0 (tip / G + 1 - w0)) => show (X.winM o P au vr G (X.indexH o P G dg k tip bs ms) w).isSome = true by
      have nw : (X.win o G bs w).Nodup := (nodup_flatMap.2 ⟨fun _ _ => (Nodup.of_map Prod.snd (by rw [zipIdx_map_snd]; exact nodup_range')).map fun _ _ e => (Prod.mk.inj e).2,
        nb.imp fun q _ u v => by obtain ⟨_, _, rfl⟩ := mem_map.1 u; obtain ⟨_, _, e⟩ := mem_map.1 v; exact q (Prod.mk.inj e).1.symm⟩).filter _
      have nl := nw.map_on (f := fun y => (X.hed o y.1, y.2.1.1, y.2.2)) fun y m z n e => by
        have m := (mem_filter.1 m).1; have n := (mem_filter.1 n).1
        simp only [Prod.mk.injEq] at e
        have q := hj (mem_ix.1 m).1 (mem_ix.1 n).1 e.1
        exact Prod.ext q (Prod.ext (by rw [ix_non m, ix_non n, e.2.1, e.2.2, q]) e.2.2)
      have el : (X.lists o P G bs w).1 = ((X.win o G bs w).map fun y => (X.hed o y.1, y.2.1.1, y.2.2)).map (X.rowH o) := by
        rw [map_map]; exact map_congr_left fun z m => congrArg (fun e : Fat W × W => (X.cut 8 e.2, z.2.1.1.tau)) (ix_non (mem_filter.1 m).1)
      rw [winM, show (X.indexH o P G dg k tip bs ms).lst w = some _ from rfl, Option.bind_some, el]
      erw [pick_true (f := X.rowH o) (p := X.pass o vr)]
      rw [Option.filter_some, ite_eq_left, Option.bind_some, Option.isSome_map]
      · refine Sys.mapM_all.2 fun y m => ?_
        obtain ⟨z, mz, rfl⟩ := mem_map.1 (mem_filter.1 m).1
        exact Option.isSome_of_eq_some ((view_true on nd (mem_ix.1 (mem_filter.1 mz).1).1).seed _ _ (seedM_vw on))
      · simp only [cks_cons on, filter_map (f := X.rowH o), beq_self_eq_true, nl.filter, decide_true, cks_nil, all_eq_true, true_and, and_true]
        exact fun y m => let ⟨z, mz, e⟩ := mem_map.1 (mem_filter.1 m).1; e ▸ (mem_filter.1 mz).2)
    dsimp only; erw [e]
    refine Option.isSome_map.trans (Sys.loop_ends (neat (k := k) on T) (tip := tip) (fun f x => ?_) fun _ _ => Nat.le_add_left ..)
    unfold askH; dsimp only
    generalize ec : (if x.rx = true then _ else _ : Option (List (Hed W))) = c
    obtain ⟨l, rfl, t⟩ : ∃ l, c = some l ∧ ∀ y ∈ l, ∃ b ∈ bs, X.hed o b = y := by
      subst ec; split
      · rw [mapM_tot (g := fun y => ((bs.filter (X.listed G y.1)).map (X.hed o)).filter ((· == X.cut 8 (X.wordF o P Hs x f)) ∘ fun b => X.cut 8 ((b.w0 P).getD (zero o)))) fun y m => ?_]
        · refine ⟨_, rfl, fun y m => ?_⟩
          obtain ⟨_, m, u⟩ := mem_flatten.1 m; obtain ⟨_, _, rfl⟩ := mem_map.1 m
          exact let ⟨b, p, q⟩ := mem_map.1 (mem_filter.1 u).1; ⟨b, (mem_filter.1 p).1, q⟩
        obtain ⟨r, mr, rfl⟩ := mem_map.1 (mem_filter.1 m).1
        obtain ⟨_, _, t⟩ := ((Sys.mapM_mem e).2 r).1 mr
        obtain ⟨rfl, t, _⟩ := winM_some on nd (S 0) G0 t
        rw [tryH, ← Option.some.inj t, show (X.lists o P G bs r.1.1).2 = ((bs.filter (X.listed G r.1.1)).map (X.hed o)).map fun b => X.cut 8 ((b.w0 P).getD (zero o)) by
          simp only [lists, map_map, Function.comp_def, w0_hed, ← headD_eq_head?_getD]; rfl]
        erw [pick_true (p := (· == X.cut 8 (X.wordF o P Hs x f)))]
        refine Option.filter_eq_some_iff.2 ⟨rfl, ?_⟩
        simp only [cks_cons on, all_eq_true, (((nb.filter _).map_on fun _ m _ n => hj (mem_filter.1 m).1 (mem_filter.1 n).1)).filter, decide_true, cks_nil, true_and, and_true]
        refine ⟨fun b v => (mem_filter.1 v).2, fun b v => ?_⟩
        obtain ⟨c, p, rfl⟩ := mem_map.1 (mem_filter.1 v).1
        exact (mem_filter.1 p).2
      split
      · exact ⟨_, rfl, fun y m => (g0 (y.t + 1)).heads on y (mem_filter.1 m).1 (Nat.lt_succ_self _)⟩
      · simp only [indexH]
        cases e : bs.find? _ with
        | none => exact ⟨_, rfl, nofun⟩
        | some b =>
          have t := find?_some e
          exact ⟨[X.hed o b], by simp [hed, beq_iff_eq.1 (Bool.and_eq_true_iff.1 t).1], forall_mem_singleton.2 ⟨b, mem_of_find?_eq_some e, rfl⟩⟩
    have q {p y} (v : lowest (l.filter p) = some y) := mem_filter.1 (show y ∈ l.filter p from mem_of_find?_eq_some v)
    refine ⟨_, Option.filter_eq_some_iff.2 ⟨rfl, Option.all_eq_true .. |>.2 fun r v => ?_⟩, fun r v => ?_⟩ <;> obtain ⟨y, v1, rfl⟩ := Option.map_eq_some_iff.1 v <;>
      obtain ⟨b, mb, rfl⟩ := t y (q v1).1
    · exact let ⟨_, z⟩ := Option.isSome_iff_exists.1 (nextM_vw x); Option.isSome_of_eq_some ((view_true on nd mb).next x _ z)
    · exact ⟨(Bool.and_eq_true_iff.1 (q v1).2).2, T.tip.2 b mb⟩)
  refine ⟨a', e, Classical.or_iff_not_imp_right.2 fun n => ?_⟩
  have z t := syncH_ok (c := tip) on nd G0 al T (fun _ _ e b m f _ u => by simpa [f, u] using find?_eq_none.1 (Option.map_eq_none_iff.1 (Option.some.inj e)) b m) (g0 t) (S t) (.of e)
  have big t u : t < P.x (t + P.E + 1 + P.lag + u) * P.E := by
    have := Nat.lt_div_mul_add (a := t + P.E + 1 + P.lag + u - 1 - P.lag) (show 0 < P.E from Nat.two_pow_pos _); unfold Par.x; omega
  have lt {b} (m : b ∈ bs) : b.1 < (tip / G + 1) * G := Nat.lt_trans (T.tip.2 b m) ((Nat.div_lt_iff_lt_mul G0).1 (Nat.lt_succ_self _))
  have z1 t := (z (t + (tip / G + 1) * G)).2.1 _ (Nat.le_add_left ..) fun u l => by
    obtain ⟨l, p, ⟨q, d⟩ | q⟩ := (z 0).2.2.2.1 u (Nat.le_of_lt_succ l)
    · exact (Classical.not_not.1 fun z => n ⟨_, _, (Option.ite_none_right_eq_some.1 (getElem?_take.symm.trans q)).2, z, d⟩ : l = _) ▸ p
    · exact p.trans q.symm
  have g2 y m := (z1 0).2 y m (lt (mem_ix.1 m).1)
  refine ⟨fun y m => (walk_ind (Q := fun y => Rc o P Hs X au vr bs ms (.rcv y.1 y.2) ∧ X.rcvF o au vr (X.hed o y.1) y.2 ⊆ a'.S)
      (fun b m g e => ⟨got_rc _ (walk_fat m e) _ (.head _), fun x u => ?_⟩) (fun y r b m u g e => ?_) y m).2,
    fun x m => (z1 (x.t + 1)).1.rc x m (show x.t < _ by omega), fun m u => ?_, fun x m b mb v t u => ?_, append_subset.2 ((append_subset.1 (z 0).2.2.1.2).imp_right
      (append_subset.2 ⟨fun x m => let ⟨y, a, b⟩ := mem_flatMap.1 m; g2 y a b, ·⟩)), fun x m b mb v c => (Classical.em (x.rx = true ∨ b.1 < min h (cap x))).elim (fun c => ?_) fun r =>
      have c := (or_assoc.2 c).resolve_left r; (z _).2.2.2.2 x m b mb (Bool.eq_false_iff.2 fun u => r (.inl u)) c.2.2 c.1 (Nat.lt_min.2 ⟨T.tip.2 b mb, big b.1 0⟩) c.2.1 v⟩
  · obtain ⟨y, my, e⟩ := mem_flatMap.1 e
    obtain ⟨i, ei⟩ := getElem?_of_mem my
    refine g2 (b, y, i) (mem_ix.2 ⟨m, mem_zipIdx_iff_getElem?.2 ei⟩) ?_
    rw [seedH, seedM_vw on, map_flatMap]; exact mem_append_left _ (mem_flatMap.2 ⟨g, e, u⟩)
  · have t {x} (v : x ∈ X.rcvI o au vr b g) : x ∈ (X.sys o P Hs au vr).next (.rcv y.1 y.2) b := mem_flatMap.2 ⟨g, Option.mem_toList.2 (Option.filter_eq_some_iff.2 ⟨e, u⟩), v⟩
    have v := hitL (hits_hit u) (t (.head _))
    refine ⟨.next r.1 m (hits_hit u) (t (.head _)), fun x w => (z1 0).1.step (neat on T) (r.2 (.head _)) (mem_map_of_mem m) (lt m) (Nat.lt_add_left _ (lt m))
      ((hit_vw on (x := .rcv y.1 y.2)).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true (T.above _ r.1 b m (Sys.hit_files (hits_hit u))), v⟩)) ?_⟩
    erw [next_vw on v]
    exact map_subset (·.ft o) (fun _ => t) w
  · obtain ⟨_, p, q, r, _⟩ := (z1 (m.1 + 1)).1.tru m u (by omega)
    obtain ⟨b, mb, rfl⟩ := mem_map.1 p; exact ⟨b, mb, q, r⟩
  · obtain ⟨_, p, q, r, w⟩ := (z1 (t + 1)).1.tru _ ((z 0).2.2.1.1 u) (show t < _ by omega)
    cases (neat on T).once x ((z1 (x.t + 1)).1.rc x m (show x.t < _ by omega)) _ (mem_map_of_mem mb) _ p v r
    exact ⟨(show b.1 = t from q) ▸ (z 0).2.2.1.1 u, w⟩
  · have c' : (V b).t < curH G cap (tip / G + 1) (min a'.h (P.x (h + P.E + 1 + P.lag + (tip / G + 1) * G) * P.E)) x := by
      have := big h ((tip / G + 1) * G)
      rw [curH, (z 0).1]; split; exact lt mb
      have := c.resolve_left ‹_›; show b.1 < _; omega
    exact ⟨(z1 _).1.all x m _ (mem_map_of_mem mb) c' v, (z1 _).1.step (neat on T) m (mem_map_of_mem mb) c' (Nat.lt_add_left _ (lt mb)) v⟩
omit nd G0 al in
/-- WHOLE AT THE TIP. The session asked all epochs for each fact with no mark and, if a fact is lazy, found no new own head; each row that a lazy fact hits is hit at place 0 and is own by the tag or by a note that
    is not lazy (Send's rule). Then the wallet holds the whole record with all hits. -/
theorem Exact.whole (e : Exact o P Hs X au vr k cap bs ms lazy up h a a') (l : a.h ≤ h) (u : ∀ x, tip / P.E < up x ∨ ∃ t, (t, x) ∈ a.dead) (st : ∀ x f, lazy x f = true → ∀ y, .own y ∈ a'.S → .own y ∈ a.S)
    (sd : ∀ x, RcH o P Hs X au vr k bs ms x → ∀ b ∈ bs, (YH).hit x (V b) = true → lazy x (b.1 / P.E) = true → (filed P b).head? = some (X.wordF o P Hs x (b.1 / P.E)) ∧
      (.own (X.hed o b) ∈ baseH o P X au vr k bs ms ∨ ∃ t y, RcH o P Hs X au vr k bs ms (.hld t y) ∧ lazy (.hld t y) (b.1 / P.E) = false ∧ (YH).hit (.hld t y) (V b) = true))
    {x} (r : RcH o P Hs X au vr k bs ms x) : x ∈ a'.S ∧ ∀ b ∈ bs, (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead := by
  have N := neat (k := k) on T
  have s0 {x} (m : x ∈ a'.S) {b} (mb : b ∈ bs) (v : (YH).hit x (V b) = true) z := (u x).elim (fun u => e.step x m b mb v (.inr ((Nat.lt_or_ge _ _).imp_right fun c =>
    ⟨by omega, Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt (T.tip.2 b mb))) u, z⟩))) fun ⟨t, u⟩ => e.old x m b mb v t u
  have s1 {b} (mb : b ∈ bs) (ih : ∀ x, RcH o P Hs X au vr k bs ms x → x.t < b.1 → x ∈ a'.S) {x} (r : RcH o P Hs X au vr k bs ms x) (v : (YH).hit x (V b) = true) :=
    s0 (ih x r (N.ord _ _ (N.hit v))) mb v fun z => ((sd x r b mb v z).imp_right fun c => st _ _ z _ (c.elim (fun c => e.base (mem_append_right _ c)) fun ⟨t, y, r, n, v⟩ =>
      (s0 (ih _ r (N.ord _ _ (N.hit v))) mb v fun z => by rw [n] at z; cases z).2 (show _ ∈ (X.ownM o P au vr (V b)).getD [] by rw [ownM_vw]; exact .head _))).symm
  have al : ∀ n x, RcH o P Hs X au vr k bs ms x → x.t < n → x ∈ a'.S := fun n => by
    induction n with
    | zero => nofun
    | succ n ih =>
      intro x r l
      cases r with
      | base m => exact e.base (mem_append_right _ m)
      | next r m v w =>
        obtain ⟨b, mb, rfl⟩ := mem_map.1 m
        have : x.t = b.1 := N.born _ _ _ w
        exact (s1 mb (fun y r l => ih y r (by omega)) r v).2 w
  exact ⟨al _ x r (Nat.lt_succ_self _), fun b mb v => (s1 mb (al _) r v).1⟩
/-- PASSES END. On the true tables, with a digest that the stored lists do not break, at most one pass a row and one more reach an exact pass with no new own head. -/
theorem passes_end {up : WalH W → Ft W → Nat} (lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E)
    (u : ∀ a x t, (x.rx = true → t < (tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up a x)
    {n} (g : StoredH o P Hs X au vr k G dg cap bs ms tip a) (l : (bs.filter fun b => !(heads a).contains (X.hed o b)).length < n)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) : let bk := X.backH o P Hs au vr G tip
    ∃ a0 a', passes (fun a => X.syncH o P Hs au vr G dg cap lazy (up (bk a)) h (X.indexH o P G dg k tip bs ms) (bk a)) n a = some a' ∧ (a0 = a ∨ a0.h = h) ∧
      Exact o P Hs X au vr k cap bs ms lazy (up (bk a0)) h (bk a0) a' ∧ ∀ y, .own y ∈ a'.S → .own y ∈ (bk a0).S := by
  intro bk
  induction n generalizing a with
  | zero => cases l
  | succ n ih =>
    obtain ⟨a', e, p⟩ := exactH on nd G0 al T g lz (u (bk a))
    have p := p.resolve_right fun ⟨w, l, x, y, z⟩ => y (nc w l x z)
    have tu {y} (m : Ft.own y ∈ a'.S) : ∃ b ∈ bs, X.hed o b = y := by
      obtain ⟨x, _, e⟩ | ⟨b, u, _, e⟩ := rcH_sound on (p.tru _ m)
      · cases x <;> cases e
      · exact ⟨b, u, Ft.own.inj e⟩
    have kp {b} (m : b ∈ bs) (v : X.hed o b ∈ heads a) : Ft.own (X.hed o b) ∈ (bk a).S := mem_filter.2 ⟨mem_heads.1 v, decide_eq_true (T.tip.2 b m)⟩
    rw [passes, e, Option.bind_some]; split
    · next t => exact ⟨a, a', rfl, .inl rfl, p, fun y m => let ⟨_, u, e⟩ := tu m; e ▸ kp u (e ▸ contains_iff_mem.1 (all_eq_true.1 t y (mem_heads.2 m)))⟩
    · next t =>
      have z := syncH_ok (c := 0) on nd G0 al T nofun ((g.fork (tr' := tip) (Nat.min_le_right ..)).ok on nd G0 al T) (sess_index lz (u _)) (.of e)
      refine (ih (.sess (g.fork (Nat.min_le_right ..)) (sess_index lz (u _)) (.of e)) ?_ fun w l x y => ?_).imp fun _ => Exists.imp fun _ r => ⟨r.1, .inr (r.2.1.elim (· ▸ z.1) id), r.2.2⟩
      · simp only [all_eq_true, not_forall, contains_iff_mem] at t
        obtain ⟨y, m, t⟩ := t
        obtain ⟨b, mb, rfl⟩ := tu (mem_heads.1 m)
        have sl : (bs.filter fun b => !(heads a').contains (X.hed o b)) = (bs.filter fun b => !(heads a).contains (X.hed o b)).filter fun b => !(heads a').contains (X.hed o b) := by
          rw [filter_filter]
          exact filter_congr fun c mc => (Bool.and_eq_left_iff_imp.2 fun v => by
            simpa using fun q => (by simpa using v : _ ∉ _) (mem_heads.2 (p.base (mem_append_left _ (kp mc q))))).symm
        exact Nat.lt_of_lt_of_le (sl ▸ length_filter_lt_length_iff_exists.2 ⟨b, mem_filter.2 ⟨mb, by simpa using t⟩, by simpa using m⟩) (Nat.le_of_lt_succ l)
      · obtain ⟨rs, e1, e2⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e2
        have wl : w ≤ tip / G := by
          have := (List.getElem?_eq_some_iff.1 x).1; have := (mapM_idx e1).1
          have := (takeWhile_prefix (l := (bk a).seen.zipIdx) fun y => dg y.1 == (X.indexH o P G dg k tip bs ms).dig y.2).length_le
          simp only [bk, backH, length_append, length_take, length_map, length_range', length_zipIdx, show (X.indexH o P G dg k tip bs ms).tip = tip from rfl] at *; omega
        obtain ⟨_, p, ⟨q, _⟩ | q⟩ := z.2.2.2.1 w wl <;> cases p.symm.trans x
        · exact nc w l (Option.ite_none_right_eq_some.1 (getElem?_take.symm.trans q)).2 y
        · exact (Option.some.inj q).symm
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.passes_end
#print axioms LedgerRules.ChainCircuits.FeePay.exactH
#print axioms LedgerRules.ChainCircuits.FeePay.Exact.whole
