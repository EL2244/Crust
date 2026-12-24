import FeeChannel.OwnTag
/-! Sessions of the list reader on ANY blocks: each owes SessT only. After the header test one true session holds exactly the record of the lists. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (k G : Nat) (dg : Lst → W) (bs : List (Rwf W))
def OkT (tr : Nat) (a : WalH W) : Prop := ∀ w, w * G ≤ tr → (∀ u < w, a.seen[u]? = some (X.lists o P G bs u)) →
  (X.sysO o P Hs au vr).GoodT (fun _ r => r.t < w * G) tr (baseH o P X au vr k bs []) (bs.map (vw o P X k)) a.S a.dead ∧ ∀ y ∈ X.ix o bs, y.1.1 < w * G → seedH o P X au vr k y ⊆ a.S
/-- the session premise for ent, at0, cel, own; nf and mints play no part -/
def SessT (tr : Nat) (s : SrvH W) : Prop := SessH o P X k G (fun _ => 0) bs [] tr { s with nf := fun _ _ => none, mints := [] } (fun _ _ => false) (fun _ => s.tip / P.E + 1) 0
inductive StoredT : Nat → WalH W → Prop
  | born {tr h l} : (∀ y ∈ X.ix o bs, y.1.1 < l.length * G → seedH o P X au vr k y = []) → StoredT tr ⟨⟨h, [], []⟩, l⟩
  | sess {tr a a' s ow} : StoredT tr a → SessT o P X k G bs tr s → X.SyncT o P Hs au vr G dg ow s a a' → StoredT tr a'
  | fork {tr a h tr'} : StoredT tr a → min tr' h ≤ tr → StoredT tr' (X.backH o P Hs au vr G h a)
variable {o P Hs X au vr k G dg bs} {ms : Ms W} {a a' : WalH W} {tip tr : Nat} {s : SrvH W}
local notation "YO" => FeePay.sysO o P Hs X au vr
local notation "V" => vw o P X k
theorem SyncT.of {ow} (e : X.syncT o P Hs au vr G dg ow s a = some a') : X.SyncT o P Hs au vr G dg ow s a a' :=
  let ⟨rs, p, e⟩ := Option.bind_eq_some_iff.1 e; let ⟨v, q, e⟩ := Option.map_eq_some_iff.1 e; ⟨rs, p, v, Sys.Loop.of q, e⟩
theorem SyncT.det {ow b c} (p : X.SyncT o P Hs au vr G dg ow s a b) (q : X.SyncT o P Hs au vr G dg ow s a c) : b = c := by
  obtain ⟨_, e, _, r, rfl⟩ := p; obtain ⟨_, e', _, r', rfl⟩ := q
  cases e.symm.trans e'; cases Sys.Loop.det r r'; rfl
variable (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
include on T
theorem neatO : (YO).Neat (baseH o P X au vr k bs []) (bs.map V) := have N := neat (k := k) on T
  ⟨fun _ => rfl, N.born, fun _ _ u => of_decide_eq_true (Bool.and_eq_true_iff.1 u).1, fun x r => forall_mem_map.2 fun _ m => forall_mem_map.2 fun _ m' u u' =>
    N.once x (rcO_H r) _ (mem_map_of_mem m) _ (mem_map_of_mem m') (hitO u) (hitO u')⟩
theorem OkT.old (g : OkT o P Hs X au vr k G bs tr a) {w} (wt : w * G ≤ tr) (tw : ∀ u < w, a.seen[u]? = some (X.lists o P G bs u)) {x} (r : RcO o P Hs X k au vr bs x) (l : x.t < w * G) : x ∈ a.S := by
  obtain ⟨k1, k2⟩ := g w wt tw
  have N := neatO (k := k) on T
  induction r with
  | base m => obtain ⟨y, my, m⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_right nofun); exact k2 y my ((At.seed.get _ m).1 ▸ l :) m
  | next _ m u v ih =>
    rw [(At.next.get _ v).1] at l
    exact k1.step N (ih (Nat.lt_trans (N.ord _ _ (N.hit u)) l)) m l (Nat.lt_of_lt_of_le l wt) u v
include nd G0 al
omit T in
theorem boxT {ls w0 w cap lazy h} (S : SessH o P X k G cap bs ms tr s lazy (fun _ => s.tip / P.E + 1) h) (l0 : ∀ y ∈ ls, w0 ≤ y.1 ∧ y.1 ≤ s.tip / G) (wt : w * G ≤ tr)
    (l1 : ∀ u, w0 ≤ u → u < w → (u, X.lists o P G bs u) ∈ ls) :
    (YO).BoxT (X.askO o P Hs au vr G s ls) (fun _ => s.tip / P.E + 1) (fun _ => w0 * G) (fun _ r => r.t < w * G) tr (baseH o P X au vr k bs []) (bs.map V) := by
  have th {p y ys} (u : X.tryH o P G s p y = some ys) : ys.Nodup ∧ ys.length = (y.2.2.filter (· == p)).length ∧ ∀ c ∈ ys, (X.cut 8 ((c.w0 P).getD (zero o)) == p) = true ∧
      c.t / G = y.1 ∧ (c.t < tr → c ∈ (bs.filter (X.listed G y.1)).map (X.hed o)) := by
    simp only [tryH, Option.filter_eq_some_iff, cks_cons on, all_eq_true, decide_eq_true_eq] at u
    obtain ⟨u, a, b, c, _⟩ := u
    refine ⟨b, (Sys.mapM_mem u).1.trans ?_, fun z m => ⟨a z m, beq_iff_eq.1 (Bool.and_eq_true_iff.1 (c z m)).1, fun l => ?_⟩⟩
    · conv => rhs; rw [← zipIdx_map_fst 0 y.2.2, filter_map, length_map]
      rfl
    · obtain ⟨_, _, v⟩ := ((Sys.mapM_mem u).2 z).1 m
      obtain ⟨b, mb, rfl⟩ := S.at0 _ _ _ v l
      exact mem_map_of_mem (mem_filter.2 ⟨mb, c _ m⟩)
  refine ⟨fun f x r e0 => ?_, fun x r _ => forall_mem_map.2 fun b mb e0 lo cv u => ?_, fun _ _ _ _ => Nat.le_refl _, fun x r c => ⟨Nat.lt_of_lt_of_le c wt, fun l =>
    S.up (.rcv 0 au ⟨⟨au, au, au, au⟩, au, (0, []), 0, false⟩) _ (fun _ => (Nat.div_lt_iff_lt_mul G0).1 (Nat.lt_succ_of_le
      (l0 _ (l1 _ ((Nat.le_div_iff_mul_le G0).2 l) ((Nat.div_lt_iff_lt_mul G0).2 c))).2)) nofun⟩⟩ <;> obtain ⟨e0, nx⟩ := Option.filter_eq_some_iff.1 e0 <;>
    obtain ⟨z, e, v0⟩ := Option.map_eq_some_iff.1 e0
  · obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 v0
    obtain ⟨my, t⟩ := mem_filter.1 (mem_of_find?_eq_some v)
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.1 t
    obtain ⟨ys, m1, m2⟩ := mem_flatten.1 my
    obtain ⟨c, mc, e2⟩ := ((Sys.mapM_mem e).2 ys).1 m1
    obtain ⟨_, p1, p2⟩ := (th e2).2.2 y m2
    refine ⟨beq_iff_eq.1 t1, t2, (Nat.le_div_iff_mul_le G0).1 (p1 ▸ (l0 c (mem_filter.1 mc).1).1), fun lt => ?_⟩
    obtain ⟨b, mb, rfl⟩ := mem_map.1 (p2 lt)
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 nx
    exact ⟨_, mem_map_of_mem (mem_filter.1 mb).1, rfl, t2, congrArg (·.getD []) (((view_le on nd S (mem_filter.1 mb).1 lt).next x z ez).trans ez.symm)⟩
  · have u2 := Sys.hit_files u
    have u3 := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 u2).2
    have c := (Nat.div_lt_iff_lt_mul G0).2 cv
    have my := (mem_filter (p := fun y : Nat × Lst => y.1 * G / P.E == b.1 / P.E)).2 ⟨l1 _ ((Nat.le_div_iff_mul_le G0).2 lo) c, beq_iff_eq.2 (al b.1)⟩
    obtain ⟨ys, v⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.1 (Option.isSome_of_eq_some e) _ my)
    obtain ⟨t1, t2, t3⟩ := th v
    have := cover t1 (fun y m => ⟨(t3 y m).2.2 (Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul G0).1 ((t3 y m).2.1 ▸ c)) wt), (t3 y m).1⟩)
      (by simp only [t2, lists, filter_map, length_map, Function.comp_def, w0_hed, prn, headD_eq_head?_getD])
      (mem_map_of_mem (mem_filter.2 ⟨mb, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, u3.1⟩⟩)) (beq_iff_eq.2 (congrArg (fun y => X.cut 8 (Option.getD y _)) (beq_iff_eq.1 u3.2)))
    obtain ⟨d, e, le⟩ := lowest_some ((mem_filter (p := fun y : Hed W => y.t / P.E == b.1 / P.E && (YO).files x (view o P s (X.wordF o P Hs x (b.1 / P.E)) y))).2
      ⟨mem_flatten.2 ⟨ys, ((Sys.mapM_mem e).2 _).2 ⟨_, my, v⟩, this⟩, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, u2⟩⟩)
    exact ⟨_, v0 ▸ Option.mem_map_of_mem _ e, Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le cv wt)⟩
theorem syncT_ok {ow cap lazy h} (g : OkT o P Hs X au vr k G bs tr a) (S : SessH o P X k G cap bs [] tr s lazy (fun _ => s.tip / P.E + 1) h) (e0 : X.SyncT o P Hs au vr G dg ow s a a') :
    OkT o P Hs X au vr k G bs tr a' ∧ (ow = false → ∀ u ≤ s.tip / G, ∃ l, a'.seen[u]? = some l ∧ (a.seen[u]? = some l ∧ dg l = s.dig u ∨ s.lst u = some l)) := by
  unfold SyncT at e0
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
  have N := neatO (k := k) on T
  have nw (wr : ∀ r ∈ rs, (w0 ≤ r.1.1 ∧ r.1.1 ≤ s.tip / G) ∧ X.winM o P au vr G s r.1.1 = some r) x (m : x ∈ rs.flatMap (·.2)) : (x.t < tr → x ∈ baseH o P X au vr k bs []) ∧ w0 * G ≤ x.t :=
    let ⟨r, mr, m⟩ := mem_flatMap.1 m; let ⟨t1, t2⟩ := (winM_some on nd S G0 (wr r mr).2).2.2.1 x m; ⟨t2, (Nat.le_div_iff_mul_le G0).1 (t1 ▸ (wr r mr).1.1)⟩
  cases ow; swap
  · have wr : ∀ r ∈ rs, (w0 ≤ r.1.1 ∧ r.1.1 ≤ s.tip / G) ∧ X.winM o P au vr G s r.1.1 = some r := fun r m => by
      obtain ⟨u, v, t⟩ := mem_filterMap.1 (Option.some.inj e ▸ m)
      have := mem_range'_1.1 v
      rw [(winM_some on nd S G0 t).1]; exact ⟨by omega, t⟩
    have B := boxT (Hs := Hs) (au := au) (vr := vr) (w := 0) on nd G0 al S (forall_mem_map.2 fun r m => (wr r m).1) (by omega) nofun
    obtain ⟨_, ⟨t1, t2, _⟩, t4⟩ := Sys.sync_any (cov := fun _ _ => False) N ⟨fun f x b e => B.row f x b (Option.join_eq_some_iff.1 (Option.some.inj e)), nofun, B.low, nofun⟩
      ((g 0 (by omega) nofun).1.mono nofun) (nw wr) (fun _ => Nat.le_refl _) e1
    exact ⟨fun w wt tw => ⟨⟨t4.rc, t4.tru, fun x m r mr c u => have l := Nat.lt_trans (N.ord _ _ (N.hit u)) c
      t2 ((g w wt tw).1.all x (g.old on T wt tw (t4.rc x m (Nat.lt_of_lt_of_le l wt)) l) r mr c u)⟩, fun y my l => ((g w wt tw).2 y my l).trans (append_subset.1 t1).1⟩, nofun⟩
  replace e : mapM _ _ = some rs := e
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
  have sq w wt tw := Sys.sync_any N (boxT (w := w) on nd G0 al S (forall_mem_map.2 fun r m => (wr r m).1) wt fun u l1 l2 => mem_map.2 ((sp w wt tw).2 u l1 l2))
    ((sp w wt tw).1.1.mono fun x r _ c => Nat.mul_min_mul_right .. ▸ Nat.lt_min.2 c) (nw wr) (fun _ => Nat.le_refl _) e1
  obtain ⟨_, ⟨t2, _⟩, _⟩ := sq 0 (by omega) nofun
  simp only [append_subset] at t2
  refine ⟨fun w wt tw => ⟨(sq w wt tw).2.2, fun y my l => ?_⟩, fun _ u l => (Nat.lt_or_ge u w0).elim (fun l => let ⟨z, p, q⟩ := dw u l; ⟨z, (lo l).trans p, .inl ⟨p, q⟩⟩) fun l' => ?_⟩
  · obtain l' | l' := Nat.lt_or_ge y.1.1 (w0 * G)
    · exact ((sp w wt tw).1.2 y my (Nat.mul_min_mul_right .. ▸ Nat.lt_min.2 ⟨l, l'⟩)).trans t2.1
    · have l := (Nat.div_lt_iff_lt_mul G0).2 l
      obtain ⟨r, mr, e2⟩ := (sp w wt tw).2 _ ((Nat.le_div_iff_mul_le G0).2 l') l
      have := (winM_some on nd S G0 (wr r mr).2).2.2.2
      rw [e2] at this
      exact fun x m => t2.2 (mem_flatMap.2 ⟨r, mr, this (Nat.le_trans (Nat.mul_le_mul_right _ l) wt) rfl y my rfl m⟩)
  · have lt : u - w0 < rs.length := by rw [(mapM_idx e).1, length_range']; omega
    have p := getElem?_eq_getElem lt
    exact ⟨_, (hi l').trans (by rw [p]; rfl), .inr (ix l' p ▸ (winM_some on nd S G0 (wr _ (getElem_mem lt)).2).2.1)⟩
theorem StoredT.ok (g : StoredT o P Hs X au vr k G dg bs tr a) : OkT o P Hs X au vr k G bs tr a := by
  induction g with
  | born e => exact fun w _ t => ⟨⟨nofun, nofun, nofun⟩, fun y m l => e y m (Nat.lt_of_lt_of_le l (Nat.mul_le_mul_right _ (Nat.le_of_not_lt fun u =>
      Nat.lt_irrefl _ (List.getElem?_eq_some_iff.1 (t _ u)).1))) ▸ Subset.refl _⟩
  | sess _ S e ih => exact (syncT_ok on nd G0 al T ih S e).1
  | @fork tr a h tr' _ l ih =>
    intro w wt tw
    simp only [backH, getElem?_take, Option.ite_none_right_eq_some] at tw
    have wh : w * G ≤ h := (Nat.le_div_iff_mul_le G0).1 (Nat.le_of_not_lt fun l => Nat.lt_irrefl _ (tw _ l).1)
    obtain ⟨k1, k2⟩ := ih w (by omega) fun u l => (tw u l).2
    exact ⟨(k1.cut (neatO on T) l).mono fun x r _ c => ⟨c, Nat.lt_of_lt_of_le c wh⟩, fun y my l x m =>
      mem_filter.2 ⟨k2 y my l m, decide_eq_true (show x.t < h from (At.seed.get x m).1 ▸ show y.1.1 < h by omega)⟩⟩
/-- EXACT for the list reader: one pass -/
theorem exactT (g : StoredT o P Hs X au vr k G dg bs tr a) : ∃ a', X.syncT o P Hs au vr G dg false (X.indexH o P G dg k tip bs []) (X.backH o P Hs au vr G tr a) = some a' ∧
    ((∀ x, x ∈ a'.S ↔ RcO o P Hs X k au vr bs x) ∨ ∃ w l, a.seen[w]? = some l ∧ l ≠ X.lists o P G bs w ∧ dg l = dg (X.lists o P G bs w)) := by
  have S t : SessH o P X k G (fun _ => 0) bs [] t (X.indexH o P G dg k tip bs []) (fun _ _ => false) (fun _ => tip / P.E + 1) 0 := sess_index nofun fun x t u v => by
    cases r : x.rx; cases v r
    rw [← al t, ← al tip]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul G0).2 (u r)))))
  have g0 t := (g.fork (tr' := t) (Nat.min_le_right ..)).ok on nd G0 al T
  have nb : bs.Nodup := .of_map _ nd
  have hj {b c} (m : b ∈ bs) (n : c ∈ bs) (e : X.hed o b = X.hed o c) : b = c := inj_on_of_nodup_map nd m n (congrArg Hed.A e)
  obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (show (X.syncT o P Hs au vr G dg false (X.indexH o P G dg k tip bs []) (X.backH o P Hs au vr G tr a)).isSome = true by
    unfold syncT
    generalize length (takeWhile _ _) = w0
    obtain ⟨rs, e⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.2 fun w (_ : w ∈ range' w0 (tip / G + 1 - w0)) => show (X.winM o P au vr G (X.indexH o P G dg k tip bs []) w).isSome = true by
      have nw : (X.win o G bs w).Nodup := (nodup_flatMap.2 ⟨fun _ _ => (Nodup.of_map Prod.snd (by rw [zipIdx_map_snd]; exact nodup_range')).map fun _ _ e => (Prod.mk.inj e).2,
        nb.imp fun q _ u v => by obtain ⟨_, _, rfl⟩ := mem_map.1 u; obtain ⟨_, _, e⟩ := mem_map.1 v; exact q (Prod.mk.inj e).1.symm⟩).filter _
      have nl := nw.map_on (f := fun y => (X.hed o y.1, y.2.1.1, y.2.2)) fun y m z n e => by
        have m := (mem_filter.1 m).1; have n := (mem_filter.1 n).1
        simp only [Prod.mk.injEq] at e
        have q := hj (mem_ix.1 m).1 (mem_ix.1 n).1 e.1
        exact Prod.ext q (Prod.ext (by rw [ix_non m, ix_non n, e.2.1, e.2.2, q]) e.2.2)
      have el : (X.lists o P G bs w).1 = ((X.win o G bs w).map fun y => (X.hed o y.1, y.2.1.1, y.2.2)).map (X.rowH o) := by
        rw [map_map]; exact map_congr_left fun z m => congrArg (fun e : Fat W × W => (X.cut 8 e.2, z.2.1.1.tau)) (ix_non (mem_filter.1 m).1)
      rw [winM, show (X.indexH o P G dg k tip bs []).lst w = some _ from rfl, Option.bind_some, el]
      erw [pick_true (f := X.rowH o) (p := X.pass o vr)]
      rw [Option.filter_some, ite_eq_left, Option.bind_some, Option.isSome_map]
      · refine Sys.mapM_all.2 fun y m => ?_
        obtain ⟨z, mz, rfl⟩ := mem_map.1 (mem_filter.1 m).1
        exact Option.isSome_of_eq_some ((view_true on nd (mem_ix.1 (mem_filter.1 mz).1).1).seed _ _ (seedM_vw on))
      · simp only [cks_cons on, filter_map (f := X.rowH o), beq_self_eq_true, nl.filter, decide_true, cks_nil, all_eq_true, true_and, and_true]
        exact fun y m => let ⟨z, mz, e⟩ := mem_map.1 (mem_filter.1 m).1; e ▸ (mem_filter.1 mz).2)
    dsimp only; erw [e]
    refine Option.isSome_map.trans (Sys.loop_ends (neatO (k := k) on T) (tip := tip) (fun f x => ?_) fun _ _ => Nat.le_add_left ..)
    show ∃ r, X.askO _ _ _ _ _ _ _ _ f x = some r ∧ _
    unfold askO; dsimp only
    rw [mapM_tot (g := fun y => ((bs.filter (X.listed G y.1)).map (X.hed o)).filter ((· == X.cut 8 (X.wordF o P Hs x f)) ∘ fun b => X.cut 8 ((b.w0 P).getD (zero o)))) fun y m => ?_]
    · have q {l : List (Hed W)} {p y} (v : lowest (l.filter p) = some y) := mem_filter.1 (show y ∈ l.filter p from mem_of_find?_eq_some v)
      refine ⟨_, Option.filter_eq_some_iff.2 ⟨rfl, Option.all_eq_true .. |>.2 fun r v => ?_⟩, fun r v => ?_⟩ <;> obtain ⟨y, v1, rfl⟩ := Option.map_eq_some_iff.1 v <;>
        obtain ⟨_, m, u⟩ := mem_flatten.1 (q v1).1 <;> obtain ⟨_, _, rfl⟩ := mem_map.1 m <;> obtain ⟨b, mb, rfl⟩ := mem_map.1 (mem_filter.1 u).1
      · exact let ⟨_, z⟩ := Option.isSome_iff_exists.1 (nextM_vw x); Option.isSome_of_eq_some ((view_true on nd (mem_filter.1 mb).1).next x _ z)
      · exact ⟨(Bool.and_eq_true_iff.1 (q v1).2).2, T.tip.2 b (mem_filter.1 mb).1⟩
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
    exact (mem_filter.1 p).2)
  refine ⟨a', e, Classical.or_iff_not_imp_right.2 fun n x => ?_⟩
  have z t := syncT_ok on nd G0 al T (g0 t) (S t) (.of e)
  have tw : ∀ u < tip / G + 1, a'.seen[u]? = some (X.lists o P G bs u) := fun u l => by
    obtain ⟨l, p, ⟨q, d⟩ | q⟩ := (z 0).2 rfl u (Nat.le_of_lt_succ l)
    · exact (Classical.not_not.1 fun z => n ⟨_, _, (Option.ite_none_right_eq_some.1 (getElem?_take.symm.trans q)).2, z, d⟩ : l = _) ▸ p
    · exact p.trans q.symm
  refine ⟨fun m => ((z (x.t + 1)).1 0 (by omega) nofun).1.rc x m (Nat.lt_succ_self _), fun r => (z _).1.old on T (Nat.le_refl _) tw r
    (Nat.lt_trans ?_ ((Nat.div_lt_iff_lt_mul G0).1 (Nat.lt_succ_self _)))⟩
  cases r with
  | base m => obtain ⟨y, my, m⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_right nofun); exact (At.seed.get _ m).1 ▸ T.tip.2 _ (mem_ix.1 my).1
  | next _ m _ v => obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact (At.next.get _ v).1 ▸ T.tip.2 b mb
omit on nd T in
/-- Pins the adversary: under headers that are all false, any server's session is stored, whether or not it owes rows. -/
theorem StoredT.any {ow} (g : StoredT o P Hs X au vr k G dg bs 0 a) (e : X.SyncT o P Hs au vr G dg ow s a a') : StoredT o P Hs X au vr k G dg bs 0 a' :=
  g.sess ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun x t u v => by
    cases r : x.rx
    · cases v r
    · rw [← al t, ← al s.tip]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul G0).2 (u r)))))⟩ e
/-- exactT with no step counter in the statement -/
theorem sessionT_ends (g : StoredT o P Hs X au vr k G dg bs tr a) : let Run := X.SyncT o P Hs au vr G dg false (X.indexH o P G dg k tip bs []) (X.backH o P Hs au vr G tr a)
    (∃ a', Run a') ∧ ∀ a', Run a' → (∀ x, x ∈ a'.S ↔ RcO o P Hs X k au vr bs x) ∨ ∃ w l, a.seen[w]? = some l ∧ l ≠ X.lists o P G bs w ∧ dg l = dg (X.lists o P G bs w) :=
  let ⟨a', e, p⟩ := exactT on nd G0 al T g; ⟨⟨a', .of e⟩, fun _ r => (SyncT.of e).det r ▸ p⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.exactT
