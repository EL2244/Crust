import FeeChannel.HeadBodies
/-! Sessions on heads against servers on ANY blocks. bs is the final valid chain; tr is the height below which the wallet's headers are the chain's headers. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (k G : Nat) (dg : Lst → W) (cap : Ft W → Nat)
  (bs : List (Rwf W)) (ms : Ms W)
def curH (w h : Nat) (x : Ft W) : Nat := if x.rx then w * G else min h (cap x)
def OkH (tr : Nat) (a : WalH W) : Prop := ∀ w, w * G ≤ tr → (∀ u < w, a.seen[u]? = some (X.lists o P G bs u)) →
  (X.sysH o P Hs au vr).GoodT (fun x r => r.t < curH G cap w (min a.h (P.x tr * P.E)) x) tr (baseH o P X au vr k bs ms) (bs.map (vw o P X k)) a.S a.dead ∧
  ∀ y ∈ X.ix o bs, y.1.1 < w * G → seedH o P X au vr k y ⊆ a.S
/-- What a path proves under a true header is true. Absence is true in files under true headers, below the cursor h that is stored. All else is free. -/
structure SessH (tr : Nat) (s : SrvH W) (lazy : Ft W → Nat → Bool) (up : Ft W → Nat) (h : Nat) : Prop where
  ent : ∀ w i y, s.ent w i = some y → y.1.t < tr → ∃ z ∈ X.ix o bs, (X.hed o z.1, z.2.1.1, z.2.2) = y
  at0 : ∀ w i y, s.at0 w i = some y → y.t < tr → ∃ b ∈ bs, X.hed o b = y
  nf : ∀ f w y, s.nf f w = some (some y) → y.2.t < tr → ∃ b ∈ bs, X.hed o b = y.2 ∧ y.1 ∈ filed P b
  cel : ∀ A p y, s.cel A p = some y → y.1 < tr → ∃ b ∈ bs, b.2.A o = A ∧ b.2.at p = y.2
  own : ∀ A y, s.own A = some y → y.1 < tr → ∃ b ∈ bs, b.2.A o = A ∧ ((X.ents o b.2.toHd).take k).map (·.1) = y.2
  mints : ∀ m ∈ s.mints, m.1 < tr → m ∈ ms
  abs : ∀ f w, s.nf f w = some none → ∀ b ∈ bs, b.1 / P.E = f → b.1 < min h (P.x tr * P.E) → w ∉ filed P b
  lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E
  up : ∀ x t, (x.rx = true → t < (s.tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up x
inductive StoredH : Nat → WalH W → Prop
  | born {tr h l} : (∀ y ∈ X.ix o bs, y.1.1 < l.length * G → seedH o P X au vr k y = []) → StoredH tr ⟨⟨h, [], []⟩, l⟩
  | sess {tr a a' s lazy up h} : StoredH tr a → SessH o P X k G cap bs ms tr s lazy up h → X.SyncH o P Hs au vr G dg cap lazy up h s a a' → StoredH tr a'
  | owed {tr a a' s lazy up} : StoredH tr a → SessH o P X k G cap bs ms tr s lazy up 0 → X.SyncO o P Hs au vr G dg cap lazy up s a a' → StoredH tr a'
  | feed {tr a l} : StoredH tr a → (∀ x ∈ l, x.rx = false ∧ (x.t < tr → RcH o P Hs X au vr k bs ms x)) → StoredH tr (feed l a)
  | fork {tr a h tr'} : StoredH tr a → min tr' h ≤ tr → StoredH tr' (X.backH o P Hs au vr G h a)
variable {o P Hs X au vr k G dg cap bs ms} {b : Rwf W} {a : WalH W} {tip tr : Nat} {s : SrvH W} {lazy up h}
local notation "YH" => FeePay.sysH o P Hs X au vr
local notation "V" => vw o P X k
theorem SyncH.of {a'} (e : X.syncH o P Hs au vr G dg cap lazy up h s a = some a') : X.SyncH o P Hs au vr G dg cap lazy up h s a a' :=
  let ⟨rs, p, e⟩ := Option.bind_eq_some_iff.1 e; let ⟨v, q, e⟩ := Option.map_eq_some_iff.1 e; ⟨rs, p, v, Sys.Loop.of q, e⟩
theorem SyncO.of {a'} (e : X.syncO o P Hs au vr G dg cap lazy up s a = some a') : X.SyncO o P Hs au vr G dg cap lazy up s a a' :=
  let ⟨v, q, e⟩ := Option.map_eq_some_iff.1 e; ⟨v, Sys.Loop.of q, e⟩
theorem SyncH.det {b c} (p : X.SyncH o P Hs au vr G dg cap lazy up h s a b) (q : X.SyncH o P Hs au vr G dg cap lazy up h s a c) : b = c := by
  obtain ⟨_, e, _, r, rfl⟩ := p; obtain ⟨_, e', _, r', rfl⟩ := q
  cases e.symm.trans e'; cases Sys.Loop.det r r'; rfl
theorem lowest_some {l : List (Hed W)} {y} (m : y ∈ l) : ∃ c, lowest l = some c ∧ c.t ≤ y.t := by
  have : ∃ c ∈ l, ∀ z ∈ l, c.t ≤ z.t := by
    generalize e : y.t = n
    induction n using Nat.strongRecOn generalizing y with
    | _ n ih => exact (Classical.em _).elim (⟨y, m, ·⟩) fun u => by
                  simp only [not_forall, Nat.not_le] at u; obtain ⟨z, a, l⟩ := u; exact ih _ (e ▸ l) a rfl
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (show (lowest l).isSome = true from find?_isSome.2 (by simpa using this))
  have e' := find?_some (p := fun b : Hed W => l.all (b.t ≤ ·.t)) e
  exact ⟨c, e, of_decide_eq_true (all_eq_true.1 e' y m)⟩
theorem ents_non {h : Hd W} {i e} (u : (X.ents o h)[i]? = some e) : e.2 = non o (h.A o) e.1 i := by
  unfold ents at u; cases p : X.prs h <;> simp only [p, Option.toList, flatMap_nil, flatMap_singleton, getElem?_nil, getElem?_map, getElem?_zipIdx, Option.map_eq_some_iff] at u
  · cases u
  · obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := u; rw [Nat.add_comm]; rfl
theorem ents_take {h : Hd W} : (((X.ents o h).take k).map (·.1)).mapIdx (fun i e => (e, non o (h.A o) e i)) = (X.ents o h).take k :=
  ext_getElem? fun i => by
    simp only [getElem?_mapIdx, getElem?_map, getElem?_take, Option.map_map]; split; swap; rfl
    cases e : (X.ents o h)[i]?; rfl; exact congrArg some (Prod.ext rfl (ents_non e).symm)
theorem ix_non {z} (m : z ∈ X.ix o bs) : z.2.1 = (z.2.1.1, non o (z.1.2.A o) z.2.1.1 z.2.2) := Prod.ext rfl (ents_non (mem_zipIdx_iff_getElem?.1 (mem_ix.1 m).2))
theorem w0_hed : (X.hed o b).w0 P = (filed P b).head? := by rw [filed, head?_map]; rfl
theorem cert_lt {t t'} (l : t < P.x tr * P.E) (e : t' / P.E = t / P.E) : t' < tr := by
  have p : 0 < P.E := Nat.two_pow_pos _
  have := (Nat.div_lt_iff_lt_mul p).1 (e ▸ (Nat.div_lt_iff_lt_mul p).2 l); have := Nat.div_mul_le_self (tr - 1 - P.lag) P.E; unfold Par.x at *; omega
variable (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (S : SessH o P X k G cap bs ms tr s lazy up h)
include on nd S
theorem view_le {w} (m : b ∈ bs) (l : b.1 < tr) : Vle (view o P s w (X.hed o b)) (V b) := by
  refine ⟨rfl, fun p u e => ?_, fun u e => ?_⟩ <;> simp only [view, on, Bool.false_or, Option.map_eq_some_iff, Option.filter_eq_some_iff, beq_iff_eq] at e <;>
    obtain ⟨y, ⟨e, t⟩, rfl⟩ := e
  · obtain ⟨c, mc, ea, u⟩ := S.cel _ _ _ e (t ▸ l); cases inj_on_of_nodup_map nd mc m ea; exact congrArg some u
  · obtain ⟨c, mc, ea, u⟩ := S.own _ _ e (t ▸ l); cases inj_on_of_nodup_map nd mc m ea; exact congrArg some (u ▸ ents_take.symm)
variable (G0 : 0 < G)
include G0
theorem winM_some {w r} (e : X.winM o P au vr G s w = some r) : r.1.1 = w ∧ s.lst w = some r.1.2 ∧ (∀ x ∈ r.2, x.t / G = w ∧ (x.t < tr → x ∈ baseH o P X au vr k bs ms)) ∧
    ((w + 1) * G ≤ tr → r.1.2.1 = (X.lists o P G bs w).1 → ∀ y ∈ X.ix o bs, y.1.1 / G = w → seedH o P X au vr k y ⊆ r.2) := by
  simp only [winM, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, cks_cons on, beq_iff_eq, decide_eq_true_eq, all_eq_true] at e
  obtain ⟨l, a, ys, ⟨c, d, n, t, _⟩, zs, f, rfl⟩ := e
  have tu {y} (m : y ∈ ys) := let ⟨_, _, u⟩ := ((Sys.mapM_mem c).2 y).1 m; S.ent _ _ _ u
  have sd {z u} (m : z ∈ X.ix o bs) (l : z.1.1 < tr) (e : X.seedM o P au vr (view o P s au (X.hed o z.1)) (z.2.1.1, non o (z.1.2.A o) z.2.1.1 z.2.2) = some u) : seedH o P X au vr k z = u := by
    rw [← ix_non m] at e; rw [seedH, (view_le on nd S (mem_ix.1 m).1 l).seed _ _ e]; rfl
  refine ⟨rfl, a, fun x m => ?_, fun lt el y my ey x m => ?_⟩
  · obtain ⟨u, mu, m⟩ := mem_flatten.1 m
    obtain ⟨y, my, e⟩ := ((Sys.mapM_mem f).2 u).1 mu
    have tx : x.t = y.1.t := (At.seed _ e x m).1
    refine ⟨tx ▸ t y my, fun l => ?_⟩
    obtain ⟨z, mz, rfl⟩ := tu my (tx ▸ l)
    exact mem_append_left _ (mem_flatMap.2 ⟨z, mz, sd mz (tx ▸ l :) e ▸ m⟩)
  · have lw {t} (e : t / G = w) : t < tr := Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul G0).1 (e ▸ Nat.lt_succ_self _)) lt
    have rw' {z} (m : z ∈ X.ix o bs) : X.rowH o (X.hed o z.1, z.2.1.1, z.2.2) = X.row z := congrArg (fun e : Fat W × W => (X.cut 8 e.2, z.2.1.1.tau)) (ix_non m).symm
    have ps {u} (v : u ∈ ys) : X.pass o vr (X.rowH o u) = true := (mem_filter.1 (d ▸ mem_map_of_mem v)).2
    have : (X.hed o y.1, y.2.1.1, y.2.2) ∈ ys := cover (L := (X.win o G bs w).map fun y => (X.hed o y.1, y.2.1.1, y.2.2)) (p := X.pass o vr ∘ X.rowH o) n
      (fun u v => ⟨by obtain ⟨z, p, rfl⟩ := tu v (lw (t u v)); exact mem_map_of_mem (mem_filter.2 ⟨p, beq_iff_eq.2 (t _ v)⟩), ps v⟩)
      (by rw [← length_map (f := X.rowH o), d, show l.1 = _ from el, lists, ← length_map (f := X.rowH o) (as := filter _ _), ← filter_map, map_map]
          exact congrArg (fun l => (filter _ l).length) (map_congr_left fun z m => (rw' (mem_filter.1 m).1).symm))
      (mem_map_of_mem (show y ∈ X.win o G bs w from mem_filter.2 ⟨my, beq_iff_eq.2 ey⟩)) (by
        rw [seedH, seedM_vw on, Option.getD_some, mem_append, mem_ite_nil_right] at m
        exact (congrArg _ (rw' my)).trans (m.elim (fun m => let ⟨_, a, _⟩ := mem_map.1 m; seed_pass on (mem_append_left _ a)) fun m => any_eq_true.2 ⟨_, .head _, m.1⟩))
    obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.1 (Option.isSome_of_eq_some f) _ this)
    exact mem_flatten.2 ⟨u, ((Sys.mapM_mem f).2 u).2 ⟨_, this, e⟩, sd my (lw ey) e ▸ m⟩
variable (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
include al T
theorem boxH {ls loc w0 w c} (ab : ∀ f w, s.nf f w = some none → ∀ b ∈ bs, b.1 / P.E = f → b.1 < c → w ∉ filed P b) (lc : ∀ y ∈ loc, y.t < tr → ∃ b ∈ bs, X.hed o b = y) (l0 : ∀ y ∈ ls, w0 ≤ y.1 ∧ y.1 ≤ s.tip / G) (wt : w * G ≤ tr)
    (l1 : ∀ u, w0 ≤ u → u < w → (u, X.lists o P G bs u) ∈ ls) :
    (YH).BoxT (X.askH o P Hs au vr G s ls loc lazy) up (fun x => if x.rx then w0 * G else 0) (fun x r => r.t < curH G cap w (min h (P.x tr * P.E)) x ∨
      x.rx = false ∧ (lazy x (r.t / P.E) = true → r.toHed ∈ loc ∧ r.w0 P = some (X.wordF o P Hs x (r.t / P.E))) ∧ min a.h (cap x) ≤ r.t ∧ r.t < min c (P.x tr * P.E) ∧ r.t / P.E < up x)
      tr (baseH o P X au vr k bs ms) (bs.map V) := by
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
  refine ⟨fun f x r e0 => ?_, fun x r rx => forall_mem_map.2 fun b mb e0 lo cv u => ?_, fun x b y m => ?_, fun x r c => ?_⟩
  · simp only [askH, Option.filter_eq_some_iff, Option.map_eq_some_iff (f := fun l => Option.map _ (lowest _)), Option.all_some] at e0
    obtain ⟨⟨l, e, v0⟩, nx⟩ := e0
    obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 v0
    obtain ⟨my, t⟩ := mem_filter.1 (mem_of_find?_eq_some v)
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.1 t
    have t1 := beq_iff_eq.1 t1
    have : (if x.rx then w0 * G else 0) ≤ y.t ∧ (y.t < tr → ∃ b ∈ bs, X.hed o b = y ∧ (x.rx = false → X.wordF o P Hs x f ∈ filed P b)) := by
      split at e
      · next q =>
        obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨ys, m1, m2⟩ := mem_flatten.1 my
        obtain ⟨c, mc, e2⟩ := ((Sys.mapM_mem ‹mapM _ _ = some z›).2 ys).1 m1
        obtain ⟨_, p1, p2⟩ := (th e2).2.2 y m2
        exact ⟨by rw [q]; exact (Nat.le_div_iff_mul_le G0).1 (p1 ▸ (l0 c (mem_filter.1 mc).1).1),
          fun l => let ⟨b, p, e⟩ := mem_map.1 (p2 l); ⟨b, (mem_filter.1 p).1, e, fun n => by rw [n] at q; cases q⟩⟩
      · next q =>
        refine ⟨by rw [ite_eq_right q]; exact Nat.zero_le _, fun lt => ?_⟩
        split at e
        · cases e; obtain ⟨b, p, rfl⟩ := lc y (mem_filter.1 my).1 lt
          exact ⟨b, p, rfl, fun _ => mem_of_mem_head? (w0_hed.symm.trans (beq_iff_eq.1 (mem_filter.1 my).2))⟩
        · simp only [Option.map_eq_some_iff, Option.filter_eq_some_iff, on, Bool.false_or, Option.all_eq_true, Bool.and_eq_true, beq_iff_eq] at e
          obtain ⟨z, ⟨e1, e2⟩, rfl⟩ := e
          obtain ⟨c, mc, rfl⟩ := mem_map.1 my
          cases Option.mem_toList.1 mc
          exact let ⟨b, p, q, r⟩ := S.nf _ _ _ e1 lt; ⟨b, p, q, fun _ => (e2 _ rfl).1 ▸ r⟩
    refine ⟨t1, t2, this.1, fun lt => ?_⟩
    obtain ⟨b, mb, rfl, fl⟩ := this.2 lt
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 nx
    refine ⟨_, mem_map_of_mem mb, rfl, ?_, congrArg (·.getD []) (((view_le on nd S mb lt).next x z ez).trans ez.symm)⟩
    cases q : x.rx <;> simp only [sysH, q, Bool.and_eq_true, Bool.false_eq_true, ite_false, ite_true] at t2 ⊢
    · exact ⟨t2.1, contains_iff_mem.2 (t1 ▸ fl q)⟩
    · exact t2
  · simp only [askH, Option.filter_eq_some_iff, Option.map_eq_some_iff (f := fun l => Option.map _ (lowest _))] at e0
    obtain ⟨⟨l, e, rfl⟩, _⟩ := e0
    have u2 := Sys.hit_files u
    suffices ∃ c ∈ bs, X.hed o c ∈ l ∧ c.1 < tr ∧ c.1 / P.E = b.1 / P.E ∧ x.t < c.1 ∧ (x.rx = true → c = b) by
      obtain ⟨c, _, m, lt, ep, od, q⟩ := this
      obtain ⟨d, e, le⟩ := lowest_some ((mem_filter (p := fun y : Hed W => y.t / P.E == b.1 / P.E && (YH).files x (view o P s (X.wordF o P Hs x (b.1 / P.E)) y))).2
        ⟨m, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 ep, by
          cases r : x.rx <;> simp only [sysH, id, r, Bool.and_eq_true, Bool.false_eq_true, ite_false, ite_true] at u2 ⊢
          · exact ⟨Bool.or_eq_true_iff.2 (.inr (decide_eq_true od)), beq_iff_eq.2 (congrArg _ ep)⟩
          · exact q r ▸ u2⟩⟩)
      exact ⟨_, Option.mem_map_of_mem _ e, Nat.lt_of_le_of_lt le lt⟩
    have od : x.t < b.1 := (neat (k := k) on T).ord x _ u2
    cases q : x.rx <;> simp only [q, curH, sysH, id, Bool.and_eq_true, Bool.false_eq_true, ite_false, ite_true, true_and, false_and, or_false, Bool.true_eq_false] at e lo cv u2
    · by_cases z : lazy x ((V b).t / P.E) = true
      · cases (ite_eq_left z).symm.trans e
        obtain c | c := cv
        · have := S.lz x _ z; have := Nat.div_mul_le_self (V b).t P.E; omega
        · exact ⟨b, mb, mem_filter.2 ((c.1 z).imp_right beq_iff_eq.2), cert_lt (Nat.lt_min.1 c.2.2.1).2 rfl, rfl, od, nofun⟩
      · replace e := (ite_eq_right z).symm.trans e
        have c := cv.imp (Nat.lt_min.1 · |>.1) (Nat.lt_min.1 ·.2.2.1)
        simp only [Option.map_eq_some_iff, Option.filter_eq_some_iff, on, Bool.false_or, Option.all_eq_true, Bool.and_eq_true, beq_iff_eq] at e
        obtain ⟨_ | y, ⟨e1, e2⟩, rfl⟩ := e
        · exact (c.elim (S.abs _ _ e1 b mb rfl) (ab _ _ e1 b mb rfl ·.1) (contains_iff_mem.1 u2.2)).elim
        obtain ⟨e2, e3⟩ := e2 y rfl
        have lt := cert_lt (c.elim (Nat.lt_min.1 · |>.2) (·.2)) e3
        obtain ⟨d, md, ed, fd⟩ := S.nf _ _ _ e1 lt
        rw [← ed] at lt e3
        refine ⟨d, md, mem_singleton.2 ed, lt, e3, ?_, nofun⟩
        obtain ⟨x, r, rfl⟩ | ⟨_, _, _, rfl⟩ := rcH_sound on rx; swap; cases u
        exact (ft_key x).2.1 ▸ T.above x r d md (contains_iff_mem.2 (by rw [← (ft_key x).1, show d.1 / P.E = _ from e3]; rw [e2] at fd; exact fd))
    · obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e
      have e : mapM _ _ = some z := ‹_›
      have c := (Nat.div_lt_iff_lt_mul G0).2 cv
      have my := (mem_filter (p := fun y : Nat × Lst => y.1 * G / P.E == b.1 / P.E)).2 ⟨l1 _ ((Nat.le_div_iff_mul_le G0).2 lo) c, beq_iff_eq.2 (al b.1)⟩
      obtain ⟨ys, v⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.1 (Option.isSome_of_eq_some e) _ my)
      obtain ⟨t1, t2, t3⟩ := th v
      simp only [lead0, Bool.and_eq_true, beq_iff_eq] at u2
      refine ⟨b, mb, mem_flatten.2 ⟨ys, ((Sys.mapM_mem e).2 _).2 ⟨_, my, v⟩, cover t1 (fun y m => ⟨(t3 y m).2.2 (Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul G0).1 ((t3 y m).2.1 ▸ c)) wt),
        (t3 y m).1⟩) ?_ (mem_map_of_mem (mem_filter.2 ⟨mb, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, u2.2.1⟩⟩))
        (beq_iff_eq.2 (congrArg (fun y => X.cut 8 (Option.getD y _)) u2.2.2))⟩, Nat.lt_of_lt_of_le cv wt, rfl, od, fun _ => rfl⟩
      simp only [t2, lists, filter_map, length_map, Function.comp_def, w0_hed, prn, headD_eq_head?_getD]
  · show (if y.rx then _ else _) ≤ if x.rx then _ else _
    split; rw [(At.next.get y m).2 ‹_›]; exact Nat.le_refl _; exact Nat.zero_le _
  · refine c.elim (fun c => ?_) fun c => ⟨cert_lt (Nat.lt_min.1 c.2.2.2.1).2 rfl, fun _ => c.2.2.2.2⟩
    unfold curH at c; split at c
    · next q => exact ⟨Nat.lt_of_lt_of_le c wt, fun l => S.up x _ (fun _ => (Nat.div_lt_iff_lt_mul G0).1 (Nat.lt_succ_of_le
        (l0 _ (l1 _ ((Nat.le_div_iff_mul_le G0).2 (by rw [ite_eq_left q] at l; exact l)) ((Nat.div_lt_iff_lt_mul G0).2 c))).2)) fun n => by rw [n] at q; cases q⟩
    · next q => exact ⟨cert_lt (P := P) (t := r.t) (by omega) rfl, fun _ => S.up x _ (fun n => (q n).elim) fun _ => show r.t < _ by omega⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.boxH
#print axioms LedgerRules.ChainCircuits.FeePay.winM_some
