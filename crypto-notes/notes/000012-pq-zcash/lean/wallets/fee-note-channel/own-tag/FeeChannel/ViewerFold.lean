import FeeChannel.ListAdvice
/-! List mode for a holder of ivk alone (ik, pkOf), windows of one block, as a fold. Sessions may run on ANY blocks (fake headers too) and stop at the first owed block. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
/-- a block as read: its lists (the wallet keeps the digest), receipts, watches that were hit -/
structure Bv (W : Type) where
  lst : Lst
  (got hit : List (Rwf W × GoF W) := [])
namespace FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (ik : W) (pkOf : Nat → W) (dg : Lst → W)
def passV (r : Nat × Nat) : Bool := (range (X.q ik)).any fun i => r.2 == X.tag o (X.tagKey o ik i) r.1
/-- advice is newest first; block a.length comes next -/
def stepV (s : SrvL W) (a : List (Bv W)) : Option (Bv W) := let w := a.length
  (s.lst w).bind fun l => (s.pl w).bind fun p => (((l.zipIdx.filter (X.passV o ik ·.1)).mapM (s.ent w ·.2)).filter fun ys =>
    cks P [(123, ys.map X.row == l.filter (X.passV o ik)), (124, ys.Nodup), (125, ys.all (·.1.1 == w))]).bind fun ys =>
  (((a.flatMap (·.got)).filter fun x => !(a.flatMap (·.hit)).contains x && (0 < x.2.x && w / P.E ≤ endE x.2.x)).mapM fun x =>
    (X.tryL o P 1 s (X.cut 8 (Hs.Nf (val o) (X.mkB o P x.2 (x.1.2.A o)) (.ofNat (w / P.E)))) (w, p)).map fun r => (r.filter (X.hits o P Hs x)).map (x, ·)).map fun hs =>
  ⟨(l, p), (ys.flatMap fun y => ((range (X.q ik)).filterMap (X.recv o P ik pkOf y.1.2 y.2.1)).map (y.1, ·)) ++
    hs.flatten.filterMap fun y => (X.thin o P y.1.2 y.2.2).map (y.2, ·), hs.flatten.map (·.1)⟩
def runV (s : SrvL W) : Nat → List (Bv W) → List (Bv W)
  | 0, a => a | n + 1, a => (X.stepV o P Hs ik pkOf s a).elim a fun e => runV s n (e :: a)
/-- the blocks below the first digest that differs; below a fork -/
def stand (d : Nat → W) : List (Bv W) → List (Bv W)
  | [] => [] | e :: a => if (stand d a).length = a.length ∧ dg e.lst = d a.length then e :: a else stand d a
def backV (h : Nat) : List (Bv W) → List (Bv W)
  | [] => [] | e :: a => if a.length < h then e :: a else backV h a
def syncV (s : SrvL W) (a : List (Bv W)) : List (Bv W) := X.runV o P Hs ik pkOf s (s.tip - (stand dg s.dig a).length) (stand dg s.dig a)
/-- what holds of block e above a, on rows vs: facts and marks rest on rows; read on the true lists it lacks nothing -/
structure BlkV (vs : List (Rwf W)) (a : List (Bv W)) (e : Bv W) : Prop where
  got : ∀ y ∈ e.got, y.1 ∈ vs ∧ y.1.1 = a.length ∧ (y.2 ∈ X.incoming o P ik pkOf y.1.2 ∨ ∃ x ∈ a.flatMap (·.got), X.hits o P Hs x y.1 = true ∧ X.thin o P x.2 y.1.2 = some y.2)
  hit : ∀ x ∈ e.hit, ∃ b ∈ vs, b.1 = a.length ∧ X.hits o P Hs x b = true
  all : e.lst = X.lists o P 1 vs a.length → ∀ b ∈ vs, b.1 = a.length → ∀ g, (g ∈ X.incoming o P ik pkOf b.2 ∨
    ∃ x ∈ a.flatMap (·.got), x ∉ a.flatMap (·.hit) ∧ X.hits o P Hs x b = true ∧ X.thin o P x.2 b.2 = some g) → (b, g) ∈ e.got
def OkV (vs : List (Rwf W)) (a : List (Bv W)) : Prop := ∀ e r, e :: r <:+ a → BlkV o P Hs X ik pkOf vs r e
/-- vs: the rows under the headers shown, valid or not. -/
inductive StoredV : List (Rwf W) → List (Bv W) → Prop
  | born {vs} (l : List Lst) : (∀ b ∈ vs, b.1 < l.length → X.incoming o P ik pkOf b.2 = []) → StoredV vs (l.map ({ lst := · }))
  | sess {vs a s} : StoredV vs a → (∀ w i y, s.ent w i = some y → y ∈ X.ix o vs) → (∀ w i b, s.at0 w i = some b → b ∈ vs) → StoredV vs (X.syncV o P Hs ik pkOf dg s a)
  | fork {vs a h vs'} : StoredV vs a → vs.filter (·.1 < h) = vs'.filter (·.1 < h) → StoredV vs' (backV h a)
/-- of the true chain: hits on a receipt lie above it, in one row -/
structure TdV (tip : Nat) (bs : List (Rwf W)) : Prop where
  so : bs.Pairwise (·.1 ≤ ·.1)
  nd : bs.Nodup
  tip : ∀ b ∈ bs, b.1 < tip
  one : ∀ x ∈ X.walk o P Hs (X.incoming o P ik pkOf) bs, ∀ b ∈ bs, X.hits o P Hs x b = true → x.1.1 < b.1 ∧ ∀ b' ∈ bs, X.hits o P Hs x b' = true → b = b'
variable {o P Hs X ik pkOf dg} {vs bs : List (Rwf W)} {a : List (Bv W)} {s : SrvL W} {tip : Nat}
theorem stand_suf {d} : stand dg d a <:+ a ∧ ∀ e r, e :: r <:+ stand dg d a → dg e.lst = d r.length := by
  induction a with
  | nil => exact ⟨suffix_rfl, by simp [stand]⟩
  | cons x a ih =>
    unfold stand; split
    · next t => exact ⟨suffix_rfl, fun e r u => (suffix_cons_iff.1 u).elim (fun v => by cases v; exact t.2) fun v => ih.2 e r ((ih.1.eq_of_length t.1).symm ▸ v)⟩
    · exact ⟨ih.1.trans (suffix_cons ..), ih.2⟩
theorem back_suf {h} : backV h a <:+ a ∧ (backV h a).length ≤ h := by
  induction a with
  | nil => exact ⟨suffix_rfl, Nat.zero_le _⟩
  | cons x a ih => unfold backV; split; exact ⟨suffix_rfl, ‹_›⟩; exact ⟨ih.1.trans (suffix_cons ..), ih.2⟩
variable (on : ∀ c, P.off c = false)
include on
theorem step_ok (h1 : ∀ w i y, s.ent w i = some y → y ∈ X.ix o vs) (h2 : ∀ w i b, s.at0 w i = some b → b ∈ vs) {e} (h : X.stepV o P Hs ik pkOf s a = some e) :
    BlkV o P Hs X ik pkOf vs a e ∧ s.lst a.length = some e.lst.1 ∧ s.pl a.length = some e.lst.2 := by
  simp only [stepV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, cks_cons on, beq_iff_eq, decide_eq_true_eq, all_eq_true] at h
  obtain ⟨l, el, p, ep, ys, ⟨ey, t1, t2, t3, _⟩, hs, eh, rfl⟩ := h
  have iy {y} (m : y ∈ ys) : y ∈ X.ix o vs := let ⟨_, _, u⟩ := ((Sys.mapM_mem ey).2 y).1 m; h1 _ _ _ u
  have tr {k r} (u : X.tryL o P 1 s k (a.length, p) = some r) : r.Nodup ∧ r.length = (p.filter (· == k)).length ∧
      ∀ b ∈ r, b ∈ vs.filter (X.listed 1 a.length) ∧ (X.prn o P b == k) = true := by
    simp only [tryL, Option.filter_eq_some_iff, cks_cons on, all_eq_true, decide_eq_true_eq] at u
    obtain ⟨u, a, b, c, _⟩ := u
    refine ⟨b, (Sys.mapM_mem u).1.trans ?_, fun z m => ⟨mem_filter.2 ⟨let ⟨_, _, v⟩ := ((Sys.mapM_mem u).2 z).1 m; h2 _ _ _ v, c z m⟩, a z m⟩⟩
    conv => rhs; rw [← zipIdx_map_fst 0 p, filter_map, length_map]
    rfl
  have ih {y} (m : y ∈ hs.flatten) : y.1 ∈ a.flatMap (·.got) ∧ y.2 ∈ vs ∧ y.2.1 = a.length ∧ X.hits o P Hs y.1 y.2 = true := by
    obtain ⟨_, u, m⟩ := mem_flatten.1 m
    obtain ⟨x, mx, v⟩ := ((Sys.mapM_mem eh).2 _).1 u
    obtain ⟨r, v1, rfl⟩ := Option.map_eq_some_iff.1 v
    obtain ⟨b, mb, rfl⟩ := mem_map.1 m
    obtain ⟨c, d⟩ := mem_filter.1 ((tr v1).2.2 b (mem_filter.1 mb).1).1
    exact ⟨(mem_filter.1 mx).1, c, by simpa using (Bool.and_eq_true_iff.1 d).1, (mem_filter.1 mb).2⟩
  refine ⟨⟨forall_mem_append.2 ⟨fun y m => ?_, fun y m => ?_⟩, forall_mem_map.2 fun y m => ⟨_, (ih m).2⟩, fun e b mb hb g k => mem_append.2 (k.imp (fun k => ?_) fun ⟨x, x1, x2, u, t⟩ => ?_)⟩, el, ep⟩
  · obtain ⟨z, mz, m⟩ := mem_flatMap.1 m; obtain ⟨g, mg, rfl⟩ := mem_map.1 m
    exact ⟨(mem_ix.1 (iy mz)).1, t3 z mz, .inl (mem_flatMap.2 ⟨_, fst_mem_of_mem_zipIdx (mem_ix.1 (iy mz)).2, mg⟩)⟩
  · obtain ⟨z, mz, m⟩ := mem_filterMap.1 m; obtain ⟨g, mg, rfl⟩ := Option.map_eq_some_iff.1 m
    exact let ⟨c, d, e, f⟩ := ih mz; ⟨d, e, .inr ⟨_, c, f, mg⟩⟩
  · obtain ⟨y, my, k⟩ := mem_flatMap.1 k
    obtain ⟨i, ei⟩ := getElem?_of_mem my
    obtain ⟨j, mj, r⟩ := mem_filterMap.1 k
    have ps {u} (v : u ∈ ys) : X.passV o ik (X.row u) = true := (mem_filter.1 (t1 ▸ mem_map_of_mem v)).2
    rw [show l = _ from congrArg Prod.fst e, lists, filter_map] at t1
    exact mem_flatMap.2 ⟨(b, y, i), cover (L := X.win o 1 vs a.length) (p := X.passV o ik ∘ X.row) t2 (fun u v => ⟨mem_filter.2 ⟨iy v, by simp [t3 u v]⟩, ps v⟩) (by simpa using congrArg length t1)
      (mem_filter.2 ⟨mem_ix.2 ⟨mb, mem_zipIdx_iff_getElem?.2 ei⟩, by simp [hb]⟩) (any_eq_true.2 ⟨j, mj, beq_iff_eq.2 (recv_some on r).2.2.2⟩), mem_map_of_mem k⟩
  · have u' := u
    simp only [hits, leads, on, hb, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at u'
    have mx := (mem_filter (p := fun x : Rwf W × GoF W => !(a.flatMap (·.hit)).contains x && (0 < x.2.x && a.length / P.E ≤ endE x.2.x))).2
      ⟨x1, Bool.and_eq_true_iff.2 ⟨by simpa only [Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] using x2, Bool.and_eq_true_iff.2 u'.1⟩⟩
    obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.1 (Option.isSome_of_eq_some eh) _ mx)
    obtain ⟨r, v1, rfl⟩ := Option.map_eq_some_iff.1 v
    obtain ⟨r1, r2, r3⟩ := tr v1
    have := cover r1 r3 (by rw [r2, show p = _ from congrArg Prod.snd e, lists, filter_map, length_map]; rfl) (mem_filter.2 ⟨mb, by simp [listed, hb, u'.2.1]⟩)
      (beq_iff_eq.2 (by rw [prn, headD_eq_head?_getD, u'.2.2]; rfl))
    exact mem_filterMap.2 ⟨(x, b), mem_flatten.2 ⟨_, ((Sys.mapM_mem eh).2 _).2 ⟨x, mx, v⟩, mem_map_of_mem (mem_filter.2 ⟨this, u⟩)⟩, by rw [t]; rfl⟩
omit on in
theorem run_ind {Q : List (Bv W) → Bv W → Prop} (k : ∀ a e, X.stepV o P Hs ik pkOf s a = some e → Q a e) {n} (h : ∀ e r, e :: r <:+ a → Q r e) :
    (∀ e r, e :: r <:+ X.runV o P Hs ik pkOf s n a → Q r e) ∧ ((∀ a, (X.stepV o P Hs ik pkOf s a).isSome = true) → (X.runV o P Hs ik pkOf s n a).length = a.length + n) := by
  induction n generalizing a with
  | zero => exact ⟨h, fun _ => rfl⟩
  | succ n ih =>
    unfold runV
    cases t : X.stepV o P Hs ik pkOf s a with
    | none => exact ⟨h, fun u => by have := u a; rw [t] at this; cases this⟩
    | some x => exact (ih (a := x :: a) fun e r u => (suffix_cons_iff.1 u).elim (fun v => by cases v; exact k _ _ t) (h e r)).imp_right fun v u => (v u).trans (by simp; omega)
theorem StoredV.ok (h : StoredV o P Hs X ik pkOf dg vs a) : OkV o P Hs X ik pkOf vs a := by
  induction h with
  | born l k =>
    intro e r u
    have z : ∀ x ∈ e :: r, x.got = [] ∧ x.hit = [] := fun x m => by obtain ⟨_, _, rfl⟩ := mem_map.1 (u.subset m); exact ⟨rfl, rfl⟩
    refine ⟨(z e (.head _)).1 ▸ nofun, (z e (.head _)).2 ▸ nofun, fun _ b mb hb g t => t.elim (fun t => ?_) fun ⟨x, t, _⟩ => ?_⟩
    · rw [k b mb (by have := u.length_le; simp at this; omega)] at t; cases t
    · obtain ⟨y, my, t⟩ := mem_flatMap.1 t; rw [(z y (.tail _ my)).1] at t; cases t
  | sess _ h1 h2 ih => exact (run_ind (fun _ _ t => (step_ok on h1 h2 t).1) fun e r u => ih e r (u.trans stand_suf.1)).1
  | @fork vs a h vs' _ t ih =>
    intro e r u
    have l : r.length < h := Nat.le_trans u.length_le back_suf.2
    have eb (b : Rwf W) (q : b.1 = r.length) : b ∈ vs ↔ b ∈ vs' := by simpa [q, l] using congrArg (b ∈ ·) t
    have l1 : r.length < h / 1 := by simpa using l
    obtain ⟨k1, k2, k3⟩ := ih e r (u.trans back_suf.1)
    exact ⟨fun y m => let ⟨p, q, v⟩ := k1 y m; ⟨(eb _ q).1 p, q, v⟩, fun y m => let ⟨b, p, q, v⟩ := k2 y m; ⟨b, (eb _ q).1 p, q, v⟩,
      fun v b mb q => k3 (by rw [v, ← lists_cut Nat.one_pos l1, ← t, lists_cut Nat.one_pos l1]) b ((eb _ q).2 mb) q⟩
omit on in
/-- SOUND: once the headers are the true ones, stored receipts are the block reader's -/
theorem OkV.sound (so : bs.Pairwise (·.1 ≤ ·.1)) (k : OkV o P Hs X ik pkOf bs a) : ∀ y ∈ a.flatMap (·.got), y.1.1 < a.length ∧ y ∈ X.walk o P Hs (X.incoming o P ik pkOf) bs := by
  induction a with
  | nil => nofun
  | cons e r ih =>
    have ih := ih fun x y u => k x y (u.trans (suffix_cons ..))
    refine forall_mem_append.2 ⟨fun y m => ?_, fun y m => (ih y m).imp_left Nat.lt_succ_of_lt⟩
    obtain ⟨p, q, t⟩ := (k e r suffix_rfl).got y m
    exact ⟨q ▸ Nat.lt_succ_self _, t.elim (walk_fat p) fun ⟨x, u, v, w⟩ => walk_next so (ih x u).2 p (q ▸ (ih x u).1) v w⟩
omit on in
theorem OkV.whole (T : TdV o P Hs X ik pkOf tip bs) (k : OkV o P Hs X ik pkOf bs a) (l : tip ≤ a.length) (t : ∀ e r, e :: r <:+ a → e.lst = X.lists o P 1 bs r.length) :
    ∀ y ∈ X.walk o P Hs (X.incoming o P ik pkOf) bs, y ∈ a.flatMap (·.got) := by
  have at' {b} (m : b ∈ bs) : ∃ p e r, a = p ++ e :: r ∧ b.1 = r.length := by
    have := T.tip b m
    exact ⟨_, _, _, (take_append_drop (a.length - b.1 - 1) a).symm.trans (by rw [drop_eq_getElem_cons (by omega)]), by simp; omega⟩
  refine walk_ind (fun b m g e => ?_) fun x mx b m u g e => ?_ <;> obtain ⟨p, z, r, rfl, q⟩ := at' m <;>
    refine mem_flatMap.2 ⟨z, by simp, (k z r (suffix_append ..)).all (t z r (suffix_append ..)) b m q g ?_⟩
  · exact .inl e
  obtain ⟨lt, one⟩ := T.one x (k.sound T.so x mx).2 b m u
  refine .inr ⟨x, ?_, fun v => ?_, u, e⟩
  · rw [append_cons, flatMap_append] at mx
    refine (mem_append.1 mx).resolve_left fun v => ?_
    obtain ⟨y, my, v⟩ := mem_flatMap.1 v
    obtain ⟨c, d, f⟩ := append_of_mem my
    have := ((k y (d ++ r) ⟨c, by rw [append_cons p, f]; simp⟩).got x v).2.1
    simp at this; omega
  · obtain ⟨y, my, v1⟩ := mem_flatMap.1 v
    obtain ⟨c, d, rfl⟩ := append_of_mem my
    obtain ⟨b', m', q', u'⟩ := (k y d ⟨p ++ z :: c, by simp⟩).hit x v1
    cases one b' m' u'; simp at q; omega
/-- EXACT for ivk. After sessions on any blocks and lists, and forks, one session on the true tables holds the block reader's receipts, no more and no less,
    or a list once served collides with the true one. -/
theorem exactV {ms} (h : StoredV o P Hs X ik pkOf dg bs a) (T : TdV o P Hs X ik pkOf tip bs) :
    (∀ y, y ∈ (X.syncV o P Hs ik pkOf dg (X.indexL o P 1 dg tip bs ms) a).flatMap (·.got) ↔ y ∈ X.walk o P Hs (X.incoming o P ik pkOf) bs) ∨
    ∃ e r, e :: r <:+ a ∧ e.lst ≠ X.lists o P 1 bs r.length ∧ dg e.lst = dg (X.lists o P 1 bs r.length) := Classical.or_iff_not_imp_right.2 fun n => by
  have h1 : ∀ w i y, (X.indexL o P 1 dg tip bs ms).ent w i = some y → y ∈ X.ix o bs := fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1
  have h2 : ∀ w i b, (X.indexL o P 1 dg tip bs ms).at0 w i = some b → b ∈ bs := fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1
  have k := (h.sess h1 h2).ok on
  obtain ⟨p1, p2⟩ := run_ind (Hs := Hs) (ik := ik) (pkOf := pkOf) (n := tip - (stand dg (X.indexL o P 1 dg tip bs ms).dig a).length) (Q := fun r e => e.lst = X.lists o P 1 bs r.length)
    (fun _ _ t => let ⟨_, u, v⟩ := step_ok on h1 h2 t; Prod.ext (Option.some.inj u).symm (Option.some.inj v).symm)
    fun e r u => Classical.not_not.1 fun z => n ⟨e, r, u.trans stand_suf.1, z, (stand_suf (d := (X.indexL o P 1 dg tip bs ms).dig)).2 e r u⟩
  refine fun y => ⟨fun m => (k.sound T.so y m).2, k.whole T (Nat.le_trans (by omega) (Nat.le_of_eq (p2 fun r => ?_).symm)) p1 y⟩
  have nw : (X.win o 1 bs r.length).Nodup := (nodup_flatMap.2 ⟨fun _ _ => (Nodup.of_map Prod.snd (by rw [zipIdx_map_snd]; exact nodup_range')).map fun _ _ e => (Prod.mk.inj e).2,
    T.nd.imp fun q _ u v => by obtain ⟨_, _, rfl⟩ := mem_map.1 u; obtain ⟨_, _, e⟩ := mem_map.1 v; exact q (Prod.mk.inj e).1.symm⟩).filter _
  simp only [stepV, indexL, index, Option.bind_some]
  rw [pick_true, Option.filter_some, ite_eq_left (by
    simp only [cks_cons on, filter_map, beq_self_eq_true, nw.filter, decide_true, cks_nil, all_eq_true, true_and, and_true]
    exact fun y m => by simpa using (mem_filter.1 (mem_filter.1 m).1).2), Option.bind_some, Option.isSome_map]
  refine Sys.mapM_all.2 fun x _ => Option.isSome_map.trans ?_
  rw [tryL]; generalize X.cut 8 _ = p
  erw [pick_true (f := X.prn o P) (L := bs.filter (X.listed 1 r.length)) (p := (· == p))]
  simp only [Option.isSome_filter, Option.any_some, cks_cons on, all_eq_true, (T.nd.filter _).filter, decide_true, cks_nil, true_and, and_true]
  exact ⟨fun b v => (mem_filter.1 v).2, fun b v => (mem_filter.1 (mem_filter.1 v).1).2⟩
omit on
variable (o P Hs X ik pkOf) in
def viewC (N : W → U → List (Safe.Call W)) (ch : List (Blk W)) : List (Safe.Call W) :=
  (X.walk o P Hs (X.incoming o P ik pkOf) (rows ch)).flatMap fun x => nfsC o N (ch.length / P.E + 1) (mkA o X x.2 (x.1.2.A o))
theorem tdV {D Sg lv vs Z M ch} {Fm : Fam o P Hs} (c : Cx o P D) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch)
    (k : viewC o P Hs X ik pkOf (Fm.N 0).nfC ch ⊆ D) : TdV o P Hs X ik pkOf ch.length (rows ch) := by
  refine ⟨er ▸ pairwise_map.2 H.sorted, .of_map (·.2.m o P) (by rw [← er, map_map]; exact (H.ledger c).oneTx), fun _ => rows_lt, fun x mx b m u => ?_⟩
  have sp {b} (m : b ∈ rows ch) (u : X.hits o P Hs x b = true) := spend_of c H er (fun _ v => k (mem_flatMap.2 ⟨x, mx, v⟩)) m
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (rows_lt m)))) (by
      have := Sys.hit_files (hits_hit (au := ik) (vr := ik) u)
      simp only [sys, mkB, mkOf, Safe.u_on c.ok.on] at this; exact this)
  obtain ⟨z, mz, rfl, w, mw, v, e⟩ := sp m u
  refine ⟨?_, fun b' m' u' => ?_⟩
  · obtain ⟨_, t, r⟩ := walk_append (o := o) (P := P) (Hs := Hs) (X := X) (fat := X.incoming o P ik pkOf) (l := []) (l' := rows ch)
    obtain ⟨y, my, ey⟩ := mem_map.1 (er ▸ r x (by rw [nil_append] at t; rw [t] at mx; exact mx))
    obtain ⟨i, l, n', md', _, _, _, f, _⟩ := H.birth c (H.body z mz).1 (H.body z mz).2 mw
    simp only [mkA, cons.injEq, and_true, ← ey] at e ⊢
    exact H.madeT c md' (.inl ⟨y, my, rfl, mem_append_right _ (.head _)⟩) (f.trans e.2.2.2.symm) ▸ l
  · obtain ⟨z', mz', rfl, w', mw', v', _⟩ := sp m' u'
    have := congrArg (Note.cm o) (H.same_note c (H.body z mz).1 (H.body z mz).2 (H.body z' mz').1 (H.body z' mz').2 mw mw' (.inr (v.trans v'.symm)))
    rw [note_cm (mem_filter.1 mw).2, note_cm (mem_filter.1 mw').2] at this
    rw [H.same c mz mz' ⟨_, mem_append_left _ (mem_map_of_mem mw), mem_append_left _ (mem_map.2 ⟨_, mw', this.symm⟩)⟩]
end FeePay
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.FeePay.exactV
#print axioms LedgerRules.ChainCircuits.FeePay.tdV
