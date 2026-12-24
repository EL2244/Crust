import FeeChannel.LightSync
/-! On a witnessed chain the light record is tidy, its receipts are the block reader's, and it holds the payer's side but for gifts. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (X : FeePay W) (au vr : W)
def mkA (g : GoF W) (A : W) : List W := [nkB o g.l (X.cm o g) g.x, g.l.h, F o g.l.K 5 [X.cm o g, o.num g.x], A]
def nfsC (N : W → U → List (Safe.Call W)) (J : Nat) (xs : List W) : List (Safe.Call W) := (DomainTagNumber.mk, xs) :: (range J).flatMap fun f => N (o.H DomainTagNumber.mk xs) (.ofNat f)
variable (Hs) in
abbrev snd (bs : List (Rwf W)) := X.walk o P Hs (X.outgoing o P (X.ovk o vr)) bs
/-- calls of a reader: keys and nullifiers (epochs below J) of what the block reader finds -/
def readC (Hs : Hist) (N : W → U → List (Safe.Call W)) (J : Nat) (bs : List (Rwf W)) (ms : Ms W) : List (Safe.Call W) :=
  (X.got o P Hs au vr bs ++ snd o P Hs X vr bs).flatMap (fun x => nfsC o N J (mkA o X x.2 (x.1.2.A o))) ++
  (X.found o P Hs au vr bs (ms.map (·.2))).flatMap fun y => openC o y.1 y.2 ++ nfsC o N J [y.1.nk, y.1.hd o, y.2.rcm, y.2.psi]
variable {o P X au vr} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {bs : List (Rwf W)} {ms : Ms W}
  {b : Rwf W} {g : GoF W} {x : It W} {J tip : Nat} {z : WB W} {q : SReq W}
local notation "Y" => FeePay.sys o P Hs X au vr
theorem walk_fat {fat} (m : b ∈ bs) (e : g ∈ fat b.2) : (b, g) ∈ X.walk o P Hs fat bs := by
  obtain ⟨l, r, rfl⟩ := append_of_mem m
  rw [append_cons]; exact walk_mono (by rw [walk_snoc]; exact mem_step.2 (.inr ⟨rfl, .inl e⟩))
theorem walk_next {fat y} (so : bs.Pairwise (·.1 ≤ ·.1)) (my : y ∈ X.walk o P Hs fat bs) (m : b ∈ bs) (lt : y.1.1 < b.1) (u : X.hits o P Hs y b = true)
    (e : X.thin o P y.2 b.2 = some g) : (b, g) ∈ X.walk o P Hs fat bs := by
  obtain ⟨l, r, rfl⟩ := append_of_mem m
  obtain ⟨s, es, k⟩ := walk_append (o := o) (P := P) (Hs := Hs) (X := X) (fat := fat) (l := l) (l' := b :: r)
  have : y ∈ X.walk o P Hs fat l := (mem_append.1 (es ▸ my)).resolve_right fun v => (mem_cons.1 (k y v)).elim (fun t => by rw [t] at lt; omega)
    fun t => by have := (pairwise_cons.1 (pairwise_append.1 so).2.1).1 _ t; omega
  rw [append_cons]; exact walk_mono (by rw [walk_snoc]; exact mem_step.2 (.inr ⟨rfl, .inr ⟨y, this, u, e⟩⟩))
theorem walk_ind {fat} {Q : Rwf W × GoF W → Prop} (hf : ∀ b ∈ bs, ∀ g ∈ fat b.2, Q (b, g))
    (ht : ∀ y, Q y → ∀ b ∈ bs, X.hits o P Hs y b = true → ∀ g, X.thin o P y.2 b.2 = some g → Q (b, g)) : ∀ y ∈ X.walk o P Hs fat bs, Q y := by
  suffices k : ∀ l : List (Rwf W), l ⊆ bs → ∀ y ∈ X.walk o P Hs fat l.reverse, Q y by simpa using k bs.reverse fun _ => mem_reverse.1
  intro l s
  induction l with
  | nil => nofun
  | cons b r ih =>
    rw [reverse_cons, walk_snoc]
    intro x m
    obtain m | ⟨rfl, m | ⟨y, my, u, t⟩⟩ := mem_step.1 m
    exacts [ih (cons_subset.1 s).2 x m, hf _ (s (.head _)) _ m, ht y (ih (cons_subset.1 s).2 y my) _ (s (.head _)) u _ t]
theorem hits_hit {a} (u : X.hits o P Hs (a, g) b = true) : (Y).hit (.rcv a g) b = true := Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 u).imp_right
  fun v => contains_iff_mem.2 (mem_of_mem_head? (beq_iff_eq.1 (Bool.and_eq_true_iff.1 v).2)))
/-- LIGHT ⊇ BLOCK on receipts (no premise) -/
theorem got_rc : ∀ y ∈ X.got o P Hs au vr bs, ∀ x ∈ X.rcvI o au vr y.1 y.2, Rc o P Hs X au vr bs ms x :=
  walk_ind (fun b m g e x u => by
      obtain ⟨y, my, e⟩ := mem_flatMap.1 e
      obtain ⟨i, ei⟩ := getElem?_of_mem my
      exact .base (mem_append_left _ (mem_flatMap.2 ⟨(b, y, i), mem_ix.2 ⟨m, mem_zipIdx_iff_getElem?.2 ei⟩, mem_seed.2 (.inl ⟨g, mem_filterMap.1 e, u⟩)⟩)))
    fun y k b m u g e x v => .next (k _ (.head _)) m (hits_hit u) (mem_flatMap.2 ⟨g, Option.mem_toList.2 (Option.filter_eq_some_iff.2 ⟨e, u⟩), v⟩)
variable (o P X au vr Fm Z M bs ms) in
def InB : It W → Prop
  | .rcv b g => (b, g) ∈ X.got o P Hs au vr bs
  | .snt b g => b ∈ bs ∧ (b, g) ∈ snd o P Hs X vr bs
  | .hld t y => y ∈ X.found o P Hs au vr bs (ms.map (·.2)) ∧ y.2.pk = y.1.pk o P ∧ ∃ n, Fm.Made Z M t n ∧ n.psi = y.2.psi
variable (c : Cx o P D) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = bs) (k : readC o P X au vr Hs (Fm.N 0).nfC J bs ms ⊆ D)
  (hJ : ∀ b ∈ bs, b.1 / P.E < J) (hm : ∀ m ∈ ms, ∃ n, (m.1, n) ∈ M ∧ n.psi = mintPsi o m.2.2.1)
include c H er
theorem spend_of {xs} (k : nfsC o (Fm.N 0).nfC J xs ⊆ D) (m : b ∈ bs) (l : b.1 / P.E < J) (u : files o P Hs (o.H DomainTagNumber.mk xs) b = true) :
    ∃ z ∈ Z, (z.t, z.b) = b ∧ ∃ a ∈ Fm.sps z, a.mkk o P = o.H DomainTagNumber.mk xs ∧ xs = [a.p.x, a.p.o, a.p.t, a.p.f] := by
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ m)
  obtain ⟨g, mg, e⟩ := mem_map.1 (contains_iff_mem.1 u)
  exact ⟨z, mz, rfl, H.shows c mz (k (.head _)) (fun _ v => k (.tail _ (mem_flatMap.2 ⟨_, mem_range.2 l, v⟩))) mg (by split at e; exact .inl e.symm; exact .inr e.symm)⟩
include k
theorem InB.key (h : InB o P X au vr Fm Z M bs ms x) : ∃ a1 a2 a3 n, (Y).key x = o.H DomainTagNumber.mk [a1, a2, a3, n.psi] ∧ nfsC o (Fm.N 0).nfC J [a1, a2, a3, n.psi] ⊆ D ∧
    Fm.Made Z M ((Y).t x) n := by
  have k := append_subset.1 k
  have w {b g} (m : b ∈ bs) (u : (b, g) ∈ X.got o P Hs au vr bs ++ snd o P Hs X vr bs) : ∃ a1 a2 a3 n, X.mkB o P g (b.2.A o) = o.H DomainTagNumber.mk [a1, a2, a3, n.psi] ∧
      nfsC o (Fm.N 0).nfC J [a1, a2, a3, n.psi] ⊆ D ∧ Fm.Made Z M b.1 n := by
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ m)
    exact ⟨_, _, _, z.chg o (Fm.at' z.t), by simp only [mkB, mkOf, Safe.u_on c.ok.on]; rfl, fun _ v => k.1 (mem_flatMap.2 ⟨_, u, v⟩),
      .inl ⟨z, mz, rfl, mem_append_right _ (.head _)⟩⟩
  cases x with
  | rcv => exact w (got_sound c.ok.on h).1 (mem_append_left _ h)
  | snt => exact w h.1 (mem_append_right _ h.2)
  | hld t y =>
    obtain ⟨m, _, n, u, e⟩ := h
    exact ⟨_, _, _, n, by simp only [sys, PK.mkk, mkOf, Safe.u_on c.ok.on, e]; rfl, e ▸ fun _ v => k.2 (mem_flatMap.2 ⟨_, m, mem_append_right _ v⟩), u⟩
theorem hld_in {y} (m : b ∈ bs) (f : y ∈ X.found o P Hs au vr bs (ms.map (·.2))) (p : y.2.pk = y.1.pk o P) (l : y.2.cm o ∈ b.2.leaves) :
    InB o P X au vr Fm Z M bs ms (.hld b.1 y) := by
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ m)
  have u := k (mem_append_right _ (mem_flatMap.2 ⟨y, f, .head _⟩))
  obtain ⟨n, mn, e⟩ := (H.body z mz).1.leaf (cx c _) l ⟨_, u, rfl⟩
  exact ⟨f, p, n, .inl ⟨z, mz, rfl, mn⟩, (c.cm ((H.body z mz).1.made (cx c _) mn).1 u e).2.1⟩
theorem kept_in {gs} (m : b ∈ bs) (s : ∀ g ∈ gs, (b, g) ∈ snd o P Hs X vr bs) : ∀ x ∈ (X.kept o P au vr b.2 gs).map (It.hld b.1), InB o P X au vr Fm Z M bs ms x :=
  forall_mem_map.2 fun y u => by
    obtain ⟨e, p, t, v⟩ := (mem_kept c.ok.on).1 u
    refine hld_in c H er k m (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, (mem_kept c.ok.on).2 ⟨e, p, t, v.imp_right fun ⟨g, a, r⟩ =>
      ⟨g, mem_map.2 ⟨_, mem_filter.2 ⟨s g a, beq_iff_eq.2 rfl⟩, rfl⟩, r⟩⟩⟩))) t ?_
    obtain ⟨u, p, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, _, _, e⟩ := v
    exact mem_append_left _ (mem_map.2 ⟨_, mem_of_getElem? p, e.symm⟩)
    all_goals exact mem_append_right _ (mem_singleton.2 e)
include hJ
theorem InB.above (h : InB o P X au vr Fm Z M bs ms x) (m : b ∈ bs) (u : (Y).files ((Y).key x) b = true) : (Y).t x < b.1 := by
  obtain ⟨_, _, _, n, e, kc, md⟩ := h.key c H er k
  obtain ⟨z, mz, rfl, a, ma, _, v⟩ := spend_of c H er kc m (hJ b m) (e ▸ u)
  obtain ⟨i, l, n', md', _, _, _, f, _⟩ := H.birth c (H.body z mz).1 (H.body z mz).2 ma
  simp only [cons.injEq, and_true] at v
  exact H.madeT c md' md (f.trans v.2.2.2.symm) ▸ l
include hm
/-- LIGHT ⊆ BLOCK: every fact of the record is the block reader's -/
theorem rc_in (r : Rc o P Hs X au vr bs ms x) : InB o P X au vr Fm Z M bs ms x := by
  have so : bs.Pairwise (·.1 ≤ ·.1) := er ▸ pairwise_map.2 H.sorted
  have rv {b g} (u : (b, g) ∈ X.got o P Hs au vr bs) : ∀ x ∈ X.rcvI o au vr b g, InB o P X au vr Fm Z M bs ms x :=
    let ⟨s1, s2, s3, _⟩ := got_sound c.ok.on u
    forall_mem_cons.2 ⟨u, forall_mem_singleton.2 (hld_in c H er k s1 (mem_append_left _ (mem_append_left _ (mem_map_of_mem u))) s3 (mem_append_left _ (mem_map.2 ⟨_, s2, rfl⟩)))⟩
  have sv {b g} (m : b ∈ bs) (u : (b, g) ∈ snd o P Hs X vr bs) : ∀ x ∈ X.sntI o P au vr b g, InB o P X au vr Fm Z M bs ms x :=
    forall_mem_cons.2 ⟨⟨m, u⟩, kept_in c H er k m (forall_mem_singleton.2 u)⟩
  have ov {b} (m : b ∈ bs) : ∀ x ∈ X.own o P au vr b, InB o P X au vr Fm Z M bs ms x :=
    forall_mem_append.2 ⟨kept_in c H er k m nofun, fun x v => let ⟨_, a, v⟩ := mem_flatMap.1 v; sv m (walk_fat m a) x v⟩
  induction r with
  | base m =>
    obtain m | m := mem_append.1 m
    · obtain ⟨y, my, m⟩ := mem_flatMap.1 m
      obtain ⟨a, e⟩ := mem_ix.1 my
      exact (mem_seed.1 m).elim (fun ⟨_, u, v⟩ => rv (walk_fat a (mem_flatMap.2 ⟨_, fst_mem_of_mem_zipIdx e, mem_filterMap.2 u⟩)) _ v) fun v => ov a _ v.2
    · obtain ⟨w, a, y, e, rfl⟩ := mem_mintI.1 m
      obtain ⟨n, u, v⟩ := hm w a
      refine ⟨mem_append_right _ (mem_map_of_mem (mem_filterMap.2 ⟨_, mem_map_of_mem a, e⟩)), ?_⟩
      cases ((minted_iff c.ok.on).1 e).1; exact ⟨rfl, n, .inr u, v⟩
  | @next x b y _ m u v ih =>
    have lt := ih.above c H er k hJ m (Sys.hit_files u)
    cases x with
    | rcv => obtain ⟨_, e, v⟩ := mem_flatMap.1 v; exact let ⟨e, w⟩ := Option.filter_eq_some_iff.1 (Option.mem_toList.1 e); rv (walk_next so ih m lt w e) _ v
    | snt => obtain ⟨_, e, v⟩ := mem_flatMap.1 v; exact let ⟨e, w⟩ := Option.filter_eq_some_iff.1 (Option.mem_toList.1 e); sv m (walk_next so ih.2 m lt w e) _ v
    | hld => exact ov m _ v
theorem tidy (t : (∀ b ∈ bs, b.1 < tip) ∧ ∀ m ∈ ms, m.1 < tip) : Td o P Hs X au vr tip bs ms := by
  refine ⟨fun x b y m => ?_, fun x r b => (rc_in c H er k hJ hm r).above c H er k hJ, fun x r b m b' m' u u' => ?_, fun x m => (mem_append.1 m).elim
    (fun m => let ⟨_, a, m⟩ := mem_flatMap.1 m; seed_t m ▸ t.1 _ (mem_ix.1 a).1) fun m => let ⟨_, a, _, _, e⟩ := mem_mintI.1 m; e ▸ t.2 _ a, t.1⟩
  · cases x
    exacts [let ⟨_, _, m⟩ := mem_flatMap.1 m; rcvI_t m, let ⟨_, _, m⟩ := mem_flatMap.1 m; sntI_t m, own_t m]
  · obtain ⟨_, _, _, n, e, kc, _⟩ := (rc_in c H er k hJ hm r).key c H er k
    obtain ⟨z, mz, rfl, a, ma, v, _⟩ := spend_of c H er kc m (hJ _ m) (e ▸ u)
    obtain ⟨z', mz', rfl, a', ma', v', _⟩ := spend_of c H er kc m' (hJ _ m') (e ▸ u')
    have := congrArg (Note.cm o) (H.same_note c (H.body z mz).1 (H.body z mz).2 (H.body z' mz').1 (H.body z' mz').2 ma ma' (.inr (v.trans v'.symm)))
    rw [note_cm (mem_filter.1 ma).2, note_cm (mem_filter.1 ma').2] at this
    rw [H.same c mz mz' ⟨_, mem_append_left _ (mem_map_of_mem ma), mem_append_left _ (mem_map.2 ⟨_, ma', this.symm⟩)⟩]
omit k hJ hm
variable (o P Hs X au vr bs ms) in
/-- the light reader reads b as an own bundle -/
def Own (b : Rwf W) : Prop := ∀ x ∈ X.own o P au vr b, Rc o P Hs X au vr bs ms x
/-- a pressed bundle is own if the lane funds it or it spends a held note -/
theorem own_of {m ls} (mz : z ∈ Z) (s : Sh Fm z q) (v : Seen o P X D au vr q z.b m ls) (h : z.b.coin ≠ 0 ∨
    ∃ t y, Rc o P Hs X au vr bs ms (.hld t y) ∧ y.2 ∈ q.acts true ∧ y.2.pk = y.1.pk o P ∧ openC o y.1 y.2 ⊆ D) : Own o P Hs X au vr bs ms (z.t, z.b) := fun x u => by
  have mb : (z.t, z.b) ∈ bs := er ▸ mem_map_of_mem mz
  obtain h | ⟨t, y, r, i, pk, oc⟩ := h
  · obtain ⟨y, my, e⟩ := any_eq_true.1 (v.mark h)
    obtain ⟨i, ei⟩ := getElem?_of_mem my
    exact .base (mem_append_left _ (mem_flatMap.2 ⟨(_, y, i), mem_ix.2 ⟨mb, mem_zipIdx_iff_getElem?.2 ei⟩, mem_seed.2 (.inr ⟨beq_iff_eq.1 e, u⟩)⟩))
  · obtain ⟨a, ma, e⟩ := mem_map.1 (s.1.inz.subset i)
    obtain ⟨_, _, pa⟩ := (H.body z mz).1.ap (mem_filter.1 ma).1
    have := mk_of c oc pk (mem_filter.1 ma).2 pa.pos (e ▸ (note_cm (mem_filter.1 ma).2).symm)
    exact .next r mb (show files o P Hs (y.1.mkk o P y.2) _ = true from this ▸ (files_of c H mz ma : files o P Hs (a.mkk o P) _ = true)) u
/-- the payer's light record has every shown payment of a link whose first contacts lie in own bundles, with its baton -/
theorem snt_rc (L : PS.Law o X.toPS) (hon : Hon o P X D Fm Sg Z au) {l} (el : l = X.lnk o au vr l.pk l.dg) (lc : lnkC o X au vr l.pk l.dg ⊆ D)
    (ng : ∀ y ∈ Z, ∀ g ∈ X.outgoing o P (X.ovk o vr) y.b, g.l = l → Own o P Hs X au vr bs ms (y.t, y.b)) {vr'} (mz : z ∈ Z) (hd : q.hd = z.b.toHd)
    (s : Sh Fm z q) (h : Paid o P X D au vr' q z.b g) (e : g.l = l) :
    ∀ x ∈ X.sntI o P au vr (z.t, z.b) { g with j := 0 }, Rc o P Hs X au vr bs ms x := by
  induction n : z.t using Nat.strongRecOn generalizing z vr' q g with
  | _ n ih =>
    subst n
    intro x u
    cases f : g.fat
    · obtain ⟨y, my, lt, _, _, g', hd', s', pd, el', r⟩ := down c L H hon mz hd s h f
      exact .next (ih _ lt my hd' s' pd (el'.trans e) rfl _ (.head _)) (er ▸ mem_map_of_mem mz) (hits_hit (au := au) (vr := vr) (r 0).1)
        (mem_flatMap.2 ⟨_, Option.mem_toList.2 (Option.filter_eq_some_iff.2 (r 0).symm), u⟩)
    · obtain ⟨a, t, p, _, _, _, _, me, pr⟩ := h.fat c hd f
      have w : { g with j := 0 } ∈ X.outgoing o P (X.ovk o vr) z.b := by
        rw [(K_binds c lc h.lnk.2.1 ((congrArg Lnk.K el).symm.trans ((congrArg Lnk.K e).symm.trans (congrArg Lnk.K h.lnk.1)))).2.2]
        exact mem_filterMap.2 ⟨_, me, f ▸ out_entry L pr (congrArg Lnk.K h.lnk.1)⟩
      exact ng z mz _ w e x (mem_append_right _ (mem_flatMap.2 ⟨_, w, u⟩))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.tidy
#print axioms LedgerRules.ChainCircuits.FeePay.snt_rc
