import WalletProgram.HeldSentLate
/-! The laws held, sent, thin of LawC on linkK, as a discharge. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable (cf : Conf) (X : Xt) (st : Bool)
structure LawHThin {N : HushGames.Net} {E : ConsentProgram.Env} (L : ConsentProgram.Link N E) (S : ConsentProgram.Read (N := N) (E := E)) (U : Univ L.prog) : Prop where
  thin : ∀ {g k c}, E.stream = true → U.host g k → U.ch c → Thin (S := (L.env g).sys) k (E.thin k) ∧ Late (S := (L.env g).sys) k (ConsentProgram.chOf L S g c)
  held : ∀ {g k c}, U.host g k → U.ch c → ConsentProgram.Born S g k c → c ≠ [] → let l := ((viewOf (S := (L.env g).sys) k (ConsentProgram.chOf L S g c)).held.map (·.x))
    ((L.held k l).map (·.1)).Perm ((S.ks k).map N.avk) ∧ ∀ y ∈ L.held k l, HushGames.sub (ConsentProgram.ids S k g.born y.1 c) y.2 = true ∧ HushGames.sub y.2 (ConsentProgram.ids S k 0 y.1 c) = true
  sent : ∀ {g k c}, U.host g k → U.ch c → ConsentProgram.Born S g k c → let l := L.sent k ((ConsentProgram.keptOf L S g k c).map (·.2)); (∀ y ∈ S.ks k, spentBy y g.born c ⊆ l) ∧ ∀ x ∈ l, ∃ y ∈ S.ks k, x ∈ spentBy y 0 c
variable {cf X st} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} {ks : Ks} {c : List OnceLinks.Blk} {g : HushGames.Cfg (netW cf X)} {a : OnceLinks.Cs} (t : FitH cf X F sp)
theorem one_of {α β} [DecidableEq β] {f : α → β} {x} : ∀ {l : List α}, l.Pairwise (f · ≠ f ·) → x ∈ l → l.filter (f · == f x) = [x]
  | y :: l, .cons h p, m => by
    rcases mem_cons.1 m with rfl | u; rw [filter_cons_of_pos (by simp), filter_eq_nil_iff.2 fun z v => by simpa using (h z v).symm]; rw [filter_cons_of_neg (by simpa using h x u), one_of p u]
theorem rk_one {i j x x' n} (r : RK cf ks i x n) (r' : RK cf ks j x' n) : x.2 = x'.2 := by
  obtain ⟨_, p, rfl, -, -, e⟩ := r; obtain ⟨_, q, rfl, -, -, f⟩ := r'; cases p.symm.trans q; exact e.trans f.symm
theorem suf_ch {U : Univ (linkK cf X st).prog} {r} : ∀ {c}, U.ch c → r <:+ c → U.ch r
  | [], h, s => suffix_nil.1 s ▸ h | _ :: _, h, s => (suffix_cons_iff.1 s).elim (· ▸ h) (suf_ch h.2)
variable (cf X st g ks c) in
/-- what thin is given at the block above r -/
def xsK (r : List OnceLinks.Blk) : List Nt := if st then (viewOf (S := ((linkK cf X st).env g).sys) ks (chG (N := netW cf X) (rdK cf X st g) r)).held.map (·.x) else
  ((chG (N := netW cf X) (rdK cf X st g) c).map (·.2)).flatMap (scan cf ks)
section
variable (nl : NC FixedLane.prim.H (zero cf.d.o) (a.B.map toW)) (h : Has cf X st F g ks a c)
include t nl h
theorem held_perm (B : ConsentProgram.Born (readK cf X st) g ks c) {i : Nat} {k} (e : ks[i]? = some k) : (((viewOf (S := ((linkK cf X st).env g).sys) ks (chG (N := netW cf X) (rdK cf X st g) c)).held.map (·.x)).filter
    (Nt.acct · == i)).map (fun n => (n.id cf.d, n.v)) ~ (HushGames.credit (N := netW cf X) k.key 0 c).map fun e => (e.1.id, e.1.to.2.1) := by
  have V := vtie t nl h; have kc := h.kc k (mem_of_getElem? e); have C := OnceLinks.clean t.lane.num.2 h.led kc
  have q := congrArg (map fun i : HushGames.Item W => (i.id, i.to.2.1)) (box_eq C (OnceLinks.tie t.lane.num.2 h.led kc)); rw [map_map, map_map] at q; rw [credit0]; refine .trans ?_ (.of_eq q.symm)
  refine (perm_ext_iff_of_nodup ?_ ?_).2 fun y => ⟨fun m => ?_, fun m => ?_⟩
  · refine pairwise_map.2 ((pairwise_map.2 ?_).sublist filter_sublist); rw [viewOf_eq]; exact ((pairwise_map.1 (box_nd _)).sublist filter_sublist).imp fun n e => n (congrArg (·.1) e)
  · exact pairwise_map.2 (((pairwise_map.1 C.nd).sublist filter_sublist).imp fun n e => n (congrArg (·.1) e))
  · obtain ⟨_, u, rfl⟩ := mem_map.1 m; obtain ⟨u, v⟩ := mem_filter.1 u; obtain ⟨n, w, rfl⟩ := mem_map.1 u; obtain ⟨_, _, x, p, ⟨_, q, rfl, r1, r2, -⟩, s, f⟩ := V.held1 B w
    cases eq_of_beq v; rw [getElem?_map, e] at p; cases p; exact mem_map.2 ⟨x, mem_filter.2 ⟨s, by simpa using f⟩, Prod.ext r1 r2.v⟩
  · obtain ⟨x, u, rfl⟩ := mem_map.1 m; obtain ⟨u, v⟩ := mem_filter.1 u; obtain ⟨n, w, _, -, r0, r1, r2, -⟩ := V.held2 B (i := i) (by rw [getElem?_map, e]; rfl) u (by simpa using v)
    exact mem_map.2 ⟨_, mem_filter.2 ⟨mem_map_of_mem w, beq_iff_eq.2 r0⟩, (Prod.ext r1 r2.v).symm⟩
theorem kept_iff {z} : z ∈ ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c ↔ ∃ b r, b :: r <:+ c ∧ z = ((rdK cf X st g r b).1, if st then thin cf ks (xsK cf X st ks c g r) (rdK cf X st g r b).2 else (rdK cf X st g r b).2) := by
  rw [ConsentProgram.keptOf, ch_eq]; cases st; exact mem_chG
  refine mem_thin.trans (exists₂_congr fun b r => and_congr_right fun s => ?_)
  rw [HostCore.View.held, thin_box (law_thin g ks) ((vtie t nl h).suf ((suffix_cons ..).trans s)).late]; rfl
theorem xs_fnd {b r} (s : b :: r <:+ c) : ∀ n ∈ xsK cf X st ks c g r ++ scan cf ks (rdK cf X st g r b).2, ∃ (i : Nat) (y : _), ∃ x, (ks.map AK.key)[i]? = some y ∧ RK cf ks i x n ∧ x ∈ fnd (N := netW cf X) (OnceLinks.fK (setup cf X) y) (evs (N := netW cf X) c) := by
  have V := vtie t nl h; have sc {b r n} (s : b :: r <:+ c) m := (V.s1 (n := n) s m).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => And.imp_right (And.imp_right fun w => (fnd_new (N := netW cf X)).2 ⟨_, _, s, w⟩)
  refine forall_mem_append.2 ⟨fun n m => ?_, fun _ => sc s⟩; unfold xsK at m; split at m
  · obtain ⟨e, u, rfl⟩ := mem_map.1 m; have s := (suffix_cons ..).trans s; obtain ⟨i, y, x, p, q, w⟩ := (V.suf s).box (mem_filter.1 u).1; exact ⟨i, y, x, p, q, fnd_mono (evs_suf s).subset w⟩
  · obtain ⟨_, u, v⟩ := mem_flatMap.1 m; obtain ⟨_, w, rfl⟩ := mem_map.1 u; obtain ⟨_, _, s', rfl⟩ := mem_chG.1 w; exact sc s' v
/-- a tx that hits a finding is kept -/
theorem hit_kept (B : ConsentProgram.Born (readK cf X st) g ks c) {e y x} (m : e ∈ evs (N := netW cf X) c) (p : y ∈ ks.map AK.key) (q : x ∈ fnd (N := netW cf X) (OnceLinks.fK (setup cf X) y) (evs (N := netW cf X) c)) (w : OnceLinks.hX (setup cf X) e x.2 = true) :
    ¬(st && e.1.length < g.born) = true ∧ e.2.2.id ∈ (thin cf ks (xsK cf X st ks c g e.1) (rdK cf X st g e.1 e.2.1).2).txs.map (·.1) := by
  have V := vtie t nl h; obtain ⟨s, u⟩ := mem_evs.1 m; obtain ⟨i, p⟩ := getElem?_of_mem p
  obtain ⟨n, v, r⟩ : ∃ n ∈ xsK cf X st ks c g e.1 ++ scan cf ks (rdK cf X st g e.1 e.2.1).2, RK cf ks i x n := by
    unfold xsK; split; exact V.was B s p q u w
    obtain ⟨_, _, s', f⟩ := fnd_new.1 q; obtain ⟨n, v, r⟩ := V.s2 B s' p f; exact ⟨n, mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_chG.2 ⟨_, _, s', rfl⟩), v⟩), r⟩
  have z z := Bool.eq_false_iff.1 ((blank z).2.1 n) (V.h2 B s p r q u w)
  exact ⟨z, (thin_iff (h.shp s z) fun n m => let ⟨i, _, x, _, r, _⟩ := xs_fnd t nl h s n m; ⟨i, x, r⟩).2 ⟨_, u, rfl, n, v, i, x, r, w⟩⟩
theorem sent_iff (B : ConsentProgram.Born (readK cf X st) g ks c) {x} : x ∈ (spentK cf ks ((ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c).map (·.2))).map (·.1) ↔ ∃ y ∈ ks.map AK.key, x ∈ spentBy (N := netW cf X) y 0 c := by
  have sb y (m : y ∈ ks.map AK.key) := let ⟨k, u, e⟩ := mem_map.1 m; e ▸ spent_iff (x := x) (OnceLinks.clean t.lane.num.2 h.led (h.kc k u)) (OnceLinks.tie t.lane.num.2 h.led (h.kc k u))
  have : x ∈ (spentK cf ks ((ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g ks c).map (·.2))).map (·.1) ↔ ∃ b r, b :: r <:+ c ∧ x ∈ (thin cf ks (xsK cf X st ks c g r) (rdK cf X st g r b).2).txs.map (·.1) := by
    rw [spentK, map_flatMap, flatMap_map, mem_flatMap]; simp only [kept_iff t nl h]
    refine ⟨fun ⟨_, ⟨b, r, s, e⟩, m⟩ => ⟨b, r, s, ?_⟩, fun ⟨b, r, s, m⟩ => ⟨_, ⟨b, r, s, rfl⟩, ?_⟩⟩ <;> cases st
    · subst e; rwa [if_neg (by erw [(h.shp s nofun).fd]; nofun), ConsentProgram.keptOf, ch_eq] at m
    · subst e; exact m
    · rwa [if_neg (by erw [(h.shp s nofun).fd]; nofun), ConsentProgram.keptOf, ch_eq]
    · exact m
  refine this.trans ⟨fun ⟨b, r, s, m⟩ => ?_, fun ⟨y, p, m⟩ => ?_⟩
  · have z (z : (st && r.length < g.born) = true) : False := by have := (blank (ks := ks) (c := r) (b := b) (g := g) z).2.2.1; obtain ⟨_, u, -⟩ := mem_map.1 m; exact ne_nil_of_mem (mem_filter.1 u).1 this
    obtain ⟨u, u1, u2, n, v, _, _, r', w⟩ := (thin_iff (h.shp s z) fun n m => let ⟨i, _, x, _, r, _⟩ := xs_fnd t nl h s n m; ⟨i, x, r⟩).1 m; obtain ⟨_, y, x', p, q, f⟩ := xs_fnd t nl h s n v
    exact ⟨y, mem_of_getElem? p, (sb y (mem_of_getElem? p)).2 ⟨(r, b, u), mem_evs.2 ⟨s, u1⟩, u2, x', f, rk_one r' q ▸ w⟩⟩
  · obtain ⟨e, u, rfl, _, v, w⟩ := (sb y p).1 m; exact ⟨_, _, (mem_evs.1 u).1, (hit_kept t nl h B u p v w).2⟩
end
include t
theorem has {U : Univ (linkK cf X st).prog} {Y b g0} (i : U.In Y) (s : (heldC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a) (h : U.host g0 ks) (u : U.ch (b :: c)) : Has cf X st F g ks a (b :: c) := by
  obtain ⟨⟨_, _, v, o⟩, u'⟩ := id u; obtain ⟨w, sg, d, -, -, z⟩ := OnceLinks.gd_of u' v o; obtain ⟨H, h1, ⟨k, h2, rfl⟩, h3⟩ := h
  have b1 x r (e : x :: r <:+ b :: c) := s.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩)
  refine ⟨OnceLinks.led t.tie t.lane gd d (fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩) fun r e => ?_, fun e => shp t (suf_ch u e) (d.suf e), fun y m => s.of_join (mem_flatMap.2 ⟨_, i.blk v, .tail _
    (mem_flatMap.2 ⟨_, i.st h1, mem_flatMap.2 ⟨k, Option.mem_toList.2 h2, mem_map_of_mem m⟩⟩)⟩), ?_⟩
  · cases r; exact nil_subset _; exact (b1 _ _ e).B
  · rcases h3 with ⟨_, e⟩ | ⟨_, e⟩; swap; rw [e]; exact pairwise_singleton ..
    refine (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).imp fun {x y} p => ⟨p.1, fun _ m _ n => ?_⟩
    cases (Option.ite_none_left_eq_some.1 m).2; cases (Option.ite_none_left_eq_some.1 n).2; exact p.2
theorem heldC_wf (Y) : (heldC cf X st F sp Y).Wf (setup cf X) := .join (forall_mem_flatMap.2 fun x _ => forall_mem_cons.2
  ⟨OnceLinks.wf_of t.tie (OnceLinks.forms t.tie _).1 (OnceLinks.forms t.tie _).2.1 (OnceLinks.forms (b := x.2.1) t.tie []).2.2 rfl, forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ =>
    OnceLinks.wf_of t.tie (Tg_flat fun _ => Tg_flat fun _ => Tg_app.2 ⟨by unfold openC keyC cmC; tg, Tg_flat fun _ => (t.tie.tg 0).nf _ _⟩) nofun (Sm_flat fun _ => Sm_flat fun _ => Sm_map) rfl⟩)
theorem held_gives : OnceLinks.Gives (fun _ => heldC cf X st F sp) fun _ => LawHThin (linkK cf X st) (readK cf X st) := ⟨fun _ => heldC_wf t, fun G ms _ _ s gd => by
  have i := of_in G ms; refine ⟨fun {g k c} _ h u => ⟨law_thin g k, ?_⟩, fun {g k c} h u B z => ⟨.of_eq ?_, forall_mem_map.2 fun y m => ?_⟩, fun {g k c} h u B => ?_⟩
  · cases c; trivial; rw [ch_eq]; exact (vtie t gd.ncL (has t i s gd h u)).late
  · exact (map_map ..).trans (((map_map (g := AK.au) (f := Prod.fst)).symm.trans (congrArg _ (zipIdx_map_fst ..))).trans (map_map (g := OnceLinks.Key.au) (f := AK.key)).symm)
  · cases c; exact absurd rfl z
    have H := has (g := g) t i s gd h u; have e := mem_zipIdx_iff_getElem?.1 m; have p := held_perm t gd.ncL H B e; have m := mem_map_of_mem (f := AK.key) (mem_of_getElem? e)
    have o := one_of (f := OnceLinks.Key.au) (pairwise_map.2 (H.ap.imp (·.1))) m; rw [ch_eq]; unfold ConsentProgram.ids; erw [o]; simp only [flatMap_singleton, (born_to B _ m).eq.1]; exact ⟨sub_perm p.symm, sub_perm p⟩
  · cases c; exact ⟨fun _ _ => nil_subset _, by cases st <;> nofun⟩
    have e x := sent_iff (x := x) t gd.ncL (has t i s gd h u) B; exact ⟨fun y m x v => (e x).2 ⟨y, m, (born_to B _ m).eq.2 ▸ v⟩, fun x => (e x).1⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.held_gives
