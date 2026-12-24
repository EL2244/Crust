import InBand.LoggedRealBooks
/-! Naming, showing, opening; seen and unseen queries, Hear, Build -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)} {a : Aux}
  {L : Led} {ld : List Nat} {τ : Nat}
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {V : View U}
local notation "RI" => RInv E P ω s
local notation "G" => sig U
theorem den_name : ∀ (l : List (Nat × (Bool → Side G))) {ps h}, RI K ps fs L ld τ h a V → (l.map (·.1)).Nodup →
    (∀ x ∈ l, ps.lookup x.1 = none ∧ K.pays.lookup x.1 = some (x.2 s) ∧ ((x.2 false).common = (x.2 s).common ∧
      sizeOf P (x.2 false) = sizeOf P (x.2 s)) ∧ (h.pend.lookup x.1).isSome) →
    DenS ω t (nameT P t l h) fun h' => RI K (ps ++ l) fs L ld τ h' a V ∧ h'.pend = h.pend
  | [], _, _, I, _, _ => .of (.pure rfl) ⟨by rwa [List.append_nil], rfl⟩
  | x :: l, ps, h, I, nd, g => by
    obtain ⟨g1, g2, g3, g4⟩ := g x (.head _)
    obtain ⟨e, c⟩ := Option.isSome_iff_exists.1 g4
    have v := ((I.pend _ _ g2).2.2.2 e c).1
    refine .got c (.den (Den.each _ _ fun _ _ => .dec _) (.den (Den.each _ _ fun _ _ => .dec _) ?_))
    rw [g3.2, ← (Prod.mk.inj v.pub).1]
    have nd := List.nodup_cons.1 nd
    refine (den_name l (ps := ps ++ [x]) (h := { h with plans := h.plans ++ [(x.1, e.can ω)] })
      ⟨I.wal, I.box, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, I.pend0, fun u p b => ?_, fun u b => ?_, I.u1, I.u2,
        I.u3, I.a1, I.gvn⟩ nd.2 fun z m => (g z (.tail _ m)).imp_left fun b => ?_).imp
      fun _ b => ⟨by simpa using b.1, b.2⟩
    · rcases look_cases b with b | ⟨-, b⟩
      · obtain ⟨b, c, e, d, f⟩ := I.live _ _ b; exact ⟨b, c, e, d, look_app f⟩
      · obtain ⟨rfl, rfl⟩ := look_one b; exact ⟨g2, g3, e, c, look_new (I.live0 _ g1)⟩
    · have c : u ≠ x.1 := fun c => by rw [c, look_new g1] at b; cases b
      rw [look_ne c] at b ⊢; exact I.live0 _ b
    · rwa [look_ne fun c => nd.1 (List.mem_map.2 ⟨z, m, c⟩)]
theorem bun_congr {N v i m r f wd wd'} (e : ∀ κ ∈ keysOf P N r, wd κ = wd' κ) : bun P N v i m r f wd = bun P N v i m r f wd' := by
  simp only [bun, Bun.mk.injEq, true_and, List.map_inj_left]
  refine ⟨e _ (.head _), e _ (.tail _ (.head _)), fun g m => e _ ?_, fun g m => e _ ?_, fun g m => e _ ?_, fun g m => e _ ?_, fun g m => e _ ?_, fun g m x b => e _ ?_⟩ <;>
    simp_all [keysOf]
variable {adr : List (Nat × Ad)} {e : Pl U}
theorem den_show {H : Hist G} {y : Ver} {p} (b : H.pays.lookup y.u = some p) (c : h.plans.lookup y.u = some (e.can ω))
    (v : Srv P ω adr (p s) e) (d : (p false).common = (p s).common ∧ sizeOf P (p false) = sizeOf P (p s)) :
    DenS ω t (showT P t H h y) (· = (made (U := U) P (Ho ω) (e.real ω) y).up.1) := by
  refine .got b (.got c (.den (Den.each _ _ fun _ _ => .shw _) (.of (.pure rfl) ?_)))
  have := v.pub
  simp only [Side.common, Prod.mk.injEq] at d this
  rw [bunOf, d.2, d.1.2.1, d.1.2.2.1, d.1.2.2.2, ← this.1, ← this.2.1, ← this.2.2.1, ← this.2.2.2.1]
  exact bun_congr fun κ m => (f2_zip (R := fun κ v => v = EV (tm (rid (e.can ω) y.r y.f κ)))
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl)) m).trans (word_ev ..)
def openR (u : Nat) (p : Side G) (ops : List (Opn Nat)) : List (Nat × (Ad × Nat) × Opn Nat) :=
  (p.outs.zip ops).filterMap fun o => (p.opn o.1.1).map (u, ·, o.2)
theorem zip_ops {p} {g : Nat → Opn Nat} (v : Srv P ω adr p e) : p.outs.zip ((List.range (e.real ω).outs.length).map g) =
    p.outs.zipIdx.map fun o => (o.1, g o.2) := by
  have : (e.real ω).outs.length = p.outs.length := (List.length_map _).trans v.outs.length_eq.symm
  simp only [this]
  conv_lhs => rw [List.range_eq_range', ← List.zipIdx_map_snd 0 p.outs, List.map_map]; lhs; rw [← List.zipIdx_map_fst 0 p.outs]
  rw [List.zip_map']; rfl
theorem Srv.at {p q o} (v : Srv P ω adr p e) (b : p.outs[(perm (e.real ω).co).getD q 0]? = some o) : ∃ x,
    resA adr o.2.2.1 = some x ∧ o.2.2.2 ≤ P.M ∧ (e.real ω).outAt q = ⟨x.1, x.2, o.2.2.2, p.txt o.1⟩ := by
  obtain ⟨y, c, d, f, g⟩ := (f2_get v.outs).1 b
  refine ⟨_, g, d.1 ▸ f, ?_⟩
  rw [Ent.outAt, show (e.real ω).outs = e.e.outs.map _ from rfl, List.getElem?_map, c, ← d.1, ← d.2]; rfl
theorem den_open {H : Hist G} {u p y} (b : H.pays.lookup u = some p) (c : h.plans.lookup u = some (e.can ω))
    (v : Srv P ω adr (p s) e) (d : sizeOf P (p false) = sizeOf P (p s)) :
    DenS ω t (openT P s t H h u) (·.Perm (openR u (p s) (made (U := U) P (Ho ω) (e.real ω) y).ops)) := by
  refine .got b (.got c (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.of (.pure rfl) ?_)))))))
  have l : (e.real ω).co.length = e.e.N - 1 := by simp [Pl.real, Pl.can, Pl.ord, Pl.ent, Ent.map]
  let F := fun k => (opnItem (p s) k).map fun x => let q := (perm (e.real ω).co).idxOf k
    (u, x.1, (⟨(e.real ω).id (Ho ω), q, some ((e.real ω).out (Ho ω) q, ((e.real ω).outAt q).txt)⟩ : Opn Nat))
  refine (List.Perm.of_eq ?_).trans (((perm_perm (e.real ω).co).filterMap F).trans (.of_eq ?_))
  · rw [List.zip_map', zip_map, List.map_map, opens, List.map_filterMap, ← map_getD (perm (e.real ω).co), List.filterMap_map,
      perm_len, l, d, ← (Prod.mk.inj v.pub).1]
    refine List.filterMap_congr fun q m => ?_
    have lt : q < (perm (e.real ω).co).length := by rw [perm_len, l]; exact List.mem_range.1 m
    have ix : (perm (e.real ω).co).idxOf ((perm (e.real ω).co).getD q 0) = q := by
      rw [getD_lt lt]; exact ((perm_perm _).nodup_iff.2 List.nodup_range).idxOf_getElem ..
    change (((opnItem (p s) ((perm (e.real ω).co).getD q 0)).map _).map _) = _
    simp only [F, Function.comp, ix]
    cases g : opnItem (p s) ((perm (e.real ω).co).getD q 0); rfl
    obtain ⟨o, g1, g3⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨_, g2, rfl⟩ := Option.map_eq_some_iff.1 g3
    obtain ⟨x, r1, -, r2⟩ := v.at g1
    have := (out_name (u := 0) (List.mem_of_getElem? g1)).2
    cases r : o.2.1
    · obtain ⟨_, r4, r5⟩ := this.2 r; cases g2.symm.trans r5; rw [r4] at r1; cases r1
      simp only [Option.map_some, Ent.out, r2, psi_ev, word_ev]; rfl
    · cases g2.symm.trans (this.1 r)
  · have := v.lt
    rw [l, show e.e.N - 1 = (p s).outs.length + (e.e.N - 1 - (p s).outs.length) by omega, List.range_add, List.filterMap_append,
      List.filterMap_eq_nil_iff (l := List.map _ _).2 (List.forall_mem_map.2 fun i _ => by simp [F, opnItem]), List.append_nil,
      List.range_eq_range', ← List.zipIdx_map_snd, List.filterMap_map, openR, made, zip_ops v, List.filterMap_map]
    exact List.filterMap_congr fun o m => by
      simp only [F, Function.comp, opnItem, List.mem_zipIdx_iff_getElem?.1 m, Option.bind_some, opnT, Option.map_map]; rfl
variable (P ω) in
def oU (K : Book G) (pd : List (Nat × Pl U)) (u : Nat) : List (Nat × (Ad × Nat) × Opn Nat) :=
  (K.pays.lookup u).toList.flatMap fun p => openR u p (mk P ω pd ⟨0, u, 0, 0⟩).ops
theorem RInv.named (I : RI K C.pays fs L ld τ h a V) {q β y} (hK : K.pays = (C.pre s q).pays) (hp : C.P E q)
    (x : onShow P allShown E C q β) (m : y ∈ C.vers false q) : ∃ p, (C.add E q).pays.lookup y.u = some p ∧
    K.pays.lookup y.u = some (p s) ∧ (p false).common = (p s).common ∧ sizeOf P (p false) = sizeOf P (p s) := by
  obtain ⟨p, f, g⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 y m
  refine ⟨p, f, ?_, by cases s; exacts [⟨rfl, rfl⟩, ⟨g, ((of_decide_eq_true x).1 _ (look_mem f)).2.2.1 (by simp) (congrArg (·.2.2.2) g)⟩]⟩
  rcases look_cases f with e | ⟨-, e⟩
  exacts [(I.live _ _ e).1, hK ▸ (mem_news (look_mem e)).2.2 s]
theorem sv_some {pd : List (Nat × Pl U)} {y} (c : sv P pd y) : (pd.lookup y.u).isSome := Option.isSome_of_any c
theorem RInv.planned {q β} (I : RI (C.pre s q) C.pays fs L ld τ h a V) (hp : C.P E q) (x : onShow P allShown E C q β)
    (pu : ((C.vers false q).map (·.u)).Perm ((C.vers s q).map (·.u))) : planned P E s C q ↔ ∀ y ∈ C.vers s q, sv P h.pend y := by
  have e : ∀ p, Planned P (C.pre s q) p ↔ Planned P (C.K s) p := fun p => by cases q <;> rfl
  refine ⟨fun g y m => ?_, fun g => ⟨fun y m p f => ?_, fun y m => ?_⟩⟩
  · obtain ⟨z, b, c⟩ := List.mem_map.1 (pu.symm.subset (List.mem_map_of_mem m))
    obtain ⟨p, f, d, -⟩ := I.named rfl hp x b
    exact (I.sv_iff (c ▸ d)).2 ⟨(e _).2 (g.1 z b p f), g.2 y m⟩
  · obtain ⟨z, b, c⟩ := List.mem_map.1 (pu.subset (List.mem_map_of_mem m))
    obtain ⟨p', f', d, -⟩ := I.named rfl hp x m
    cases f'.symm.trans f; exact (e _).1 ((I.sv_iff (c ▸ d)).1 (g z b)).1
  · obtain ⟨z, b, c⟩ := List.mem_map.1 (pu.symm.subset (List.mem_map_of_mem m))
    obtain ⟨p, f, d, -⟩ := I.named rfl hp x b
    exact ((I.sv_iff (c ▸ d)).1 (g y m)).2
theorem pts_eq {pd : List (Nat × Pl U)} {y} : (mk P ω pd y).up.1.pts = (mk P ω pd y).up.2.map (·.1) := by
  simp only [mk, made, bun, List.map_map]; rfl
theorem RInv.tab (I : RI K ps fs L ld τ h a V) (X) : List.Forall₂ (NR P ω K L (V.box.2 ++ X) ld τ) h.notes K.notes :=
  I.nts.imp fun _ _ ⟨a, b, c, d, f⟩ => ⟨a, b, c, ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, L.append_nil ▸ noteAt_app [] X d.8⟩, f⟩
theorem reveal (I : RI K C.pays C.forms C.L ld τ h a V) {q β vs out tst} {X : Tab}
    (hX : ∀ z, z ∈ X ↔ ∃ y ∈ vs, z ∈ (mk P ω h.pend y).up.2) (hK : K.pays = (C.pre s q).pays) (hp : C.P E q)
    (x : onShow P allShown E C q β) (n : ∀ y ∈ C.vers false q, (h.pend.lookup y.u).isSome) (hv : ∀ y ∈ vs,
      y ∈ C.vers false q ∧ y.form E ∈ (C.add E q).forms ∧ ∃ x ∈ K.vers, sv P h.pend x ∧ (x.u, x.r, x.f) = (y.u, y.r, y.f)) :
    DenS ω t (revealT P E s t C q vs out tst h a) fun r => tst (vs.map fun y => (mk P ω h.pend y).up.1) ∧ r.1 = .sent [] (out (vs.map fun y => (mk P ω h.pend y).up.1))
        (((C.vers false q).map (·.u)).flatMap (oU P ω K h.pend) : List _) false ∧
      RI K (C.add E q).pays (C.add E q).forms C.L ld τ r.2.1 r.2.2
        { V with box := ((vs.map fun y => recs (mk P ω h.pend y).up.1).sum + V.box.1, V.box.2 ++ X) } := by
  refine (den_name _ I (news_nodup C q) fun z m => ?_).bind ?_
  · obtain ⟨y, my, e⟩ := List.mem_map.1 (mem_news m).1
    obtain ⟨p, f, b, g⟩ := I.named hK hp x my
    cases (e ▸ f).symm.trans (look_news m)
    exact ⟨(mem_news m).2.1, e ▸ b, g, e ▸ n y my⟩
  rintro h' ⟨J, e⟩
  have lv : ∀ y ∈ C.vers false q, ∃ p e0, (C.add E q).pays.lookup y.u = some p ∧ K.pays.lookup y.u = some (p s) ∧
      ((p false).common = (p s).common ∧ sizeOf P (p false) = sizeOf P (p s)) ∧ h.pend.lookup y.u = some e0 ∧
      h'.plans.lookup y.u = some (e0.can ω) ∧ Srv P ω V.adr (p s) e0 := fun y m => by
    obtain ⟨p, f, -⟩ := I.named hK hp x m
    obtain ⟨b, c, e0, g, k⟩ := J.live _ _ f
    exact ⟨p, e0, f, b, c, e ▸ g, k, ((J.pend _ _ b).2.2.2 _ g).1⟩
  refine (DenS.each (Q := fun y b => b = (mk P ω h.pend y).up.1) _ fun y m => ?_).bind fun ys hy => (DenS.need _).bind fun _ ht =>
    (DenS.each (Q := fun u b => List.Perm b (oU P ω K h.pend u)) _ (List.forall_mem_map.2 fun y m => ?_)).bind
      fun os ho => .of (.pure rfl) ?_
  · obtain ⟨p, e0, b, -, c, d, f, v⟩ := lv _ (hv y m).1
    simp only [mk, d]; exact den_show b f v c
  · obtain ⟨p, e0, b, k, c, d, f, v⟩ := lv _ m
    simp only [oU, mk, k, d, Option.toList_some, List.flatMap_singleton]; exact den_open b f v c.2
  cases f2_eq hy
  rw [zip_map]
  have ky : ∀ c, c ∈ X.map (·.1) ↔ ∃ y ∈ vs, c ∈ (mk P ω h.pend y).up.1.pts := fun c => by
    simp only [List.mem_map, hX, pts_eq]
    exact ⟨fun ⟨z, ⟨y, a, b⟩, c⟩ => ⟨y, a, z, b, c⟩, fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩
  exact ⟨ht, congrArg (Ans.sent _ _ · _) (Quot.sound (f2_perm ho)), J.wal, ⟨by rw [List.map_map, J.box.1]; rfl, J.box.2.app
    ⟨fun c => by rw [look_none, look_none, ky]; simp, fun c l g => by simpa using look_mem g,
      fun c l g => .inr (let ⟨y, a, b⟩ := (hX _).1 (look_mem g); ⟨_, List.mem_map_of_mem a, e ▸ b⟩),
      List.forall_mem_map.2 fun y a c b g => look_none.1 g ((ky c).2 ⟨y, a, b⟩)⟩⟩, J.took, J.tab X, J.adr,
    J.adr0, J.nd, J.pend, J.pend0, J.live, J.live0, J.u1, J.u2, J.u3,
    List.forall_mem_append.2 ⟨fun r m => (J.a1 r m).imp_left (List.mem_append_left _), List.forall_mem_map.2 fun y m =>
      ⟨(hv y m).2.1, e ▸ rfl, e ▸ (hv y m).2.2⟩⟩, J.gvn⟩
variable (E P ω s) in
abbrev RC (C : Pub G) := RInv E P ω s (C.K s) C.pays C.forms C.L C.landed C.t
variable (E P ω s C σ) in
def Done (q : Query G) (r : Ans G × Hon U × Aux) : Prop := (answer E SC ω s C σ q).1 = r.1 ∧
  RC E P ω s (C.after E q r.1) r.2.1 r.2.2 (view (answer E SC ω s C σ q).2)
local notation "RS" q:max => DenS ω t (stepT P E s t C h a q) (Done E P ω s C σ q)
theorem den_addr (w) : DenS ω t (execT P s t C h (.addr w)) fun h' => h' = h ∧
    ∀ k ∈ List.range ((adrs (C.K s) w).length + 1), pkv ω w k ≠ pkv ω w ((adrs (C.K s) w).length + 1) := by
  refine (DenS.needAll (fun k => !decide (pkv ω w k = pkv ω w ((adrs (C.K s) w).length + 1))) fun k _ => ?_).bind
    fun _ g => .of (.pure rfl) ⟨rfl, fun k m => by simpa using g k m⟩
  exact (Den.eqT _ _).bind (.pure rfl)
theorem run_addr (I : RC E P ω s C h a (view σ)) (w) :
    (σ.run SC ω C [w] (SC).addr).1 = some (adv ω w ((adrs (C.K s) w).length + 1)) ∧ view (σ.run SC ω C [w] (SC).addr).2 =
      { view σ with cur := fun w' => ([(w, { (view σ).cur w with n := ((view σ).cur w).n + 1 })].lookup w').getD ((view σ).cur w') } :=
  run_eq (l := [_]) (by
    simp only [scheme, List.map_cons, List.head?_cons, Option.map_some, View.held, adv]; rw [(I.wal w).1, ← (I.wal w).2]; rfl)
theorem exec_ask {lo hi x} : (σ.exec SC ω s C (.ask lo hi x)).1 = none ∧ view (σ.exec SC ω s C (.ask lo hi x)).2 = view σ := by
  cases x with
  | out => exact ⟨rfl, rfl⟩
  | decoy w d => exact run_ro rfl
  | note x => simp only [Priv.exec, Priv.alg]; cases σ.took.lookup x; exacts [⟨rfl, rfl⟩, run_ro rfl]
theorem seen_ver {i β y} (hp : C.P E (.seen i β)) (x : onShow P allShown E C (.seen i β) β) (e0 : ∀ d, C.vers d (.seen i β) = [y])
    (ea : answer E SC ω s C σ (.seen i β) = (σ.exec SC ω s C (i s)).2.show SC (C.pre s (.seen i β)) (some y)
      ((σ.exec SC ω s C (i s)).1.map (·, false))) (r : Ran E P ω s t C h σ a (i s) y) :
    DenS ω t (if planned P E s C (.seen i β) then execT P s t C h (i s) >>= fun h => revealT P E s t C (.seen i β)
      (C.vers false (.seen i β)) (·.head?.map .inl) (fun _ => true) h a else pure (.fail, h, a)) (Done E P ω s C σ (.seen i β)) := by
  obtain ⟨I0, r2, h', I, r0, r⟩ := r
  have pl := I.planned hp x (by rw [e0, e0])
  rw [e0, List.forall_mem_singleton] at pl
  split <;> rename_i c
  swap; · exact .of (.pure rfl) ⟨by rw [ea, r0 (mt pl.2 c)]; rfl, by rw [ea, r0 (mt pl.2 c)]; exact I0.tock⟩
  refine r.bind ?_
  rintro h2 ⟨rfl, r1⟩
  rw [if_pos (pl.1 c)] at r1 I
  refine (reveal I (X := (mk P ω h2.pend y).up.2) (by simp [e0]) rfl hp x (e0 false ▸ List.forall_mem_singleton.2 (sv_some (pl.1 c))) fun z m => ?_).imp ?_
  · refine ⟨m, List.mem_append_right _ (List.mem_map_of_mem m), z, List.mem_append_right _ (show z ∈ C.vers s (.seen i β) by
      rwa [e0] at m ⊢), List.mem_singleton.1 (e0 false ▸ m) ▸ pl.1 c, rfl⟩
  rintro ⟨_, r⟩ ⟨-, rfl, J⟩
  simp only [Done, ea, r1, e0, RC, Pub.after, Pub.book, Priv.show, Option.map_some, r2, List.map_singleton,
    List.sum_singleton] at J ⊢
  exact ⟨rfl, J.tock⟩
theorem rstep_seen (hP : P.Ok) (I : RC E P ω s C h a (view σ)) {i β} (al : C.allows E P.M (X P E) (.seen i β)) :
    RS (.seen i β) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, X, Xs] at al
  obtain ⟨⟨⟨x0, x2⟩, hp⟩, ok, -⟩ := al
  have ok := And.intro (ok s) (of_decide_eq_true (x0.1 (by simp)) s)
  simp only [stepT]
  rcases seen_cases (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hp).2) C.t with ⟨w, rfl⟩ | ⟨w, rfl⟩ | c | ⟨-, c2, y, c⟩
  · rw [if_pos ⟨nofun, nofun⟩]
    refine (den_addr _).bind ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I (w s)
    refine .den (.dec _) (.den (.shw _) (.den (.shw _) (.of (.pure rfl) ⟨by simp only [answer, Prod.map, e1]; rfl, ?_⟩)))
    simp only [answer, Prod.map, id, e2, RC, Pub.after, Pub.book]
    exact (I.addAdr (r := .inl _) (fun _ _ c => c.resolve_right (by simp)) g (fun _ _ => id) (fun _ => rfl) fun _ _ => id).tock
  · obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := [w s]) (m := (SC).wake) rfl
    rw [if_pos ⟨nofun, nofun⟩]
    refine .den (.pure rfl) (.of (.pure rfl) ⟨rfl, ?_⟩)
    have : view (answer E SC ω s C σ (.seen (fun d => .wake (w d)) β)).2 = view σ := by
      simp only [answer]; refine Eq.trans ?_ e2; simp [Priv.show, Priv.exec, Priv.alg, e1, Book.who, view]
    have e : C.add E (.seen (fun d => .wake (w d)) β) = C.toHist := by simp [Pub.add, Pub.news, Pub.vers, Ins.ver]
    simp only [this, RC, Pub.after, Pub.book, e]; exact I.tock
  · obtain ⟨_, _, _, hi⟩ := c s
    rw [hi]
    refine .of (a := (.fail, h, a)) (by split <;> exact .pure rfl) ?_
    simp only [Done, answer, hi, exec_ask.1, Option.map_none, Priv.show, exec_ask.2]; exact ⟨trivial, I.tock⟩
  · have := seen_ver (t := t) (s := s) (ω := ω) (σ := σ) (h := h) (a := a) hp (x2.resolve_left c2) fun d => congrArg Option.toList (c d)
    have c := c s
    cases hi : i s <;> rw [hi] at ok c this <;> cases c
    · exact this (by simp only [answer, hi]; rfl) (exec_pay hP I ok.1 ok.2)
    · exact this (by simp only [answer, hi]; rfl) (exec_redo I ok.1)
theorem unseen_ver {i y} (ea : answer E SC ω s C σ (.unseen s i) = (.sent ((σ.exec SC ω s C i).1.elim [] (·.reqs)) none 0 false,
      { (σ.exec SC ω s C i).2 with ups := σ.ups ++ ((σ.exec SC ω s C i).1.bind (·.made)).toList.map (y, ·) }))
    (r : Ran E P ω s t C h σ a i y) :
    DenS ω t (execT P s t C h i >>= fun h => pure (.sent [] none 0 false, h, a)) (Done E P ω s C σ (.unseen s i)) := by
  obtain ⟨-, -, h', I, -, r⟩ := r
  refine r.bind fun h ⟨e, r1⟩ => .of (.pure rfl) ?_
  simp only [Done, ea, r1, RC, Pub.after, Pub.book, Function.update_self, e]
  cases c : sv P h'.pend y <;> rw [c] at I <;> exact ⟨rfl, I⟩
theorem rstep_unseen (hP : P.Ok) (I : RC E P ω s C h a (view σ)) {d i} (al : C.allows E P.M (X P E) (.unseen d i)) : RS (.unseen d i) := by
  simp only [Pub.allows, Bool.and_eq_true, X, Xs] at al
  have ok := al.2
  simp only [stepT]
  split
  swap
  · rename_i c
    refine .den (.pure rfl) (.of (.pure rfl) ?_)
    simp only [Done, answer, ne_eq, c, not_false_eq_true, if_true, RC, Pub.after, Pub.book, Function.update_of_ne (Ne.symm c)]
    exact ⟨trivial, I.tock⟩
  subst d
  cases i with
  | addr w =>
    refine (den_addr w).bind (f := fun h => keyT (C.K s) h (.addr w) >>= _) ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I w
    refine .den (Den.bind (.dec _) (.pure rfl)) (.of (.pure rfl) ⟨by simp [answer], ?_⟩)
    have : view (answer E SC ω s C σ (.unseen s (.addr w))).2 = { view (σ.run SC ω C [w] (SC).addr).2 with
        adr := σ.adr ++ [(C.t, adv ω w ((adrs (C.K s) w).length + 1))] } := by simp [answer, e1, view]
    simp only [this, e2, RC, Pub.after, Pub.book, Function.update_self]
    exact (I.addAdr (fun _ _ c => by split <;> rename_i d; exacts [by rw [d.1, d.2], c.resolve_right fun c => d c.2]) g
      (fun r x => by cases r; exacts [id, look_app]) (fun c => look_new (I.adr0.1 _ c))
      fun x c b => (look_ne fun e => c (congrArg _ e)).trans b).tock
  | pay => exact unseen_ver (by simp [answer, Ins.ver]) (exec_pay hP I ok (of_decide_eq_true al.1.1 (by simp)))
  | redo => exact unseen_ver (by simp [answer, Ins.ver]) (exec_redo I ok)
  | wake w =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, RC, Pub.after, Pub.book, Function.update_self]
    erw [(run_ro (ws := [w]) (m := (SC).wake) rfl).2]
    exact I.tock
  | ask =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, RC, Pub.after, Pub.book, Function.update_self,
      exec_ask.1, Option.elim, List.foldl_nil, exec_ask.2]
    exact I.tock
theorem rstep_hear (I : RC E P ω s C h a (view σ)) (x y) : RS (.hear x y) := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := ((C.K s).seen.lookup x).getD []) (m := (SC).hear x y) rfl
  refine .of (.pure rfl) ⟨by simp [answer, e1, Priv.show, opened], ?_⟩
  have : view (answer E SC ω s C σ (.hear x y)).2 = view σ := by
    refine Eq.trans ?_ e2; simp [answer, Priv.show, e1, view]
  rw [this]; exact I.tock
theorem find_all {vs : List Ver} : ∀ x : List (Bun ⊕ Nat), (∀ z ∈ x.filterMap (·.getRight?), ∃ w,
      vs.find? (·.s = z) = some w.1 ∧ σ.ups.find? (·.1.s = z) = some w) → ∃ l, x.mapM σ.find = some l ∧
    l.filterMap (·.getLeft?) = x.filterMap (·.getLeft?) ∧ l.filterMap (·.getRight?) ⊆ σ.ups ∧
    (l.filterMap (·.getRight?)).map (·.1) = x.filterMap fun z => z.getRight?.bind fun s => vs.find? (·.s = s)
  | [], _ => ⟨[], rfl, rfl, nofun, rfl⟩
  | .inl y :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x g
    exact ⟨.inl y :: l, by simp [List.mapM_cons, a, Priv.find], congrArg (y :: ·) b, c, d⟩
  | .inr z :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x fun z m => g z (.tail _ m)
    obtain ⟨w, e1, e2⟩ := g z (.head _)
    exact ⟨.inr w :: l, by simp only [List.mapM_cons, a, Priv.find, Sum.elim_inr, e2]; rfl, b,
      List.cons_subset.2 ⟨List.mem_of_find?_eq_some e2, c⟩,
      by simp only [List.filterMap_cons, Sum.getRight?_inr, Option.bind_some, e1, ← d]; rfl⟩
theorem RInv.up (I : RI K ps fs L ld τ h a V) {w} : w ∈ V.ups ↔ w.1 ∈ K.vers ∧ sv P h.pend w.1 ∧ w.2 = Logged.mk P ω h.pend w.1 := by
  rw [I.u1, List.mem_map]
  exact ⟨fun ⟨y, m, e⟩ => e ▸ ⟨(List.mem_filter.1 m).1, (List.mem_filter.1 m).2, rfl⟩,
    fun ⟨b, c, d⟩ => ⟨w.1, List.mem_filter.2 ⟨b, c⟩, d ▸ rfl⟩⟩
theorem valid_perm {b b' B} (p : b.Perm b') : valid P L b B = valid P L b' B := by
  rw [valid, valid, decide_eq_decide]
  simp only [Fresh, files, p.mem_iff, (p.flatMap_right _).mem_iff, ((p.flatMap_right _).filter _).nodup_iff,
    Multiset.coe_eq_coe.2 (p.map blank)]
theorem RInv.srv (I : RI K ps fs L ld τ h a V) {u} (c : (h.pend.lookup u).isSome) : ∃ p e, K.pays.lookup u = some p ∧
    h.pend.lookup u = some e ∧ Srv P ω V.adr p e ∧
    List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins := by
  obtain ⟨e, c⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨p, b⟩ := Option.ne_none_iff_exists'.1 fun n => by rw [I.pend0 u n] at c; cases c
  exact ⟨p, e, b, c, ((I.pend _ _ b).2.2.2 e c).1, ((I.pend _ _ b).2.2.2 e c).2.1⟩
theorem RInv.clash (I : RI K ps fs L ld τ h a V) {H : Hist G} (hH : ∀ u p, H.pays.lookup u = some p → K.pays.lookup u = some (p s))
    {y z x} (b : (h.pend.lookup y.u).isSome) (b' : (h.pend.lookup z.u).isSome) (c : Clash P s H y z x) :
    ∃ v, (x, v) ∈ dated P (Logged.mk P ω h.pend y).up.1 ∧ (x, v) ∈ dated P (Logged.mk P ω h.pend z).up.1 := by
  have dm : ∀ {y : Ver} {e q}, h.pend.lookup y.u = some e → q < e.e.N → x ∈ span P y.r →
      (x, (e.real ω).word (Ho ω) 0 0 (.nf q x)) ∈ dated P (Logged.mk P ω h.pend y).up.1 := fun c l m => by
    rw [Logged.mk, c, made, dated_eq]; exact List.mem_flatMap.2 ⟨_, List.mem_range.2 l, List.mem_map_of_mem m⟩
  have im : ∀ {y : Ver} {p k}, (h.pend.lookup y.u).isSome → K.pays.lookup y.u = some p → k ∈ p.ins → x ∈ span P y.r → ∃ w,
      h.notes.lookup k = some w ∧ (x, EV (tm (.nf w.a w.x x))) ∈ dated P (Logged.mk P ω h.pend y).up.1 := fun b c m d => by
    obtain ⟨p, e, c', f, v, i⟩ := I.srv b
    cases c.symm.trans c'
    obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨_, g, w, g1, g2, rfl⟩ := (f2_get i).1 m
    have l : j < (e.can ω).e.ci.length := by have := lt_of m; have := v.lt; simp [Pl.can, Pl.ord]; omega
    have := dm (q := (perm (e.can ω).e.ci).idxOf j) f (by
      simpa [perm_len, Pl.can, Pl.ord] using List.idxOf_lt_length_of_mem ((perm_perm _).symm.subset (List.mem_range.2 l))) d
    rw [Pl.real, ← word_ev, rid, Ent.inAt, perm_idx l, show (e.can ω).e.ins[j]? = _ from g] at this
    exact ⟨w, g1, g2 ▸ this⟩
  obtain ⟨c1, c2, u | ⟨p, f, p', f', k, m, m'⟩⟩ := c
  · obtain ⟨p, e, -, f, v, -⟩ := I.srv b
    exact ⟨_, dm (q := 0) f (by have := v.lt; omega) c1, dm (u ▸ f) (by have := v.lt; omega) c2⟩
  · obtain ⟨w, g, d⟩ := im b (hH _ _ f) m c1; obtain ⟨w', g', d'⟩ := im b' (hH _ _ f') m' c2
    cases g.symm.trans g'; exact ⟨_, d, d'⟩
theorem files_pw {i} {b : List Bun} (d : (files P i b).Nodup) :
    b.Pairwise fun Y Z => ∀ v, ((i + P.g) / P.E, v) ∈ dated P Y → ((i + P.g) / P.E, v) ∉ dated P Z := by
  rw [files, List.filter_flatMap, List.nodup_flatMap] at d
  exact d.2.imp fun c v m m' => c (List.mem_filter.2 ⟨m, by simp⟩) (List.mem_filter.2 ⟨m', by simp⟩)
theorem RInv.a2 (I : RI K ps fs L ld τ h a V) {r} (m : r ∈ a.ups) : (h.pend.lookup r.1.u).isSome :=
  let ⟨_, _, _, _, c, e⟩ := I.a1 r m; (Prod.mk.inj e).1 ▸ sv_some c
theorem rstep_build (I : RC E P ω s C h a (view σ)) {k x β} (al : C.allows E P.M (X P E) (.build k x β)) : RS (.build k x β) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, X, Xs] at al
  have no : ∀ k, k ≠ .none → (∀ l, (x s).mapM σ.find = some l →
      (SC).build k (l.map (·.map id (·.2.up))) ω C.t C.L [] σ.box = (none, [], σ.box)) →
      Done E P ω s C σ (.build k x β) (.fail, h, a) := fun k c e => by
    cases l1 : (x s).mapM σ.find
    · simp only [Done, answer, l1]; exact ⟨rfl, I.tock⟩
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ws := []) (e _ l1)
    simp only [Done, answer, l1, Option.elim, if_neg c, Prod.map, e1, id, e2]
    exact ⟨trivial, I.tock⟩
  by_cases mg : k = .merged
  · subst mg; exact .of (.pure rfl) (no _ nofun fun _ _ => by simp [scheme])
  obtain ⟨⟨x1, hp⟩, bk, -⟩ := al
  obtain ⟨x1, x4, -⟩ := x1.resolve_left mg
  obtain ⟨p1, p2⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2
  replace p1 : ((x false).filterMap (·.getLeft?)).Perm ((x s).filterMap (·.getLeft?)) := by cases s; exacts [.refl _, p1]
  have pu : ((C.vers false (.build k x β)).map (·.u)).Perm ((C.vers s (.build k x β)).map (·.u)) := by
    cases s; exact .refl _
    split at p2; exacts [p2, by simpa [Function.comp_def, Ver.form] using p2.map (·.u)]
  have same : ∀ z y w, (C.K s).vers.find? (·.s = z) = some y → σ.ups.find? (·.1.s = z) = some w → w.1 = y := fun z y w e1 e2 =>
    I.u3 _ (I.up.1 (List.mem_of_find?_eq_some e2)).1 _ (List.mem_of_find?_eq_some e1) (by
      have := List.find?_some e1; have := List.find?_some e2; simp_all)
  have pl := RInv.planned (q := .build k x β) I hp x1 pu
  by_cases n : ∀ y ∈ C.vers s (.build k x β), sv P h.pend y
  swap
  · rw [show stepT P E s t C h a (.build k x β) = pure (.fail, h, a) by
      cases k; exacts [if_neg (mt pl.1 n), if_neg fun c => n (pl.1 c.1), rfl]]
    simp only [not_forall] at n
    obtain ⟨y, m, n⟩ := n
    obtain ⟨z, mz, b⟩ := List.mem_filterMap.1 m
    have : (x s).mapM σ.find = none := mapM_none mz (by
      cases z; cases b
      rename_i z
      cases c : σ.ups.find? (·.1.s = z) with
      | none => simp only [Priv.find, Sum.elim_inr, c]; rfl
      | some w => exact absurd (same z y w b c ▸ (I.up.1 (List.mem_of_find?_eq_some c)).2.1) n)
    exact .of (.pure rfl) ⟨by simp only [answer, this]; rfl, by simp only [answer, this]; exact I.tock⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := find_all (σ := σ) (vs := (C.K s).vers) (x s) fun z m => by
    obtain ⟨y, b⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ y ∈ (C.K s).vers, decide (y.s = z) by
      simpa using bk s z m))
    obtain ⟨z', mz, e⟩ := List.mem_filterMap.1 m
    have c := (I.up (w := (y, mk P ω h.pend y))).2 ⟨List.mem_of_find?_eq_some b, n y (List.mem_filterMap.2 ⟨z', mz, by rw [e]; exact b⟩), rfl⟩
    obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ w ∈ σ.ups, decide (w.1.s = z) from
      ⟨_, c, by have := List.find?_some b; exact this⟩))
    exact ⟨w, same z y w b d ▸ b, d⟩
  replace l4 : _ = C.vers s (.build k x β) := l4
  have tr := fun w m => I.up.1 (l3 (a := w) m)
  have n0 : ∀ y ∈ C.vers false (.build k x β), (h.pend.lookup y.u).isSome := fun y m => by
    obtain ⟨z, b, c⟩ := List.mem_map.1 (pu.subset (List.mem_map_of_mem m)); exact c ▸ sv_some (n z b)
  have op : (opened (C.K s) (l.filterMap (·.getRight?))).Perm
      (((C.vers false (.build k x β)).map (·.u)).flatMap (oU P ω (C.K s) h.pend)) := by
    refine (List.Perm.of_eq ?_).trans (pu.symm.flatMap_right _)
    rw [← l4, List.map_map, List.flatMap_map]
    exact List.flatMap_congr fun w m => by rw [(tr w m).2.2]; rfl
  cases k with
  | none =>
    rw [stepT, if_pos (pl.2 n)]
    refine (reveal I (X := []) (vs := []) (by simp) rfl hp x1 n0 nofun).imp ?_
    rintro ⟨_, r⟩ ⟨-, rfl, J⟩
    simp only [Done, answer, l1, Option.elim, if_true]
    exact ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), by
      simp only [List.map_nil, List.sum_nil, zero_add, List.append_nil] at J; exact J.tock⟩
  | merged => exact absurd rfl mg
  | block =>
    have pt : ((C.vers false (.build .block x β)).map fun y => (y.u, y.r, y.f)).Perm
        ((l.filterMap (·.getRight?)).map fun w => (w.1.u, w.1.r, w.1.f)) := by
      refine List.Perm.trans ?_ (.of_eq (List.map_map (f := fun w : Ver × Made G => w.1) (g := fun y : Ver => (y.u, y.r, y.f))))
      rw [l4]; cases s; exacts [.refl _, x4 (by simp) rfl]
    have pm : ∀ {γ : Type} (f : Bun → γ) (g : Bun × Tab → γ), ((l.map (·.map id (·.2.up))).map (·.elim f g)).Perm (((x false).filterMap (·.getLeft?)).map f ++
        (C.vers false (.build .block x β)).map fun y => g (mk P ω h.pend y).up) := fun f g => by
      have := pt.symm.map fun z => g (mk P ω h.pend ⟨0, z.1, z.2.1, z.2.2⟩).up
      rw [List.map_map, List.map_map] at this
      exact ((List.Perm.of_eq (by rw [List.map_map]; exact List.map_congr_left fun z _ => by cases z <;> rfl)).trans
        (sum_perm f (fun w => g w.2.up) l)).trans (((l2 ▸ p1).symm.map f).append
        ((List.Perm.of_eq (List.map_congr_left fun w m => by rw [(tr w m).2.2]; rfl)).trans this))
    generalize hv : C.vers false (.build .block x β) = vs at n0 pm
    generalize hs : (x false).filterMap (·.getLeft?) = ss at p1 pm
    have hH : ∀ u p, (C.add E (.build .block x β)).pays.lookup u = some p → (C.K s).pays.lookup u = some (p s) := fun u p f =>
      (look_cases f).elim (fun e => (I.live _ _ e).1) fun e => (mem_news (look_mem e.2)).2.2 s
    have bl : (vs.flatMap fun y => ((C.add E (.build .block x β)).pays.lookup y.u).toList.map fun p =>
        blank (bunOf P (p false) y 0)) = (vs.map fun y => (mk P ω h.pend y).up.1).map blank := by
      rw [List.map_map, List.map_eq_flatMap]
      refine List.flatMap_congr fun y m => ?_
      obtain ⟨p, f, b, d⟩ := I.named rfl hp x1 (hv ▸ m)
      obtain ⟨_, e, b', c, v, -⟩ := I.srv (n0 y m)
      cases b.symm.trans b'
      have := v.pub
      simp only [Side.common, Prod.mk.injEq] at d this
      simp only [f, Option.toList_some, List.map_singleton, Function.comp, mk, c, bunOf, d.2, d.1.2]
      rw [← this.1, ← this.2.1, ← this.2.2.1, ← this.2.2.2.1]; rfl
    have bd : (SC).build .block (l.map (·.map id (·.2.up))) ω C.t C.L [] σ.box = if (∀ Y ∈ ss, Proved a.B Y) ∧
        valid P C.L (ss ++ vs.map fun y => (mk P ω h.pend y).up.1) ((vs.map fun y => recs (mk P ω h.pend y).up.1).sum + a.B)
        then (some ↑(ss ++ vs.map fun y => (mk P ω h.pend y).up.1), [], (vs.map fun y => recs (mk P ω h.pend y).up.1).sum + σ.box.1,
          σ.box.2 ++ ((l.map (·.map id (·.2.up))).map (·.elim (fun _ => []) (·.2))).flatten)
        else (none, [], σ.box) := by
      have : (l.map (·.map id (·.2.up))).filterMap Sum.getLeft? = (x s).filterMap (·.getLeft?) := by
        rw [← l2, List.filterMap_map]; exact List.filterMap_congr fun z _ => by cases z <;> rfl
      simp only [scheme, this, ← p1.mem_iff, valid_perm (pm id (·.1)), Multiset.coe_eq_coe.2 (pm id (·.1)), (pm 0 (recs ·.1)).sum_eq,
        List.sum_append, List.sum_eq_zero (l := List.map (0 : Bun → Multiset (Bun × Nat)) ss) (by simp), zero_add, true_and,
        List.map_id, id, show σ.box.1 = a.B from I.box.1]
    simp only [stepT, hv, hs]
    split <;> rename_i c
    swap
    · refine .of (.pure rfl) (no _ nofun fun _ e => ?_)
      cases l1.symm.trans e
      refine bd.trans (if_neg fun ⟨d, g⟩ => c ⟨pl.2 n, ?_⟩)
      obtain ⟨-, g2, g3, g4⟩ := of_decide_eq_true g
      obtain ⟨-, f2, f3⟩ := List.pairwise_append.1 (files_pw g3.2)
      refine ⟨⟨(List.pairwise_map.1 f2).imp_of_mem fun m m' f c => ?_, fun y m r m' b mb o c => ?_⟩, d,
        fun Y m => g2 Y (List.mem_append_left _ m), ⟨fun z m => g3.1 z (List.flatMap_append ▸ List.mem_append_left _ m),
          (List.nodup_append.1 (files_app ▸ g3.2)).1⟩,
        fun y m => (g2 _ (List.mem_append_right _ (List.mem_map_of_mem m))).1, by rwa [bl, ← List.map_append]⟩
      · obtain ⟨v, c1, c2⟩ := I.clash hH (n0 _ m) (n0 _ m') c; exact f v c1 c2
      obtain ⟨v, c1, c2⟩ := I.clash hH (n0 _ m) (I.a2 m') c
      rw [← (I.a1 r m').2.1] at c2
      rcases List.mem_append.1 (List.zipIdx_append ▸ mb) with mb | mb
      · exact g3.1 _ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), c1⟩)
          (List.mem_flatMap.2 ⟨b, mb, mem_files.2 ⟨rfl, _, o, c2⟩⟩)
      · obtain rfl : b = (ss, C.L.length) := by simpa using mb
        exact f3 _ o _ (List.mem_map_of_mem m) v c2 c1
    subst hv
    refine (reveal I (fun z => (pm (fun _ => []) (·.2)).flatten.mem_iff.trans (by simp [-Prod.exists])) rfl hp x1 n0 fun y m => ⟨m, List.mem_append_right _ (List.mem_map_of_mem m), ?_⟩).imp ?_
    · obtain ⟨z, b, e⟩ := List.mem_map.1 (pt.subset (List.mem_map_of_mem m))
      exact ⟨z.1, (tr z b).1, (tr z b).2.1, e⟩
    rintro ⟨_, r⟩ ⟨fr, rfl, J⟩
    obtain ⟨d1, d2, -, d4, d5⟩ := c.2.2
    obtain ⟨e1, e2⟩ := run_ro (P := P) (ws := []) (bd.trans (if_pos ⟨d1, decide_eq_true ⟨List.forall_mem_append.2
      ⟨fun Y m => (d1 Y m).imp_right fun g j o => Multiset.mem_add.2 (.inr (g j o)), List.forall_mem_map.2 fun y m => ⟨by
        obtain ⟨_, e, -, c, v, -⟩ := I.srv (n0 y m)
        have : 2 ≤ (e.real ω).N := v.lt.1
        simp [mk, c, made, bun, Bun.Form]; omega, fun j o => Multiset.mem_add.2 (.inl (Multiset.mem_of_le
          (List.le_sum_of_mem (List.mem_map_of_mem m)) (List.mem_map_of_mem (List.mem_range.2 o))))⟩⟩,
      List.forall_mem_append.2 ⟨d2, List.forall_mem_map.2 fun y m => ⟨d4 y m, by simp [mk, made, bun]⟩⟩,
      of_decide_eq_true fr, by rwa [bl, ← List.map_append] at d5⟩⟩))
    simp only [Done, answer, l1, Option.elim, reduceCtorEq, if_false, Prod.map, e1, id, e2]
    exact ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), J.tock⟩
end PrivacyGame.Logged
