import InBand.LoggedStepNaming
/-! Showing bundles and openings -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T} {C : Pub (sig U)} {a : Aux}
  {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)} {t : Bool → Bool}
local notation "G" => sig U
theorem PubOk.fit (k : PubOk P E C a W) {u p} (b : C.pays.lookup u = some p) : Fit P p := fun d =>
  (k.pays _ (look_mem b) d).2 ▸ (k.bk d _ (look_mem (k.pays _ (look_mem b) d).1)).1
theorem Inv.plan {W0} (I : Inv P E C a W σ) (k : PubOk P E C a W0) {i u p} (b : C.toHist.At i u p) : ∃ e,
    σ.h.plans.lookup u = some e ∧ Ent0 P σ.h (C.K σ.s) (p σ.s) e ∧ e.e.ci = σ.π.getD (2 * i) [] ∧
    e.e.co = σ.π.getD (2 * i + 1) [] ∧ e.e.co.length = sz P p - 1 ∧ e.e.N = sz P p := by
  obtain ⟨l, e, c, d⟩ := I.link.ent i u p b
  have g := (I.link.pend u _ (k.pays _ (look_mem b.1) σ.s).1).2 e c
  exact ⟨_, d, ⟨g.1, g.2, g.3, g.4⟩, rfl, rfl, l.2, g.4.trans (k.pays _ (look_mem b.1) σ.s).2⟩
theorem Inv.rid {W0} (I : Inv P E C a W σ) (k : PubOk P E C a W0) {i p y e} (b : C.toHist.At i y.u p)
    (c : σ.h.plans.lookup y.u = some e) (f : 0 ≤ (p σ.s).rest (C.K σ.s) y.f) (κ) :
    Int σ.h ((Loc.key i p y κ).sym E σ.s σ.π) (rid e y.r y.f κ) := by
  obtain ⟨e', c', g, ci, -⟩ := I.plan k b
  cases c.symm.trans c'
  cases κ with
  | chg => exact .chg c (by rw [g.w]; simp only [Side.rest] at f ⊢; omega)
  | nf q x =>
    simp only [Loc.sym, Pos.label, Logged.rid, Ent.inAt, ci, slotAt]
    generalize (perm _).getD q 0 = j
    cases d : (p σ.s).ins[j]? with
    | none => rw [List.getElem?_eq_none (by rw [← g.ins.length_eq]; simpa using d)]; exact .dm c
    | some z => obtain ⟨_, d1, w, d2, d3, rfl⟩ := (f2_get g.ins).1 d; rw [d1, ← d3]; exact .nf d2
  | _ => constructor; exact c
theorem f2_zip {α : Type} [BEq α] [LawfulBEq α] {R : α → Nat → Prop} {l vs} (f : List.Forall₂ R l vs) {x} (m : x ∈ l) :
    R x (((l.zip vs).lookup x).getD 0) := List.forall₂_zip f (zip_look f.length_eq.symm m)
abbrev Any : Bool → List (List Nat) → Hon U → Prop := fun _ _ _ => True
variable (P C) in
def Shown (W : List (Loc U × Nat)) (y : Ver) (Y : Bun) : Prop := ∃ i p wd, C.toHist.At i y.u p ∧
  Y = bunOf P (p false) y wd ∧ ∀ κ ∈ keysOf P (sz P p) y.r, (.key i p y κ, wd κ) ∈ W
theorem sim_show (k : PubOk P E C a W) {y p} {K : Bool → Hon U → Bun → Play Tag} (hy : tri y ∈ a.tr)
    (b : C.pays.lookup y.u = some p) (f : ∀ d, 0 ≤ (p d).rest (C.K d) y.f)
    (h : ∀ Y W', W ⊆ W' → Shown P C W' y Y → PubOk P E C a W' → SimAt P N ω C a (fun s h => K s h Y) (InvJ P E C a W' Any)) :
    SimAt P N ω C a (fun s h => showT P (t s) C.toHist h y (K s h)) (InvJ P E C a W Any) := by
  have o : C.toHist.At _ y.u p := ⟨b, rfl⟩
  let en := fun h : Hon U => (h.plans.lookup y.u).getD (entry P false C h (p false) 0)
  have he : ∀ W σ, PubOk P E C a W → Inv P E C a W σ → σ.h.plans.lookup y.u = some (en σ.h) := fun W σ k I => by
    obtain ⟨e, c, -⟩ := I.plan k o; simp [en, c]
  refine Sim.mono (showAll (J := fun _ _ h => h.plans.lookup y.u = some (en h)) (l := .key _ p y)
    (x := fun _ h κ => rid (en h) y.r y.f κ) (K := fun s h vs => K s h (bunOf P (p false) y fun κ =>
      (((keysOf P (sz P p) y.r).zip vs).lookup κ).getD 0)) (keysOf P (sz P p) y.r) k (fun κ m => ⟨?_, fun W' σ s I =>
        ⟨I.1.rid k o I.2 (f _) κ, trivial⟩⟩)
    fun vs W' s z k' => (h _ W' s ⟨_, p, _, o, rfl, fun κ m => f2_zip z m⟩ k').weak fun _ _ I _ => ⟨I.1, trivial⟩)
    fun σ n I F => ⟨⟨I.1, he W σ k I.1⟩, fun _ _ g => by simp only [showT, b, he W σ k I.1]; exact g⟩
  cases κ <;> try trivial
  simp [keysOf] at m; exact ⟨hy, o, m.1, m.2, k.fit b⟩
variable (P) in
def Lists (u : Nat) (p : Pay G) (Y : List (Nat × (Ad × Nat) × Opn Nat)) (s : Bool) (_ : List (List Nat)) (h : Hon U) : Prop :=
  ∃ e, h.plans.lookup u = some e ∧ (opens (sz P p) (p s) e.e.co).map (·.1) = Y.map (·.2.2.q)
theorem sim_open (k : PubOk P E C a W) {u p} {K : Bool → Hon U → _ → Play Tag} (b : C.pays.lookup u = some p)
    (h : ∀ Y W', W ⊆ W' → PubOk P E C a W' → SimAt P N ω C a (fun s h => K s h Y) (InvJ P E C a W' (Lists P u p Y))) :
    SimAt P N ω C a (fun s h => openT P s (t s) C.toHist h u (K s h)) (InvJ P E C a W Any) := by
  obtain ⟨i, o⟩ : ∃ i, C.toHist.At i u p := ⟨_, b, rfl⟩
  let en := fun h : Hon U => (h.plans.lookup u).getD (entry P false C h (p false) 0)
  refine Sim.obs (fun s π => opens (sz P p) (p s) (π.getD (2 * i + 1) [])) (fun τ c π f => c.opens f o) fun ol => ?_
  refine Sim.mono (I' := InvJ P E C a W fun s _ h => h.plans.lookup u = some (en h) ∧ opens (sz P p) (p s) (en h).e.co = ol)
    (p' := fun s h => each (fun g => shw (tm (rid (en h) 0 0 (.B g)))) (List.range ((sz P p + 1) / 2)) fun bs =>
      each (fun o : OI => shw (tm (rid (en h) 0 0 (.out o.1)))) ol fun _ =>
      each (fun o : OI => shw (tm (rid (en h) 0 0 (.pt o.1)))) ol fun _ =>
      each (fun o : OI => shw ((en h).ent.ψ .h (o.1 + 1))) ol fun ψ =>
      each (fun o : OI => shw (tm (U := U) (.co (en h).t 3 (o.1 + 1)))) ol fun rc => K s h ((ol.zip (ψ.zip rc)).map fun o =>
        (u, o.1.2.1, ⟨bs, o.1.1, some (⟨o.1.2.1.1.1, o.1.2.1.2, o.2.1, o.2.2⟩, o.1.2.2)⟩))) ?_ fun σ n ⟨I, e⟩ F => ?_
  swap
  · obtain ⟨x, c, -, -, d, -⟩ := I.1.plan k o
    have : en σ.h = x := by simp [en, c]
    refine ⟨⟨I.1, this ▸ c, by rw [this, d, e]⟩, fun _ _ g => ?_⟩
    rw [this, ← e, ← d] at g; simp only [openT, b, c]; exact g
  refine showAll (l := fun g => .key i p ⟨0, u, 0, 0⟩ (.B g)) _ k (fun _ _ => ⟨trivial, fun _ _ _ I => ⟨.B I.2.1, trivial⟩⟩)
    fun bs W0 s0 z1 k0 => showAll (l := fun o : OI => .key i p ⟨0, u, 0, 0⟩ (.out o.1)) _ k0
      (fun _ _ => ⟨trivial, fun _ _ _ I => ⟨.out I.2.1, trivial⟩⟩) fun ms W1 s1 z2 k1 =>
      showAll (l := fun o : OI => .key i p ⟨0, u, 0, 0⟩ (.pt o.1)) _ k1
      (fun _ _ => ⟨trivial, fun _ _ _ I => ⟨.pt I.2.1, trivial⟩⟩) fun cs W2 s2 z3 k2 => ?_
  have bD : ∀ W' σ, W2 ⊆ W' → Inv P E C a W' σ → σ.h.plans.lookup u = some (en σ.h) →
      List.Forall₂ (fun g b => (rid (en σ.h) 0 0 (.B g), b) ∈ σ.D) (List.range (((en σ.h).e.N + 1) / 2)) bs := fun W' σ s I c => by
    obtain ⟨x, c', -, -, -, -, d⟩ := I.plan k o
    cases c.symm.trans c'; rw [d]
    exact z1.imp fun g v m => by obtain ⟨-, x, j, d⟩ := I.val _ (s (s2 (s1 m))); rwa [j.fn (.B c)] at d
  refine Sim.det (m := fun _ h => each (fun o : OI => shw ((en h).ent.ψ .h (o.1 + 1))) ol)
    (fun σ n I F => Det.each (fun o : OI => ω (.call .pad ((o.1 + 1) :: bs))) _ fun o _ =>
      DetOf.shw ((I.1.ctx F).psi _ (bD _ σ (fun _ => id) I.1 I.2.1))) ?_
  refine showAll (l := fun o : OI => .rcm u o.1 o.2 (((ol.zip cs).lookup o).getD 0) (((ol.zip ms).lookup o).getD 0) bs)
    (x := fun _ h o => .co (en h).t 3 (o.1 + 1)) _ k2 (fun y m => ⟨trivial, fun W' σ s ⟨I, c, e⟩ => ⟨.rc c, ?_⟩⟩)
    fun rc W3 s3 z4 k3 => (h _ W3 (fun _ m => s3 (s2 (s1 (s0 m)))) k3).weak fun _ _ I _ => ⟨I.1, _, I.2.1, by
      rw [I.2.2, List.map_map, ← List.map_fst_zip (l₁ := ol) (l₂ := (ol.map _).zip rc) (by simp [z4.length_eq]), List.map_map,
        List.map_fst_zip (by simp [z4.length_eq])]; rfl⟩
  obtain ⟨-, x, j, d⟩ := I.val _ (s (s2 (f2_zip z2 m)))
  obtain ⟨-, x', j', d'⟩ := I.val _ (s (f2_zip z3 m))
  rw [j.fn (.out c)] at d; rw [j'.fn (.pt c)] at d'
  obtain ⟨x, c', g, -⟩ := I.plan k o
  cases c.symm.trans c'
  simp only [← e, opens, List.mem_filterMap, Option.map_eq_some_iff] at m
  obtain ⟨q, -, z, m, rfl⟩ := m
  refine ⟨_, p, c, b, by rw [m]; rfl, ?_, ⟨d, d'⟩, bD _ σ s I c⟩
  obtain ⟨w, m1, m3⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨z, m2, rfl⟩ := Option.map_eq_some_iff.1 m3
  obtain ⟨v, r1, r2, -⟩ := (f2_get g.outs).1 m1
  have := (out_name (u := 0) (List.mem_of_getElem? m1)).2
  cases r : w.2.1
  · obtain ⟨_, r4, r5⟩ := this.2 r; cases m2.symm.trans r5
    rw [Ent.outAt, r1]; exact r2 _ r4
  · cases m2.symm.trans (this.1 r)
theorem mem_recs {ys : List Bun} {x} (m : x ∈ (ys.map recs).sum) : x.1 ∈ ys := by
  induction ys with
  | nil => simp at m
  | cons y l ih =>
    rcases Multiset.mem_add.1 m with m | m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact .head _
    · exact .tail _ (ih m)
theorem look_news {q z} (m : z ∈ C.news q) : (C.add E q).pays.lookup z.1 = some z.2 := by
  simp [Pub.add, List.lookup_append, (mem_news m).2.1, look_nd (news_nodup C q) m]
theorem planned_iff {q β} (pp : C.P E q) (j : J (C.add E q) β) (x : onShow P allShown E C q β) (d) :
    planned P E d C q ↔ planned P E false C q := by
  cases d; rfl
  refine and_congr (forall₂_congr fun y m => forall₂_congr fun p b => ?_) ((of_decide_eq_true x).2.2 (by simp)).symm
  obtain ⟨p', b', c⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).1 y m
  cases b.symm.trans b'
  obtain ⟨x0, x1, x3, x8⟩ := (of_decide_eq_true x).1 _ (look_mem b)
  obtain ⟨ln, τ, kp, e⟩ := j.1.perm (look_mem b)
  simp only [Side.common, Prod.mk.injEq] at c
  refine and_congr (x0 (by simp)).symm (and_congr (x1 (by simp)).symm (and_congr
    ⟨fun g i l => (j.2.1 _ (look_mem b) i l).1 ▸ g _ (ln ▸ e i l ▸ (kp i).2 l), fun g i l => ?_⟩
    (and_congr (by rw [show sizeOf P (p false) = _ from x3 (by simp) c.2.2.2, c.2.1, c.2.2.1, c.2.2.2]) (x8 (by simp)).symm)))
  have l' := (kp.symm i).2 (ln ▸ l)
  have := g _ l'; rwa [(j.2.1 _ (look_mem b) _ l').1, ← e _ l', Equiv.apply_symm_apply] at this
variable {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
theorem zip_map {α β} (f : α → β) (l : List α) : l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l <;> simp_all
theorem dated_eq {N v i m r f wd} : dated P (bun P N v i m r f wd) =
    (List.range N).flatMap fun q => (span P r).map fun x => (x, wd (.nf q x)) := by
  simp only [dated, bun, List.flatMap_map, zip_map]
theorem dated_words {Y : Bun} {z} (m : z ∈ dated P Y) : z.2 ∈ Y.words :=
  let ⟨l, b, c⟩ := List.mem_flatMap.1 m; List.mem_append_right _ (List.mem_flatten.2 ⟨l, b, (List.of_mem_zip c).2⟩)
theorem Shown.key {y Y z} (g : Shown P C W y Y) (m : z ∈ dated P Y) :
    ∃ i p q, C.toHist.At i y.u p ∧ z.1 ∈ span P y.r ∧ (.key i p y (.nf q z.1), z.2) ∈ W := by
  obtain ⟨i, p, wd, b, rfl, c⟩ := g
  simp only [bunOf, dated_eq, List.mem_flatMap, List.mem_map] at m
  obtain ⟨q, d, x, e, rfl⟩ := m; exact ⟨i, p, q, b, e, c _ (by simpa [keysOf, e] using d)⟩
theorem Inv.one (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {l l' v} (m : (l, v) ∈ W) (m' : (l', v) ∈ W) :
    l.sym E σ.s σ.π = l'.sym E σ.s σ.π := by
  obtain ⟨-, x, i, d⟩ := I.val _ m; obtain ⟨-, x', i', d'⟩ := I.val _ m'
  exact I.inj k F i i' ((I.ctx F).uniq d d' ▸ .rfl' _)
theorem f2_mem {α β} {R : α → β → Prop} {l l' y} (g : List.Forall₂ R l l') (m : y ∈ l') : ∃ x ∈ l, R x y := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨x, a, b⟩ := (f2_get g).2 m; exact ⟨x, List.mem_of_getElem? a, b⟩
theorem files_app {i} {b b' : List Bun} : files P i (b ++ b') = files P i b ++ files P i b' := by simp [files]
theorem mem_files {i} {b : List Bun} {z} : z ∈ files P i b ↔ z.1 = (i + P.g) / P.E ∧ ∃ Y ∈ b, z ∈ dated P Y := by
  simp [files, and_comm]
theorem Inv.fresh (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {vs ys ss}
    (g : List.Forall₂ (Shown P C W) vs ys) (c : Clear P σ.s C.toHist a C.L vs ss) (d : Pubs P C.toHist a C.L vs ss) :
    Fresh P C.L (ss ++ ys) := by
  have cl : ∀ {y Y y' Y' z}, Shown P C W y Y → Shown P C W y' Y' → z ∈ dated P Y → z ∈ dated P Y' →
      Clash P σ.s C.toHist y y' z.1 := fun g g' m m' => by
    obtain ⟨i, p, q, b, c, d⟩ := g.key m; obtain ⟨i', p', q', b', c', d'⟩ := g'.key m'
    refine ⟨c, c', or_iff_not_imp_left.2 fun u => ?_⟩
    obtain ⟨x, e, e'⟩ := (lab_eq fun v => u v.1).1 (Prod.mk.inj (Sym.lab.inj (I.one k F d d'))).1
    exact ⟨p, b.1, p', b'.1, x, List.mem_of_getElem? e, List.mem_of_getElem? e'⟩
  have out : ∀ Y ∈ ys, ∀ z ∈ dated P Y, ∀ b ∈ (C.L ++ [ss]).zipIdx, z ∉ files P b.2 b.1 := fun Y m z mz b mb f => by
    obtain ⟨y, my, s⟩ := f2_mem g m
    obtain ⟨e, Z, f, j⟩ := mem_files.1 f
    obtain ⟨i, p, q, -, -, w⟩ := s.key mz
    obtain ⟨-, x, t, u⟩ := I.val _ w
    have na := ((I.ctx F).entry (by
      generalize hb : Loc.sym E _ _ _ = b at t; cases t <;> first | trivial | cases hb) ((I.ctx F).hit u)).1
    obtain ⟨y', v⟩ : ∃ y', (y', Z) ∈ a.ups := by
      rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx mb) with o | o
      · exact ((I.chain Z (List.mem_flatten.2 ⟨_, o, f⟩) _ (dated_words j)).resolve_left na).imp fun _ => And.left
      · exact I.shown (d.1 Z (List.mem_singleton.1 o ▸ f)) (dated_words j) na
    exact c.2 y my _ v b mb f (e ▸ cl s (k.ups _ v) mz j)
  refine ⟨fun z m f => ?_, files_app ▸ List.nodup_append.2 ⟨d.2.2.1.2, ?_, fun z m z' m' e => ?_⟩⟩
  · rcases List.mem_append.1 (List.flatMap_append ▸ m) with m | m
    · exact d.2.2.1.1 z m f
    · obtain ⟨Y, m, mz⟩ := List.mem_flatMap.1 m; obtain ⟨b, mb, f⟩ := List.mem_flatMap.1 f
      exact out Y m z mz b (by rw [List.zipIdx_append]; exact List.mem_append_left _ mb) f
  · replace c := c.1; clear d out
    induction g with
    | nil => exact .nil
    | @cons y Y _ _ s g ih =>
      refine (files_app (b := [Y])).symm ▸ List.nodup_append.2 ⟨.filter _ ?_, ih c.of_cons, fun z m z' m' e => ?_⟩
      · obtain ⟨i, p, wd, b, rfl, w⟩ := s
        rw [List.flatMap_singleton, bunOf, dated_eq, List.nodup_flatMap]
        refine ⟨fun q _ => (List.nodup_range' ..).map fun _ _ e => (Prod.mk.inj e).1, List.nodup_range.imp_of_mem fun {q q'} m m' u z j j' => u ?_⟩
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 j; obtain ⟨x', o, e⟩ := List.mem_map.1 j'
        obtain ⟨rfl, e⟩ := Prod.mk.inj e
        have w' := w (.nf q' x') (by simpa [keysOf, o] using m'); rw [e] at w'
        obtain ⟨_, e1, e2⟩ := (lab_eq fun v => u v.2).1 (Prod.mk.inj (Sym.lab.inj (I.one k F
          (w (.nf q x') (by simpa [keysOf, o] using m)) w'))).1
        have := idx_inj (k.fit b.1 _).1 e1 e2
        rw [List.mem_range, ← show _ = sizeOf P (p false) from (I.link.ent _ _ _ b).1.1, ← perm_len] at m m'
        rw [slotAt, slotAt, getD_lt m, getD_lt m'] at this
        exact ((perm_perm _).nodup_iff.2 List.nodup_range).getElem_inj_iff.1 this
      · obtain ⟨e1, _, o, j⟩ := mem_files.1 m; obtain ⟨-, Y', o', j'⟩ := mem_files.1 m'
        obtain ⟨y', my, s'⟩ := f2_mem g o'
        exact List.rel_of_pairwise_cons c my (e1 ▸ cl s s' (List.mem_singleton.1 o ▸ j) (e ▸ j'))
  · obtain ⟨-, Y, o, j⟩ := mem_files.1 m'
    exact out Y o z' j (ss, C.L.length) (by simp [List.zipIdx_append]) (e ▸ m)
theorem clear_iff (k : PubOk P E C a W) {L vs ss} (hv : ∀ y ∈ vs, tri y ∈ a.tr) (s) :
    Clear P s C.toHist a L vs ss ↔ Clear P false C.toHist a L vs ss := by
  cases s; rfl
  obtain ⟨τ, b⟩ := k.adm
  have ex : ∀ (p p' : Side G) (ρ ρ' : Equiv.Perm Nat), (∃ h ∈ p.ins, h ∈ p'.ins) ↔ ∃ j j', Both p p' (ρ j) (ρ' j') := fun p p' ρ ρ' =>
    ⟨fun ⟨x, c, d⟩ => let ⟨j, c⟩ := List.mem_iff_getElem?.1 c; let ⟨j', d⟩ := List.mem_iff_getElem?.1 d
      ⟨ρ.symm j, ρ'.symm j', x, by simpa, by simpa⟩, fun ⟨_, _, x, c, d⟩ => ⟨x, List.mem_of_getElem? c, List.mem_of_getElem? d⟩⟩
  have cl : ∀ y z x, tri y ∈ a.tr → (x ∈ span P z.r → tri z ∈ a.tr) →
      (Clash P true C.toHist y z x ↔ Clash P false C.toHist y z x) := fun y z x c d =>
    and_congr_right fun m => and_congr_right fun m' => or_congr_right' fun u => exists_congr fun p => and_congr_right fun f =>
      exists_congr fun p' => and_congr_right fun f' => (ex _ _ (.refl _) (.refl _)).trans (.trans (exists₂_congr fun j j' =>
        (b.link _ c _ (d m') u x m m' _ p _ p' ⟨f, rfl⟩ ⟨f', rfl⟩ j j').symm) (ex _ _ _ _).symm)
  refine and_congr (List.Pairwise.iff_of_mem fun m m' => not_congr (cl _ _ _ (hv _ m) fun _ => hv _ m'))
    (forall₄_congr fun y m r m' => forall₃_congr fun _ _ _ => not_congr (cl _ _ _ (hv _ m) fun c => ?_))
  obtain ⟨i, p, wd, f, -, l⟩ := k.ups r m'
  exact (k.ok _ (l (.nf 0 _) (by have := (k.fit f.1 false).2.2; simp [keysOf]; exact ⟨by omega, c⟩))).1
theorem PubOk.next {C1 : Pub G} {q β} {vs : List Ver} (k : PubOk P E C1 a W) (e1 : C1.toHist = C.toHist)
    (e2 : ∀ d, (C1.K d).pays = (C.pre d q).pays) (e5 : ∀ d, (C1.K d).vers = (C.pre d q).vers) (pp : C.P E q)
    (j : J (C.add E q) β) (x : onShow P allShown E C q β) (hv : ∀ y ∈ vs, y.form E ∈ (C.add E q).forms ∧ ∀ d, tri y ∈ (C1.K d).vers.map tri) :
    PubOk P E { C1 with toHist := C.add E q } { a with tr := a.tr ++ vs.map tri } W := by
  obtain ⟨x3, x5, -⟩ := of_decide_eq_true x
  have le : C1.toHist.Le (C.add E q) := e1 ▸ C.le_add E q
  have py : ∀ z ∈ (C.add E q).pays, ∀ d, (C1.K d).pays.lookup z.1 = some (z.2 d) ∧ sizeOf P (z.2 d) = sz P z.2 := fun z m d =>
    (List.mem_append.1 m).elim (fun m => k.pays z (e1 ▸ m) d) fun m' => ⟨e2 d ▸ (mem_news m').2.2 d, by
      cases d; rfl
      obtain ⟨y, b, e⟩ := List.mem_map.1 (mem_news m').1
      obtain ⟨p, f, c⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).1 y b
      cases (e ▸ f).symm.trans (look_news m')
      exact ((x3 z m).2.2.1 (by simp) (congrArg (·.2.2.2) c)).symm⟩
  have tr : ∀ y ∈ a.tr ++ vs.map tri, (⟨y.u, y.e / E, y.f⟩ : Frm) ∈ (C.add E q).forms ∧ ∀ d, y ∈ (C1.K d).vers.map tri :=
    List.forall_mem_append.2 ⟨fun y m => (k.tr y m).imp_left (le.forms ·), List.forall_mem_map.2 hv⟩
  exact ⟨(adm_ex (H := tris E C q) j.1 j.2.1 (x5 (by simp)) fun z m d =>
    (py z m d).2 ▸ (k.bk d _ (look_mem (py z m d).1)).1).imp fun τ b => b.mono (by
      exact ⟨List.prefix_rfl, fun y m => List.mem_filter.2
        ⟨e5 _ ▸ (tr y m).2 _, decide_eq_true ⟨e5 _ ▸ (tr y m).2 _, (tr y m).1⟩⟩, fun _ => id⟩), py, k.bk, k.vers,
    fun u m => (k.spent u m).imp fun _ g => ⟨le.look g.1, g.2⟩, k.gn,
    fun r m => let ⟨i, p, wd, b, c⟩ := k.ups r m; ⟨i, p, wd, b.mono le, c⟩,
    fun l m => (k.ok l m).mono (by exact ⟨le.1, List.subset_append_left .., le.3⟩), tr⟩
theorem sim_reveal {C1 : Pub G} {q β vs out} {tst : List Bun → Bool} (k : PubOk P E C1 a W) (e1 : C1.toHist = C.toHist)
    (e2 : ∀ d, (C1.K d).pays = (C.pre d q).pays) (e4 : ∀ d, (C1.K d).notes = (C.K d).notes)
    (e5 : ∀ d, (C1.K d).vers = (C.pre d q).vers) (pp : C.P E q)
    (j : J (C.add E q) β) (x : onShow P allShown E C q β) (pl : planned P E false C q)
    (hv : ∀ y ∈ vs, y ∈ C.vers false q ∧ y.form E ∈ (C.add E q).forms ∧ ∀ d, tri y ∈ (C1.K d).vers.map tri)
    (ht : ∀ W ys σ n, PubOk P E { C1 with toHist := C.add E q } { a with tr := a.tr ++ vs.map tri } W → List.Forall₂
      (Shown P { C1 with toHist := C.add E q } W) vs ys →
      Inv P E { C1 with toHist := C.add E q } { a with tr := a.tr ++ vs.map tri } W σ → σ.Fix ω tm n → tst ys)
    (ih : ∀ x m a' W', PubOk P E { C1 with toHist := C.add E q } a' W' → SimAt P N ω { C1 with toHist := C.add E q } a'
      (fun s h => κ s (.sent [] x m false, h, a')) (Inv P E { C1 with toHist := C.add E q } a' W')) :
    SimAt P N ω C1 a (fun s h => revealT P E s (t s) C q vs out tst h a (κ s)) (Inv P E C1 a W) := by
  have hp := of_decide_eq_true (Bool.and_eq_true _ _ ▸ pp).1
  have le : C1.toHist.Le (C.add E q) := e1 ▸ C.le_add E q
  have e3 : (C.add E q).pays = C1.pays ++ C.news q := by rw [show C1.pays = C.pays from congrArg _ e1]; rfl
  have k2 := k.next e1 e2 e5 pp j x fun y m => (hv y m).2
  have py := k2.pays
  unfold revealT
  refine Sim.shrink (𝓑' := Adm P { C.add E q with forms := a.tr ++ vs.map tri }) (Sim.bind (sim_name _ k.ok (news_nodup C q) (fun z m =>
    ⟨by rw [show C1.pays = C.pays from congrArg _ e1]; exact (mem_news m).2.1, fun d => ⟨e2 d ▸ (mem_news m).2.2 d, ?_⟩⟩) ?_))
    fun τ b => b.mono (by exact ⟨le.1, List.subset_append_left .., le.3⟩)
  · obtain ⟨y, b, e⟩ := List.mem_map.1 (mem_news m).1
    simpa only [Planned, Owns, Caps, capOf, Book.owners, Side.rest, e4] using ((planned_iff pp j x d).2 pl).1 y b z.2 (e ▸ look_news m)
  rw [← e3]
  refine Sim.weak (I' := InvJ P E { C1 with toHist := C.add E q } { a with tr := a.tr ++ vs.map tri } W Any) (Sim.bind ?_)
    fun σ n I _ => have I := I.congr (C' := { C1 with toHist := C.add E q }) rfl rfl rfl rfl le_rfl rfl rfl
      ⟨⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9⟩, trivial⟩
  refine simEach (Q := Shown P { C1 with toHist := C.add E q }) (fun _ _ _ _ s ⟨i, p, wd, b, c, d⟩ => ⟨i, p, wd, b, c, fun κ m => s (d κ m)⟩) vs k2
    (fun y m W1 K _ k1 h => ?_) fun ys W1 _ z k1 => Sim.detB (a := ())
      (fun σ n I F => by rw [need, if_pos (ht _ _ _ _ k1 z I.1 F)]; exact .pure rfl) (Sim.bind ?_)
  · obtain ⟨b, c, d⟩ := hv y m
    obtain ⟨p, e, -⟩ := hp y b
    refine sim_show k1 (List.mem_append_right _ (List.mem_map_of_mem m)) e (fun s => ?_) h
    obtain ⟨y', m', u⟩ := List.mem_map.1 (d s)
    obtain ⟨u, -, f⟩ := Frm.mk.inj u
    obtain ⟨p', g, r⟩ := k.vers s y' m'
    cases (u ▸ g).symm.trans (py _ (look_mem e) s).1; exact f ▸ r
  refine simEach (Q := fun _ _ _ => True) (fun _ _ _ _ _ => id) _ k1 (fun u m W2 K _ k2 h => ?_) fun os W2 s _ k2 =>
    (ih _ _ ⟨a.gv, a.ups ++ vs.zip ys, (ys.map recs).sum + a.B, a.tr ++ vs.map tri, a.tab ++ (ys.flatMap (·.pts)).map (·, none), a.ks⟩ W2
      ⟨k2.1, k2.2, k2.3, k2.4, k2.5, k2.6, List.forall_mem_append.2 ⟨k2.ups, fun r m => ?_⟩, k2.8, k2.9⟩).weak
      fun σ n I _ => ?_
  · obtain ⟨y, b, rfl⟩ := List.mem_map.1 m
    obtain ⟨p, e, -⟩ := hp y b; exact sim_open k2 e fun Y W s k => (h Y W s trivial k).weak fun _ _ I _ => ⟨I.1, trivial⟩
  · obtain ⟨i, p, wd, b, c, d⟩ := List.forall₂_zip z m; exact ⟨i, p, wd, b, c, fun κ m => s (d κ m)⟩
  · have I := I.1
    refine ⟨I.1, I.2, I.3, I.4, I.5, I.6, fun x m => ?_, fun Y m v c => (I.8 Y m v c).imp_right
      (.imp fun _ g => ⟨List.mem_append_left _ g.1, g.2⟩), List.forall_mem_append.2 ⟨I.9.1, List.forall_mem_map.2 nofun⟩, I.9.2, I.9.3⟩
    rcases Multiset.mem_add.1 m with m | m
    · obtain ⟨i, g⟩ := List.mem_iff_getElem?.1 (mem_recs m)
      obtain ⟨y, g', -⟩ := (f2_get z).2 g
      exact .inl ⟨(y, x.1), List.mem_append_right _ (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨g', g⟩)), rfl⟩
    · exact (I.box x m).imp_left fun ⟨r, b, c⟩ => ⟨r, List.mem_append_left _ b, c⟩
variable (P E N ω C a W t κ) in
def StepOk (q : Query G) : Prop :=
  (∀ r a' W', PubOk P E (C.after E q r) a' W' → SimAt P N ω (C.after E q r) a' (fun s h => κ s (r, h, a'))
    (Inv P E (C.after E q r) a' W')) → SimAt P N ω C a (fun s h => stepT P E s (t s) C h a q (κ s)) (Inv P E C a W)
theorem step_same (k : PubOk P E C a W) {q r} (e : C.book E q r = C) (ih : ∀ a' W', PubOk P E (C.after E q r) a' W' →
    SimAt P N ω (C.after E q r) a' (fun s h => κ s (r, h, a')) (Inv P E (C.after E q r) a' W')) :
    SimAt P N ω C a (fun s h => κ s (r, h, a)) (Inv P E C a W) := by
  have := ih a W; rw [Pub.after, e] at this
  exact (this ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
theorem Inv.newKey (I : Inv P E C a W σ) {w x} (hx : x = .pk w ((adrs (C.K σ.s) w).length + 1) ∨
    x = .sel w ((adrs (C.K σ.s) w).length + 1)) : ∀ z ∈ σ.D, ¬ Eqv n x z.1 := fun z m q => by
  rcases I.src z m with (⟨_, _, _, _, -, -, e⟩ | ⟨_, _, e | e | ⟨_, e⟩, l⟩) | ⟨l, -, g⟩
  rotate_right
  · generalize l.sym E _ _ = b at g; generalize z.1 = z at g q; rcases hx with rfl | rfl <;> cases g <;> exact q
  all_goals rw [e] at q; rcases hx with rfl | rfl <;> first | exact q | (obtain ⟨rfl, rfl⟩ := q; omega)
theorem shared_zip {α β} {a b : α} {x : β} : ∀ {l l' : List α} {ks : List β}, l.length = l'.length →
    (∀ y ∈ l.zip l', y.1 = a ↔ y.2 = b) → ((a, x) ∈ l.zip ks ↔ (b, x) ∈ l'.zip ks)
  | [], [], _, _, _ => by simp
  | _ :: _, _ :: _, [], _, _ => by simp
  | y :: l, y' :: l', k :: ks, e, h => by
    have := h (y, y') (.head _)
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, @eq_comm _ a, @eq_comm _ b, this,
      shared_zip (Nat.succ.inj e) fun z m => h z (.tail _ m)]
theorem step_unseen (hP : P.Ok) (k : PubOk P E C a W) (d i) (al : C.allows E P.M (X P E) (.unseen d i)) :
    StepOk E N P ω C a W t κ (.unseen d i) := fun ih => by
  simp only [Pub.allows, X, Xs, Bool.and_eq_true, decide_eq_true_eq] at al
  refine (ih (.sent [] none 0 false) a W (k.add hP rfl rfl (fun s => ?_) fun s => ?_)).elim fun u ⟨bl, hu⟩ => ?_
  · have := (k.gn.2 s).2
    simp only [Pub.after, Pub.book, Function.update_apply]; split; swap; exact ⟨List.prefix_rfl, this⟩
    subst s; exact ⟨List.prefix_append .., by cases i <;> simpa [seenW, Book.add] using this⟩
  · by_cases c : s = d
    · subst c; exact ⟨.inr C.t, i, fun _ => ⟨al.2, al.1.1 (by simp)⟩, by simp [Pub.after, Pub.book, Book.add]⟩
    · exact ⟨.inr 0, .ask 0 0 (.out 0 0), fun c => absurd rfl c, by simp [Pub.after, Pub.book, Book.add, c, Ins.ver]⟩
  refine ⟨u, bl, fun b σ n I F => ?_⟩
  by_cases c : d = σ.s
  · subst c
    obtain ⟨h, g, e, I'⟩ := I.exec (b := t σ.s) k F al.2
    simp only [stepT, if_true]
    refine g _ _ _ _ _ _ _ ?_
    have := hu b _ n (I'.congr rfl ?_ ?_ ?_ le_rfl rfl rfl) F <;> try simp [Pub.after, Pub.book]
    cases i <;> try exact this
    cases e rfl
    refine ⟨fun v e => absurd (isW_iff.2 ⟨v, e⟩) ((I.ctx F).fresh trivial (I.newKey (.inr rfl))), fun _ => ⟨fun _ => _, ?_, fun v _ =>
      ⟨bl.nn _ _ _, fun n' F' => hu b _ n' ((I.addr (b := .inr C.t) (D := (.sel _ _, v) :: σ.D) (fun _ => .tail _) (List.forall_mem_cons.2 ⟨.inr (.inr (.inl rfl)),
        fun _ => .inl⟩) nofun (by simpa using I.more.eks)).congr rfl ?_ ?_ ?_ (Nat.le_succ _) rfl rfl) F'⟩⟩⟩ <;>
      try simp [Pub.after, Pub.book]
    cases N; exacts [by simpa [avg] using bl.nn _ _ _, (avg_const (Nat.succ_pos _) _).le]
  · simp only [stepT, if_neg c]
    refine hu b σ n (I.congr rfl ?_ ?_ ?_ (Nat.le_succ _) rfl rfl) F <;> simp [Pub.after, Pub.book, Ne.symm c]
theorem step_build (k : PubOk P E C a W) (c x β) (al : C.allows E P.M (X P E) (.build c x β)) :
    StepOk E N P ω C a W t κ (.build c x β) := fun ih => by
  simp only [Pub.allows, X, Xs, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨rfl | ⟨x1, x2, -⟩, pp⟩, -, j⟩ := al
  · exact step_same k rfl (ih _)
  have k1 : PubOk P E { C with t := C.t + 1 } a W := ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩
  cases c with
  | merged => exact step_same k rfl (ih _)
  | none =>
    simp only [stepT, planned_iff pp j x1]
    split
    swap; exact step_same k rfl (ih _)
    exact (sim_reveal (C := C) (q := .build .none x β) (vs := []) k1 rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pp j x1 ‹_› nofun
      (fun _ _ _ _ _ _ _ _ => rfl) fun x m => ih (.sent [] x m false)).weak
      fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
  | block =>
    have hv : ∀ y ∈ C.vers false (.build .block x β), y.form E ∈ (C.add E (.build .block x β)).forms ∧
        ∀ d, tri y ∈ (C.K d).vers.map tri := fun y m => ⟨List.mem_append_right _ (List.mem_map_of_mem m), ?_⟩
    have cl : ∀ s, Clear P s (C.add E _) a _ _ _ ↔ Clear P false (C.add E _) a _ _ _ := clear_iff (L := C.L) (ss := (x false).filterMap (·.getLeft?)) (vs := C.vers false (.build .block x β))
      (k1.next (C := C) (q := .build .block x β) rfl (fun _ => rfl) (fun _ => rfl) pp j x1 hv) fun y m => List.mem_append_right _ (List.mem_map_of_mem m)
    simp only [stepT, planned_iff pp j x1, cl]
    split
    swap; exact step_same k rfl (ih _)
    rename_i c
    exact (sim_reveal (C := C) (q := .build .block x β) k1 rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pp j x1 c.1
      (fun y m => ⟨m, hv y m⟩)
      (fun _ _ _ _ k z I F => decide_eq_true (I.fresh k F z ((cl _).2 c.2.1) c.2.2))
      fun x m => ih (.sent [] x m false)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
    have : ∀ d, ∀ y ∈ C.vers d (.build .block x β), y ∈ (C.K d).vers := fun d y m => by
      simp only [Pub.vers, List.mem_filterMap, Option.bind_eq_some_iff] at m
      obtain ⟨_, -, _, -, m⟩ := m; exact List.mem_of_find?_eq_some m
    rintro (_ | _)
    · exact List.mem_map_of_mem (this _ y m)
    · obtain ⟨z, b, e⟩ := List.mem_map.1 ((x2 (by simp) rfl).subset (List.mem_map_of_mem m))
      simp only [Prod.mk.injEq] at e; exact List.mem_map.2 ⟨z, this _ z b, by simp only [tri, e]⟩
theorem seen_cases {i : Bool → Ins G} (e : (i false).common = (i true).common) (t) : (∃ w : Bool → _, i = fun d => .addr (w d)) ∨
    (∃ w : Bool → _, i = fun d => .wake (w d)) ∨ (∀ d, ∃ x y z, i d = .ask x y z) ∨
    (i false).common.length ≠ 1 ∧ (i false).ver 0 ≠ none ∧ ∃ y, ∀ d, (i d).ver t = some y := by
  cases e0 : i false <;> cases e1 : i true <;> simp only [e0, e1, Ins.common, List.cons.injEq, reduceCtorEq, and_false,
    Nat.reduceEqDiff, false_and] at e
  · exact .inl ⟨(cond · _ _), funext fun d => by cases d; exacts [e0, e1]⟩
  · exact .inr (.inl ⟨(cond · _ _), funext fun d => by cases d; exacts [e0, e1]⟩)
  · exact .inr (.inr (.inr ⟨nofun, nofun, _, fun d => by cases d; rw [e0]; rfl; simp [e1, Ins.ver, e]⟩))
  · exact .inr (.inr (.inr ⟨nofun, nofun, _, fun d => by cases d; rw [e0]; rfl; simp [e1, Ins.ver, e]⟩))
  · exact .inr (.inr (.inl fun d => by cases d; exacts [⟨_, _, _, e0⟩, ⟨_, _, _, e1⟩]))
theorem step_seen (hP : P.Ok) (k : PubOk P E C a W) (i β) (al : C.allows E P.M (X P E) (.seen i β)) :
    StepOk E N P ω C a W t κ (.seen i β) := fun ih => by
  simp only [Pub.allows, X, Xs, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨x0, x2⟩, pp⟩, o, j⟩ := al
  have o' := fun d => And.intro (o d) (of_decide_eq_true (x0.1 (by simp)) d)
  have cs := seen_cases (of_decide_eq_true (Bool.and_eq_true _ _ ▸ pp).2) C.t
  have two : ∀ d, planned P E d C (.seen i β) ↔ planned P E false C (.seen i β) := fun d => by
    rcases cs with ⟨w, rfl⟩ | ⟨w, rfl⟩ | c | ⟨c1, c2, -⟩
    · exact iff_of_true ⟨nofun, nofun⟩ ⟨nofun, nofun⟩
    · exact iff_of_true ⟨nofun, nofun⟩ ⟨nofun, nofun⟩
    · obtain ⟨_, _, _, e⟩ := c false; obtain ⟨_, _, _, e'⟩ := c d; simp [planned, timely, Pub.vers, e, e', Ins.ver]
    · exact planned_iff pp (j.resolve_left c1) (x2.resolve_left c2) d
  simp only [stepT, two]
  split
  swap; exact step_same k rfl (ih _)
  rename_i pl
  rcases cs with ⟨w, rfl⟩ | ⟨w, rfl⟩ | c | ⟨c1, c2, y, c⟩
  · have sh := of_decide_eq_true (x0.2 (by simp))
    let ln := fun s => (adrs (C.K s) (w s)).length + 1
    have fin := fun v e j => ih (.addr ⟨v, e⟩) { a with ks := a.ks ++ [(j, e)] } W (k.add hP rfl rfl (fun d =>
      ⟨List.prefix_append .., by simp only [Pub.after, Pub.book, seen_add]; simp [(k.gn.2 d).2]⟩)
      fun d => ⟨.inr 0, _, fun c => absurd rfl c, rfl, rfl, rfl, rfl⟩)
    have inv : ∀ σ, Inv P E C a W σ → ∀ j v e l, (∀ z ∈ l, z = (.ek (w σ.s) (j % 8), e)) → (.ek (w σ.s) (j % 8), e) ∈ l ++ σ.D →
        Inv P E (C.after E (.seen (fun d => .addr (w d)) β) (.addr ⟨v, e⟩)) { a with ks := a.ks ++ [(j % 8, e)] } W
          { σ with D := l ++ (.pk (w σ.s) (ln σ.s), v) :: (.sel (w σ.s) (ln σ.s), j) :: σ.D } := fun σ I j v e l g m =>
      (I.addr (w := w σ.s) (b := .inl ⟨v, e⟩) (f := σ.h.ks) (fun _ m => by simp [m]) (fun z m => by
        simp only [List.mem_append, List.mem_cons] at m
        rcases m with m | rfl | rfl | m
        exacts [.inr (.inr (.inr ⟨_, by rw [g z m]⟩)), .inr (.inl rfl), .inr (.inr (.inl rfl)), .inl m])
        (fun _ e => by cases e; simp [ln]) fun w' i e' => by
          rw [List.zip_append (k.gn.2 _).2, List.mem_append, List.mem_append, ← I.more.eks]
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, Sum.isLeft_inl, if_true, List.zip_cons_cons,
            List.zip_nil_right, List.not_mem_nil, or_false]
          exact ⟨fun c => c.symm.imp_right fun c => by cases g _ c; simp, fun c => c.elim .inr fun ⟨a, b, c⟩ =>
            a ▸ b ▸ c ▸ List.mem_append.1 m⟩).congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
    refine Sim.mono (I' := Inv P E C a W) (p' := fun s h => seenT P E s (t s) C (.hear 0 ()) h a (.addr (w s)) (κ s)) (Sim.dec (Sim.new
      (x := fun s _ => Id.sel (w s) (ln s)) (J := fun j σ' => ∃ σ, Inv P E C a W σ ∧ σ' = σ.add (.sel (w σ.s) (ln σ.s)) j)
      (fun σ n I F => ⟨(I.ctx F).fresh trivial (I.newKey (.inr rfl)), fun _ => ⟨σ, I, rfl⟩⟩) fun j => Sim.new
      (x := fun s _ => Id.pk (w s) (ln s)) (J := fun v σ' => ∃ σ, Inv P E C a W σ ∧
        σ' = (σ.add (.sel (w σ.s) (ln σ.s)) j).add (.pk (w σ.s) (ln σ.s)) v) ?_ fun v => ?_)) fun σ n I F => ⟨I, fun _ _ u => ?_⟩
    · rintro _ n ⟨σ, I, rfl⟩ F
      exact ⟨Ctx.fresh ⟨F, fun t r i v m => I.wf t r i v (by simpa [Hid.add] using m)⟩ trivial
        (List.forall_mem_cons.2 ⟨id, I.newKey (.inl rfl)⟩), fun _ => ⟨σ, I, rfl⟩⟩
    · have sz : ∀ s e, (w s, j % 8, e) ∈ (seenW (C.K s)).zip a.ks ↔ (w false, j % 8, e) ∈ (seenW (C.K false)).zip a.ks := fun s e => by
        cases s; exacts [.rfl, (shared_zip ((k.gn.2 _).2.trans (k.gn.2 _).2.symm) sh).symm]
      have cx : ∀ σ n, Inv P E C a W σ → ((σ.add (.sel (w σ.s) (ln σ.s)) j).add (.pk (w σ.s) (ln σ.s)) v).Fix ω tm n →
        Ctx ω (_ :: _ :: σ.D) σ.ans n := fun σ n I F => ⟨F, fun t r i v m => I.wf t r i v (by simpa using m)⟩
      by_cases c : ∃ e, (w false, j % 8, e) ∈ (seenW (C.K false)).zip a.ks
      · obtain ⟨e, c⟩ := c
        refine Sim.det (m := fun s _ => shw (tm (.ek (w s) (j % 8)))) (a := e) ?_ ((fin v e _).weak ?_) <;>
          rintro _ n ⟨σ, I, rfl⟩ F <;> have := (I.more.eks ..).2 ((sz σ.s e).2 c)
        exacts [DetOf.shw ((cx σ n I F).hit (.tail _ (.tail _ this))), inv σ I j v e [] nofun this]
      · refine Sim.new (x := fun s _ => Id.ek (w s) (j % 8)) ?_ fun e => fin v e _
        rintro _ n ⟨σ, I, rfl⟩ F
        refine ⟨(cx σ n I F).fresh trivial (List.forall_mem_cons.2 ⟨id, List.forall_mem_cons.2 ⟨id, fun ⟨z, e⟩ m q => c ?_⟩⟩),
          fun e => inv σ I j v e [_] (by simp [Hid.add]) (.head _)⟩
        cases z <;> try exact q.elim
        exact ⟨e, (sz σ.s e).1 ((I.more.eks ..).1 (q.1.symm ▸ q.2.symm ▸ m))⟩
    · obtain ⟨h, g, e, -⟩ := I.exec (b := t σ.s) k F (o _)
      cases e rfl; exact g _ _ _ _ _ _ _ u
  · have e : C.add E (.seen (fun d => .wake (w d)) β) = C.toHist := by simp [Pub.add, Pub.news, Pub.vers, Ins.ver]
    have := ih (.sent [] none 0 false) a W (k.add hP e rfl (fun d => ⟨List.prefix_append .., by
      simpa [Pub.after, Pub.book, Pub.pre, seenW, Book.add] using (k.gn.2 d).2⟩) fun d => ⟨.inr 0, _, fun _ => o' d, rfl, rfl, rfl, rfl⟩)
    simp only [Pub.after, Pub.book, e] at this
    exact this.weak fun σ _ I _ => I.congr rfl (by simp [Pub.pre, Book.add]) rfl (by simp [Pub.pre, Book.add]) (Nat.le_succ _) rfl rfl
  · refine (step_same k rfl (ih .fail)).mono fun σ n I F => ⟨I, fun _ _ u => ?_⟩
    obtain ⟨_, _, _, e⟩ := c σ.s; simp only [e]; exact u
  · refine (sim_reveal (t := t) (C := C) (q := .seen i β) (C1 := { C with t := C.t + 1, K := fun d => { C.pre d (.seen i β) with
        seen := (C.K d).seen ++ [(C.t, (C.K d).who (i d))] } })
      (vs := C.vers false (.seen i β)) (out := (·.head?.map .inl)) (tst := fun _ => true)
      (k.add hP rfl rfl (fun d => ⟨List.prefix_append .., by
        have := (k.gn.2 d).2; simp only [Pub.pre]; cases i d <;> simpa [seenW, Book.add] using this⟩)
        fun d => ⟨.inr 0, _, fun _ => o' d, rfl, rfl, rfl, rfl⟩) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pp (j.resolve_left c1)
      (x2.resolve_left c2) pl (fun z m =>
        ⟨m, List.mem_append_right _ (List.mem_map_of_mem m), fun d => List.mem_map_of_mem ?_⟩) (fun _ _ _ _ _ _ _ _ => rfl)
      fun x m => ih (.sent [] x m false)).move fun σ n I F => ?_
    · simp only [Pub.vers, Pub.pre, Book.add, c] at m ⊢; exact List.mem_append_right _ m
    obtain ⟨h, g, -, I'⟩ := I.exec (b := t σ.s) k F (o _)
    refine ⟨h, σ.D, I'.congr rfl rfl rfl rfl le_rfl rfl rfl, rfl, fun _ _ u => g _ _ _ _ _ _ _ ?_⟩
    have := c σ.s
    cases e : i σ.s <;> simp only [e, Ins.ver, reduceCtorEq] at this <;> exact u
end PrivacyGame.Logged
