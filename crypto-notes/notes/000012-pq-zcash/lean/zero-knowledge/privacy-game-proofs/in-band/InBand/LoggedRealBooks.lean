import InBand.LoggedDenotation
/-! The books are true while the play runs: state, Addr, Pay, Redo -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)} {a : Aux}
  {L : Led} {ld : List Nat} {τ : Nat}
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
local notation "G" => sig U
def In.map (f : T → Nat) (x : In T) : In Nat := ⟨x.k, f x.rcm, f x.c⟩
def Out.map (f : T → Nat) (x : Out T) : Out Nat := ⟨f x.pk, f x.ek, x.v, x.txt⟩
def Ent.map (f : T → Nat) (e : Ent T) : Ent Nat :=
  ⟨f e.sk, f e.z, e.ins.map (·.map f), e.outs.map (·.map f), e.N, e.w, e.cap, e.lmax, e.v, e.info, e.memo, e.ci, e.co⟩
theorem inAt_map (e : Ent T) (q) : (e.map EV).inAt q = (e.inAt q).map (·.map EV) := by simp [Ent.inAt, Ent.map]
theorem outAt_map (e : Ent T) (q) : (e.map EV).outAt q = (e.outAt q).map EV := by
  simp only [Ent.outAt, Ent.map, List.getElem?_map]; cases e.outs[(perm e.co).getD q 0]? <;> rfl
theorem B_ev (e : Ent T) (g) : EV (e.B .h g) = (e.map EV).B (Ho ω) g := by
  simp only [Ent.B, Ent.body, homω.h, List.map_cons, List.map_append, List.map_nil, inAt_map]
  cases e.inAt (2 * g) <;> cases e.inAt (2 * g + 1) <;> rfl
theorem id_ev (e : Ent T) : (e.id .h).map EV = (e.map EV).id (Ho ω) := by
  simp only [Ent.id, List.map_map, Function.comp_def, B_ev]; rfl
theorem psi_ev (e : Ent T) (q) : EV (e.ψ .h q) = (e.map EV).ψ (Ho ω) q := by
  simp only [Ent.ψ, homω.h, List.map_cons, id_ev]; rfl
theorem out_ev (e : Ent T) (q) : (e.out .h q).map EV = (e.map EV).out (Ho ω) q := by
  simp only [Ent.out, Note.map, psi_ev, outAt_map]; rfl
theorem chg_ev (e : Ent T) (f) : (e.change .h f).map EV = (e.map EV).change (Ho ω) f := by
  simp only [Ent.change, Note.map, psi_ev]; rfl
theorem cm_ev (x : Note T) : EV (cmT x) = ((x.map EV).tri (Ho ω)).cm (Ho ω) := rfl
theorem word_ev (p : Pl U) (r f κ) : EV (tm (rid p r f κ)) = (p.ent.map EV).word (Ho ω) r f κ := by
  cases κ with
  | B g => exact B_ev p.ent g
  | out q => rw [Ent.word, ← out_ev]; rfl
  | chg => rw [Ent.word, ← chg_ev]; rfl
  | pt q => rw [Ent.word, Ent.cell, outAt_map]; rfl
  | nf q x => simp only [Ent.word, inAt_map, rid]; change _ = ((p.e.inAt q).map _).elim _ _; cases p.e.inAt q <;> rfl
  | _ => rfl
variable (ω) in
/-- the plan with its orders drawn -/
def Pl.can (p : Pl U) : Pl U := p.ord ((List.range p.e.N).map fun j => EV (tm (U := U) (.co p.t 0 j)))
  ((List.range (p.e.N - 1)).map fun j => EV (tm (U := U) (.co p.t 1 j)))
variable (ω) in
def Pl.real (p : Pl U) : Ent Nat := (p.can ω).ent.map EV
structure View (U : Nat) where
  (cur : Fin U → Wal U) (box : Multiset (Bun × Nat) × Tab) (adr : List (Nat × Ad)) (took : List (Hd × Fin U × Ad × Opn Nat))
  (ups : List (Ver × Made (sig U)))
def view (σ : Priv G) : View U := ⟨fun w => (σ.wal w).getD ⟨w, 0, []⟩, σ.box, σ.adr, σ.took, σ.ups⟩
def View.held (V : View U) (w : Fin U) := (V.cur w, (V.took.filter (·.2.1 = w)).map (·.2.2))
theorem run_eq {α} {ws} {m : Alg G α} {x l B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, l, B)) :
    (σ.run SC ω C ws m).1 = x ∧ view (σ.run SC ω C ws m).2 =
      { view σ with cur := fun w => ((ws.zip l).lookup w).getD ((view σ).cur w), box := B } := by
  have e : m ω C.t C.L (ws.map fun w => ((σ.wal w).getD ((SC).new ω C.L w),
    (σ.took.filter (·.2.1 = w)).map (·.2.2))) σ.box = (x, l, B) := e
  simp only [Priv.run, e, view, true_and, View.mk.injEq, and_true]
  funext w; split
  · rfl
  · rename_i c
    rw [look_none.2 fun g => c ?_]; rfl
    obtain ⟨z, a, rfl⟩ := List.mem_map.1 g; exact (List.of_mem_zip a).1
theorem run_ro {α} {ws} {m : Alg G α} {x B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, [], B)) :
    (σ.run SC ω C ws m).1 = x ∧ view (σ.run SC ω C ws m).2 = { view σ with box := B } := by
  simpa using run_eq (P := P) e
variable (ω) in
def pkv (w : Fin U) (k : Nat) : Nat := pk (Ho ω) (ω (.atom (2 * w))) k
variable (ω) in
def adv (w : Fin U) (k : Nat) : Ad := adr (Ho ω) (ω (.atom (2 * w))) k
variable (ω) in
def tk (y : Hd × NT U) : Hd × Fin U × Ad × Opn Nat := (y.1, y.2.a, adv ω y.2.a y.2.x.k, y.2.o.map EV)
theorem find_app {α} {f : α → Bool} {l l' : List α} {x} (e : l.find? f = some x) : (l ++ l').find? f = some x := by
  simp [List.find?_append, e]
theorem noteAt_app {H B k x N} (L' B') (e : noteAt H L B k x = some N) : noteAt H (L ++ L') (B ++ B') k x = some N := by
  unfold noteAt at *; split at e; · rwa [if_pos ‹_›]
  simp only [if_neg ‹_›, cellAt, Option.bind_eq_some_iff, List.flatten_append] at e ⊢
  obtain ⟨y, ⟨Y, a, b⟩, l, c, d⟩ := e; exact ⟨y, ⟨Y, find_app a, b⟩, l, look_app c, d⟩
/-- the hidden table B against the public one -/
structure TabOk (f : Ver → Tab) (ups : List (Ver × Bun)) (tab : List (Nat × Option (List Nat))) (B : Tab) : Prop where
  t0 : ∀ c, B.lookup c = none ↔ tab.lookup c = none
  t1 : ∀ c l, tab.lookup c = some (some l) → B.lookup c = some l
  t2 : ∀ c l, B.lookup c = some l → tab.lookup c = some (some l) ∨ ∃ r ∈ ups, (c, l) ∈ f r.1
  t3 : ∀ r ∈ ups, ∀ c ∈ r.2.pts, B.lookup c ≠ none
theorem TabOk.app {f u u' x x' B B'} (a : TabOk f u x B) (b : TabOk f u' x' B') : TabOk f (u ++ u') (x ++ x') (B ++ B') :=
  ⟨fun c => by simp only [List.lookup_append, Option.or_eq_none_iff, a.t0, b.t0], fun c l e => (look_cases e).elim
    (fun e => look_app (a.t1 c l e)) fun e => by rw [List.lookup_append, (a.t0 c).2 e.1, b.t1 c l e.2]; rfl,
    fun c l e => (look_cases e).elim (fun e => (a.t2 c l e).imp look_app fun ⟨r, m, g⟩ => ⟨r, List.mem_append_left _ m, g⟩)
      fun e => (b.t2 c l e.2).imp (fun g => by rw [List.lookup_append, (a.t0 c).1 e.1, g]; rfl)
        fun ⟨r, m, g⟩ => ⟨r, List.mem_append_right _ m, g⟩, fun r m c g e => by
      rw [List.lookup_append, Option.or_eq_none_iff] at e
      exact (List.mem_append.1 m).elim (a.t3 r · c g e.1) (b.t3 r · c g e.2)⟩
theorem TabOk.call {f H} (D : List Call) : TabOk f [] (tabT D (D.map (·.val H))) (tabled H D) := by
  have : ∀ c, (tabT D (D.map (·.val H))).lookup c = ((tabled H D).lookup c).map some := fun c => by
    rw [← look_map, tabT, zip_map, List.filter_map, List.map_map, tabled, List.map_map]; rfl
  exact ⟨by simp [this], by simp [this], fun c l e => .inl (by rw [this, e]; rfl), nofun⟩
variable (P ω) in
structure Good (K : Book G) (L : Led) (B : Tab) (x : NT U) (b : Nat) : Prop where
  v : x.N.v ≤ P.M
  pk : EV x.N.pk = pkv ω x.a x.x.k
  rcm : EV x.x.rcm = EV x.N.rcm
  c : EV x.x.c = EV (cmT x.N)
  bn : L.findIdx (EV x.x.c ∈ leaves ·) + 1 = b
  le : b ≤ L.length
  k : x.x.k ≤ (adrs K x.a).length
  nt : noteAt (Ho ω) L B x.x.k (adv ω x.a x.x.k, x.o.map EV) = some (x.N.map EV)
variable (P ω) in
abbrev NR (K : Book G) (L : Led) (B : Tab) (ld : List Nat) (τ : Nat) (y : Hd × NT U) (z : Hd × Rec G) : Prop :=
  y.1 = z.1 ∧ y.2.a = z.2.owner ∧ y.2.N.v = z.2.value ∧ Good P ω K L B y.2 z.2.birth ∧ Old τ ld y.1
variable (P ω) in
/-- the plan e serves p -/
structure Srv (adr : List (Nat × Ad)) (p : Side G) (e : Pl U) : Prop where
  a : e.a = p.w
  outs : List.Forall₂ (fun o y => (y.v = o.2.2.2 ∧ y.txt = p.txt o.1) ∧ y.v ≤ P.M ∧
    resA adr o.2.2.1 = some ⟨EV y.pk, EV y.ek⟩) p.outs e.e.outs
  pub : (e.e.N, e.e.v, e.e.info, e.e.memo, e.e.cap) = (sizeOf P p, p.v, p.info, p.memo, P.cap (sizeOf P p) p.info p.memo e.e.w)
  lt : 2 ≤ e.e.N ∧ p.ins.length ≤ e.e.N ∧ p.outs.length < e.e.N
  w : e.e.w ≤ P.M
variable (P ω) in
def mk (pd : List (Nat × Pl U)) (y : Ver) : Made G :=
  made P (Ho ω) (((pd.lookup y.u).map (·.real ω)).getD ⟨0, 0, [], [], 0, 0, 0, 0, 0, [], [], [], []⟩) y
variable (P) in
/-- y has a plan and passes the tests of Release -/
def sv (pd : List (Nat × Pl U)) (y : Ver) : Bool :=
  (pd.lookup y.u).any fun e => P.typ y.r ∧ y.r ≤ e.e.lmax ∧ (y.f ≤ e.e.w → y.f ≤ e.e.cap)
variable (P E ω s) in
structure RInv (K : Book G) (ps : List (Nat × (Bool → Side G))) (fs : List Frm) (L : Led) (ld : List Nat) (τ : Nat)
    (h : Hon U) (a : Aux) (V : View U) : Prop where
  wal : ∀ w, (V.cur w).a = w ∧ (V.cur w).n = (adrs K w).length
  box : V.box.1 = a.B ∧ TabOk (mk P ω h.pend · |>.up.2) a.ups a.tab V.box.2
  took : V.took = h.notes.map (tk ω)
  nts : List.Forall₂ (NR P ω K L V.box.2 ld τ) h.notes K.notes
  adr : ∀ r w, K.adr.lookup r = some w → resA V.adr r = some (adv ω w ((adrs K w).idxOf r + 1))
  adr0 : (∀ x, K.adr.lookup (.inr x) = none → V.adr.lookup x = none) ∧ ∀ x w, K.adr.lookup (.inr x) = some w →
    h.ks w ((adrs K w).idxOf (.inr x) + 1) = EV (tm (.sel w ((adrs K w).idxOf (.inr x) + 1))) % 8
  nd : ∀ w, ((List.range ((adrs K w).length + 1)).map (pkv ω w)).Nodup
  pend : ∀ u p, K.pays.lookup u = some p → (∀ x ∈ p.ins, (K.notes.lookup x).isSome) ∧
    (Planned P K p ↔ (h.pend.lookup u).isSome) ∧ (V.cur p.w).plans.lookup u = (h.pend.lookup u).map (·.real ω) ∧
    ∀ e, h.pend.lookup u = some e → Srv P ω V.adr p e ∧
    List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins ∧
    e.e.w = (p.rest K 0).toNat ∧ ∃ y, K.vers.find? (·.u = u) = some y ∧ e.e.lmax = P.lmax y.r
  pend0 : ∀ u, K.pays.lookup u = none → h.pend.lookup u = none
  live : ∀ u p, ps.lookup u = some p → K.pays.lookup u = some (p s) ∧ ((p false).common = (p s).common ∧
    sizeOf P (p false) = sizeOf P (p s)) ∧ ∃ e, h.pend.lookup u = some e ∧ h.plans.lookup u = some (e.can ω)
  live0 : ∀ u, ps.lookup u = none → h.plans.lookup u = none
  u1 : V.ups = (K.vers.filter (sv P h.pend)).map fun y => (y, mk P ω h.pend y)
  u2 : ∀ y ∈ K.vers, y.s < τ ∧ (K.pays.lookup y.u).isSome
  u3 : ∀ y ∈ K.vers, ∀ y' ∈ K.vers, y.s = y'.s → y = y'
  a1 : ∀ r ∈ a.ups, r.1.form E ∈ fs ∧ r.2 = (mk P ω h.pend r.1).up.1 ∧
    ∃ y ∈ K.vers, sv P h.pend y ∧ (y.u, y.r, y.f) = (r.1.u, r.1.r, r.1.f)
  gvn : ∀ y ∈ a.gv, ∃ z ∈ h.notes, K.adr.lookup (.inl y.2.1) = some z.2.a ∧ EV z.2.N.pk = y.2.1.1 ∧ EV z.2.x.c = y.2.2
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {V : View U}
local notation "RI" => RInv E P ω s
theorem RInv.tick (I : RI K ps fs L ld τ h a V) {K'} (e1 : K'.adr = K.adr) (e2 : K'.notes = K.notes)
    (e3 : K'.pays = K.pays) (e4 : K'.vers = K.vers) {τ'} (g : τ ≤ τ') : RI K' ps fs L ld τ' h a V := by
  obtain ⟨⟩ := K; obtain ⟨⟩ := K'; simp only at e1 e2 e3 e4; subst e1 e2 e3 e4
  exact ⟨I.wal, I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, f⟩ => ⟨a, b, c, ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩,
    f.mono g fun _ => id⟩, I.adr, I.adr0, I.nd, I.pend, I.pend0, I.live, I.live0, I.u1,
    fun y m => (I.u2 y m).imp_left (·.trans_le g), I.u3, I.a1, I.gvn⟩
theorem RInv.tock (I : RI K ps fs L ld τ h a V) {K' τ'} (g : τ ≤ τ' := by first | exact le_rfl | exact Nat.le_succ _)
    (e1 : K'.adr = K.adr := by first | rfl | exact List.append_nil _) (e2 : K'.notes = K.notes := by rfl)
    (e3 : K'.pays = K.pays := by first | rfl | exact List.append_nil _)
    (e4 : K'.vers = K.vers := by first | rfl | exact List.append_nil _) : RI K' ps fs L ld τ' h a V := I.tick e1 e2 e3 e4 g
theorem RInv.look (I : RI K ps fs L ld τ h a V) {x z} (e : K.notes.lookup x = some z) : ∃ y, h.notes.lookup x = some y ∧
    y.a = z.owner ∧ y.N.v = z.value ∧ Good P ω K L V.box.2 y z.birth :=
  (f2_lookup I.nts e).imp fun _ g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩
theorem RInv.tlook (I : RI K ps fs L ld τ h a V) {x y} (e : h.notes.lookup x = some y) :
    V.took.lookup x = some (y.a, adv ω y.a y.x.k, y.o.map EV) := by
  rw [I.took]; exact (look_map (fun y : NT U => (y.a, adv ω y.a y.x.k, y.o.map EV)) x _).trans (by rw [e]; rfl)
theorem RInv.idx (I : RI K ps fs L ld τ h a V) {w k} (l : k ≤ (adrs K w).length) : (V.cur w).idx ω (adv ω w k) = k := by
  have := (List.Nodup.of_map Ad.pk (l := (List.range ((adrs K w).length + 1)).map (adv ω w))
     (by rw [List.map_map]; exact I.nd w)).idxOf_getElem (i := k) (by simp; omega)
  rw [Wal.idx, (I.wal w).1, (I.wal w).2]
  exact (by simpa using this : List.idxOf _ (List.map (adv ω w) _) = k)
theorem idx_le {r w} (e : K.adr.lookup r = some w) : (adrs K w).idxOf r + 1 ≤ (adrs K w).length := lt_of (adr_idx e)
theorem RInv.addAdr (I : RI K ps fs L ld τ h a V) {w r adr' τ' ks} {f : Fin U → Nat → Nat}
    (hf : ∀ w' k, (h.ks w' k = EV (tm (.sel w' k)) % 8 ∨ r.isRight ∧ w' = w ∧ k = (adrs K w).length + 1) →
      f w' k = EV (tm (.sel w' k)) % 8)
    (g : ∀ k ∈ List.range ((adrs K w).length + 1), pkv ω w k ≠ pkv ω w ((adrs K w).length + 1))
    (m : ∀ r x, resA V.adr r = some x → resA adr' r = some x)
    (n : K.adr.lookup r = none → resA adr' r = some (adv ω w ((adrs K w).length + 1)))
    (o : ∀ x, .inr x ≠ r → V.adr.lookup x = none → adr'.lookup x = none) :
    RI (K.add τ' r (.addr w)) ps fs L ld τ { h with ks := f } { a with ks := ks }
      { V with cur := fun w' => ([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w'), adr := adr' } := by
  have pl : ∀ w', (([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w')).plans = (V.cur w').plans :=
    fun w' => by
      by_cases c : w' = w
      · simp [c]
      · rw [look_none.2 (by simpa using c)]; rfl
  have ix : ∀ {r' w'}, K.adr.lookup r' = some w' → (adrs (K.add τ' r (.addr w)) w').idxOf r' = (adrs K w').idxOf r' :=
    fun e => by rw [adrs_add, List.idxOf_append_of_mem (List.mem_of_getElem? (adr_idx e))]
  have nw : K.adr.lookup r = none → (adrs (K.add τ' r (.addr w)) w).idxOf r = (adrs K w).length := fun b => by
    rw [adrs_add, if_pos rfl, List.idxOf_append_of_notMem fun c => look_none.1 b (by
      obtain ⟨z, d, e⟩ := List.mem_map.1 c; exact List.mem_map.2 ⟨z, (List.mem_filter.1 d).1, e⟩)]; simp
  have e3 : (K.add τ' r (.addr w)).pays = K.pays := List.append_nil _
  have e4 : (K.add τ' r (.addr w)).vers = K.vers := List.append_nil _
  refine ⟨fun w' => ?_, I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, f⟩ => ⟨a, b, c, ⟨d.1, d.2, d.3, d.4, d.5, d.6,
    d.7.trans (by rw [adrs_add]; simp), d.8⟩, f⟩, fun r' w' e => ?_, ⟨fun x e => ?_, fun x w' e => hf _ _ ?_⟩, fun w' => ?_,
    e3 ▸ e4 ▸ fun u p e => let ⟨b, c, d, f⟩ := I.pend u p e; ⟨b, c, (pl _).symm ▸ d, fun e g => (f e g).imp_left fun c =>
      ⟨c.1, c.2.imp fun _ _ z => ⟨z.1, z.2.1, m _ _ z.2.2⟩, c.3, c.4, c.5⟩⟩,
    e3 ▸ I.pend0, e3 ▸ I.live, I.live0, e4 ▸ I.u1,
    e3 ▸ e4 ▸ I.u2, e4 ▸ I.u3, e4 ▸ I.a1, fun y b => let ⟨w', z, c, d⟩ := I.gvn y b; ⟨w', z, look_app c, d⟩⟩
  · rw [adrs_add]
    by_cases c : w' = w
    · simp [c, I.wal w]
    · simp only []; rw [look_none.2 (by simpa using c), if_neg (Ne.symm c)]; simpa using I.wal w'
  · rcases look_cases e with b | ⟨b, c⟩
    · rw [ix b]; exact m _ _ (I.adr _ _ b)
    · obtain ⟨rfl, rfl⟩ := look_one c
      rw [nw b]; exact n b
  · have := look_none.1 e
    simp only [Book.add, List.map_append, List.mem_append, not_or] at this
    exact o x (by simpa using this.2) (I.adr0.1 x (look_none.2 this.1))
  · rcases look_cases e with b | ⟨b, c⟩
    · rw [ix b]; exact .inl (I.adr0.2 _ _ b)
    · obtain ⟨rfl, rfl⟩ := look_one c; exact .inr ⟨rfl, rfl, by rw [nw b]⟩
  · rw [adrs_add]; split
    · subst w'
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.nodup_append]
      exact ⟨I.nd w, by simp, List.forall_mem_map.2 fun k b => by simpa using g k b⟩
    · simpa using I.nd w'
theorem RInv.sv_iff (I : RI K ps fs L ld τ h a V) {y p} (b : K.pays.lookup y.u = some p) :
    sv P h.pend y ↔ Planned P K p ∧ Timely P K y := by
  obtain ⟨-, pl, -, g⟩ := I.pend _ _ b
  rw [pl, sv]
  cases c : h.pend.lookup y.u; simp
  obtain ⟨v, -, w, z, l1, l2⟩ := g _ c
  have := v.pub; simp only [Prod.mk.injEq] at this
  simp only [Timely, b, l1, Option.mem_def, Option.some.injEq, forall_eq', capOf, ← w, ← l2, ← this.2.2.2.2,
    Option.any_some, decide_eq_true_eq, Option.isSome_some, true_and]
theorem rel_none {pd e y} (c : List.lookup y.u pd = some e) (n : ¬ sv P pd y) : release (U := U) P (Ho ω) (Pl.real (U := U) ω e) y L = none :=
  if_neg fun d => n (by rw [sv, c]; exact decide_eq_true ⟨d.1.1, d.1.2.1, fun _ => d.1.2.2⟩)
theorem RInv.free (I : RI K ps fs L ld τ h a V) {p : Side G} {e : Pl U} {y : Ver} {pd}
    (i : List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins)
    (w1 : W1 K p L.length y.r) (w : y.f ≤ e.e.w) (c : List.lookup y.u pd = some e) : DenS ω t (freeT P t L e) fun _ =>
      release P (Ho ω) (e.real ω) y L = if sv P pd y then some ⟨[], some (Logged.mk P ω pd y)⟩ else none := by
  refine (DenS.needAll (fun x : In T × Nat × Nat => !decide (x.2.2 = EV (tm (.nf e.a x.1 x.2.1)))) fun x _ => ?_).imp
    fun _ u => ?_
  · exact (Den.eqT _ _).bind (.pure rfl)
  split <;> rename_i x2
  swap; exact rel_none c x2
  rw [sv, c] at x2; replace x2 := of_decide_eq_true x2
  rw [Logged.mk, c]
  refine if_pos ⟨⟨x2.1, x2.2.1, x2.2.2 w⟩, w1.1, List.forall_mem_map.2 fun x m => ⟨?_, fun z m' _ c => ?_⟩⟩
  · obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨k, c, z, d, -, rfl⟩ := (f2_get i).2 m
    obtain ⟨-, r, b, f⟩ := w1.2.2 k (List.mem_of_getElem? c)
    obtain ⟨z', d', -, -, g⟩ := I.look b
    cases d.symm.trans d'
    have l : L.findIdx (EV z.x.c ∈ leaves ·) < L.length := by have := g.bn; have := g.le; omega
    exact List.mem_flatMap.2 ⟨L[L.findIdx (EV z.x.c ∈ leaves ·)], List.mem_take_iff_getElem.2
      ⟨_, by have := g.bn; omega, rfl⟩, of_decide_eq_true (List.findIdx_getElem (w := l))⟩
  · simpa using And.intro (u (x, z) (List.mem_product.2 ⟨m, m'⟩)) (show z.2 = EV (tm (.nf e.a x z.1)) from c)
theorem RInv.cur (I : RI K ps fs L ld τ h a V) {cur' : Fin U → Wal U} (c : ∀ w, (cur' w).a = (V.cur w).a ∧
    (cur' w).n = (V.cur w).n ∧ ∀ u, (K.pays.lookup u).isSome → (cur' w).plans.lookup u = (V.cur w).plans.lookup u) :
    RI K ps fs L ld τ h a { V with cur := cur' } :=
  ⟨fun w => by rw [(c w).1, (c w).2.1]; exact I.wal w, I.2, I.3, I.4, I.5, I.6, I.7, fun u p b => let ⟨d, e, f, g⟩ := I.pend u p b
    ⟨d, e, ((c _).2.2 u (by rw [b]; rfl)).trans f, g⟩, I.9, I.10, I.11, I.12, I.13, I.14, I.15, I.16⟩
/-- a version is booked, with the pay x and the plan z if it is new -/
theorem RInv.addVer (I : RI K ps fs L ld τ h a V) {y : Ver} {x : List (Nat × Side G)} {z : List (Nat × Pl U)}
    (e : y.s = τ) (b : ((K.pays ++ x).lookup y.u).isSome)
    (c2 : ∀ u, (K.pays.lookup u).isSome ∨ x.lookup u = none → (h.pend ++ z).lookup u = h.pend.lookup u)
    (c3 : ∀ u p, K.pays.lookup u = none → x.lookup u = some p → u = y.u ∧ (∀ x ∈ p.ins, (K.notes.lookup x).isSome) ∧
      (Planned P K p ↔ (z.lookup u).isSome) ∧ (V.cur p.w).plans.lookup u = (z.lookup u).map (·.real ω) ∧
      ∀ e, z.lookup u = some e → Srv P ω V.adr p e ∧
      List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins ∧
      e.e.w = (p.rest K 0).toNat ∧ e.e.lmax = P.lmax y.r) :
    RI { K with pays := K.pays ++ x, vers := K.vers ++ [y] } ps fs L ld (τ + 1) { h with pend := h.pend ++ z } a
      { V with ups := V.ups ++ if sv P (h.pend ++ z) y then [(y, Logged.mk P ω (h.pend ++ z) y)] else [] } := by
  have J := I.tock (τ' := τ + 1) (K' := K)
  have ms : ∀ y : Ver, (K.pays.lookup y.u).isSome → Logged.mk P ω (h.pend ++ z) y = Logged.mk P ω h.pend y ∧
      sv P (h.pend ++ z) y = sv P h.pend y := fun y b => by simp only [Logged.mk, sv, c2 _ (.inl b), and_self]
  refine ⟨J.wal, ⟨J.box.1, J.box.2.1, J.box.2.2, fun c l e => (J.box.2.3 c l e).imp_right fun ⟨r, m, g⟩ => ⟨r, m, by
    obtain ⟨-, -, w, d, -, f⟩ := J.a1 r m
    rwa [(ms _ ((Prod.mk.inj f).1 ▸ (I.u2 _ d).2)).1]⟩, J.box.2.4⟩, J.took, J.nts.imp fun _ _ ⟨a, b, c, d, f⟩ => ⟨a, b, c, ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩, f⟩,
    J.adr, J.adr0, J.nd, fun u' p' b => ?_, fun u' b => ?_,
    fun u' p' b => let ⟨b, c, e, d, f⟩ := J.live _ _ b; ⟨look_app b, c, e, look_app d, f⟩, J.live0, ?_,
    List.forall_mem_append.2 ⟨fun w m => ?_, List.forall_mem_singleton.2 ⟨by omega, b⟩⟩,
    fun w m w' m' c => ?_, fun r m => ?_, J.gvn⟩
  · rcases look_cases b with b | ⟨n, b⟩
    · simp only [c2 u' (.inl (by rw [b]; rfl))]
      exact (J.pend _ _ b).imp_right (.imp_right (.imp_right fun g e c => let ⟨g1, g2, g3, y, k, l⟩ := g e c
        ⟨g1, g2, g3, y, find_app k, l⟩))
    · obtain ⟨rfl, d1, d2, d3, d4⟩ := c3 _ _ n b
      simp only [List.lookup_append, I.pend0 _ n, Option.none_or]
      refine ⟨d1, d2, d3, fun e c => let ⟨g1, g2, g3, l⟩ := d4 e c; ⟨g1, g2, g3, y, ?_, l⟩⟩
      rw [List.find?_append, List.find?_eq_none.2 fun w m c => by
        have := (I.u2 w m).2; rw [of_decide_eq_true c, n] at this; cases this]; simp
  · simp only [List.lookup_append, Option.or_eq_none_iff] at b
    exact (c2 u' (.inr b.2)).trans (J.pend0 _ b.1)
  · simp only [List.filter_append, List.map_append, I.u1, List.filter_congr fun w m => (ms w (I.u2 w m).2).2]
    congr 1
    · exact List.map_congr_left fun w m => by rw [(ms w (I.u2 w (List.mem_filter.1 m).1).2).1]
    · rw [List.filter_cons]; split <;> rfl
  · obtain ⟨p', c'⟩ := Option.isSome_iff_exists.1 (J.u2 w m).2
    exact ⟨(J.u2 w m).1, by simp only [look_app c']; rfl⟩
  · simp only [List.mem_append, List.mem_singleton] at m m'
    rcases m with m | rfl <;> rcases m' with m' | rfl
    exacts [I.u3 w m w' m' c, by have := (I.u2 w m).1; omega, by have := (I.u2 w' m').1; omega, rfl]
  · obtain ⟨b, c, w, d, g, f⟩ := J.a1 r m
    have := (I.u2 _ d).2
    exact ⟨b, c.trans (by rw [(ms _ ((Prod.mk.inj f).1 ▸ this)).1]), w, List.mem_append_left _ d, (ms _ this).2 ▸ g, f⟩
variable (E P ω s t C σ a h) in
/-- the outcome of a Pay or Redo -/
def Ran (i : Ins G) (y : Ver) : Prop := let r := σ.exec (scheme P) ω s C i
  RInv E P ω s (C.K s) C.pays C.forms C.L C.landed C.t h a (view r.2) ∧ r.2.ups = σ.ups ∧ ∃ h' : Hon U,
  RInv E P ω s ((C.K s).add C.t (.inr C.t) i) C.pays C.forms C.L C.landed (C.t + 1) h' a
    { view r.2 with ups := σ.ups ++ if sv P h'.pend y then [(y, mk P ω h'.pend y)] else [] } ∧ (¬ sv P h'.pend y → r.1 = none) ∧
  DenS ω t (execT P s t C h i) fun x => x = h' ∧ r.1 = if sv P h'.pend y then some ⟨[], some (mk P ω h'.pend y)⟩ else none
theorem exec_redo (I : RI (C.K s) C.pays C.forms C.L C.landed C.t h a (view σ)) {u r f}
    (ok : (C.K s).ok P.M C.L.length (.redo u r f)) : Ran E P ω s t C h σ a (.redo u r f) ⟨C.t, u, r, f⟩ := by
  obtain ⟨p, b, w1, -, w3, -⟩ := of_decide_eq_true ok
  replace b : (C.K s).pays.lookup u = some p := b
  obtain ⟨-, -, d, g⟩ := I.pend u p b
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := (C.K s).who (.redo u r f))
    (m := (SC).redo ⟨C.t, u, r, f⟩) (B := σ.box)
    (x := (h.pend.lookup u).bind fun e => release P (Ho ω) (e.real ω) ⟨C.t, u, r, f⟩ C.L) (by
      simp only [scheme, Book.who, b, Option.toList_some, List.flatMap_singleton, List.map_cons, List.head?_cons,
        Option.bind_some, View.held, d, Option.bind_map]; rfl)
  have J := I.addVer (y := ⟨C.t, u, r, f⟩) (x := []) (z := []) rfl (by simp only [look_app b]; rfl)
    (fun _ _ => by rw [List.append_nil]) nofun
  rw [List.append_nil h.pend] at J
  refine ⟨by erw [e2]; exact I, rfl, h, by erw [e2]; exact J.tock, ?_⟩
  simp only [execT]
  erw [e1]
  cases c : h.pend.lookup u with
  | none => exact ⟨fun _ => rfl, .of (.pure rfl) ⟨rfl, by simp [sv, c]⟩⟩
  | some e =>
    obtain ⟨-, i, w, -⟩ := g e c
    exact ⟨rel_none c, (I.free (y := ⟨C.t, u, r, f⟩) i w1 (by rw [w]; simp only [Side.rest] at w3 ⊢; omega) c).bind
      fun _ g => .of (.pure rfl) ⟨rfl, g⟩⟩
theorem f2_some : ∀ l : List Hd, (∀ x ∈ l, (h.notes.lookup x).isSome) →
    List.Forall₂ (fun x z => h.notes.lookup x = some z) l (l.filterMap (h.notes.lookup ·))
  | [], _ => .nil
  | x :: l, g => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (g x (.head _))
    simp only [List.filterMap_cons, e]
    exact .cons e (f2_some l fun z m => g z (.tail _ m))
theorem outs_le {p : Side G} {m} (w : ∀ o ∈ p.outs, o.2.1 → o.2.2.2 ≤ m) :
    (∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ m) ↔ ∀ o ∈ p.outs, o.2.2.2 ≤ m := by
  refine ⟨fun g o b => ?_, fun g j _ o e => ?_⟩
  · cases c : o.2.1
    · obtain ⟨z, -, e⟩ := (out_name (u := 0) b).2.2 c
      obtain ⟨i, d⟩ := List.mem_iff_getElem?.1 b; exact g o.1 (outs_lt d) _ e
    · exact w o b c
  · unfold Side.opn at e; split at e <;> cases e
    exact g (j, false, .inl _, _) (mem_outs.2 ⟨_, ‹_›, rfl⟩)
theorem exec_pay (hP : P.Ok) (I : RI (C.K s) C.pays C.forms C.L C.landed C.t h a (view σ)) {u p r f}
    (ok : (C.K s).ok P.M C.L.length (.pay u p r f)) (rm : (Ins.pay u p r f).room) :
    Ran E P ω s t C h σ a (.pay u p r f) ⟨C.t, u, r, f⟩ := by
  have sz := hP p.ins.length _ _ (of_decide_eq_true rm).2
  obtain ⟨n, hon, w1, w2, w3, w4⟩ := of_decide_eq_true ok
  replace n : (C.K s).pays.lookup u = none := by simpa using n
  generalize hn : p.ins.filterMap (h.notes.lookup ·) = ns
  have i2 : List.Forall₂ (fun x z => h.notes.lookup x = some z ∧ z.a ∈ (C.K s).owners p.ins ∧
      (((C.K s).notes.lookup x).map (·.value)).getD 0 = z.N.v ∧ ∃ b, Good P ω (C.K s) C.L σ.box.2 z b) p.ins ns :=
    ((List.forall₂_and_left _ _).2 ⟨fun x m => And.intro m (w1.2.2 x m), hn ▸ f2_some p.ins fun z m => by
      obtain ⟨-, y, b, -⟩ := w1.2.2 z m
      obtain ⟨_, c, -⟩ := I.look b; rw [c]; rfl⟩).imp fun x z ⟨⟨m, _, r, b, _⟩, g⟩ => by
      obtain ⟨y', g', c, d, f⟩ := I.look b
      cases g.symm.trans g'
      exact ⟨g, List.mem_filterMap.2 ⟨x, m, by rw [show _ = _ from b, c]; rfl⟩, by rw [show _ = _ from b]; exact d.symm, _, f⟩
  have i3 : (p.ins.map fun x => (((C.K s).notes.lookup x).map (·.value)).getD 0) = ns.map (·.N.v) ∧
      ∀ z ∈ ns, z.a ∈ (C.K s).owners p.ins ∧ ∃ b, Good P ω (C.K s) C.L σ.box.2 z b := by
    clear hn; generalize (C.K s).owners p.ins = o at i2; generalize p.ins = l' at i2
    induction i2 with
    | nil => simp
    | cons a _ ih => exact ⟨by simp only [List.map_cons, a.2.2.1, ih.1], List.forall_mem_cons.2 ⟨⟨a.2.1, a.2.2.2⟩, ih.2⟩⟩
  generalize he : entry P s C h p r = e
  have ei : e.e.ins = ns.map (·.x) := by rw [← he, ← hn, List.map_filterMap]; rfl
  have ew : e.e.w = (p.rest (C.K s) 0).toNat := he ▸ rfl
  have o1 : List.Forall₂ (fun o y => (y.v = o.2.2.2 ∧ y.txt = p.txt o.1) ∧ resA σ.adr o.2.2.1 = some ⟨EV y.pk, EV y.ek⟩)
      p.outs e.e.outs := by
    rw [← he]; refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => ⟨⟨rfl, rfl⟩, ?_⟩)
    cases c : o.2.1
    · obtain ⟨z, b, -⟩ := (out_name (u := 0) m).2.2 c; rw [b]; rfl
    · obtain ⟨w, b⟩ := Option.isSome_iff_exists.1 (hon o m c)
      have := I.adr _ _ b
      generalize o.2.2.1 = z at *
      cases z; rfl
      simp only [adrT, Sum.elim_inr, b, Option.elim, I.adr0.2 _ _ b]; exact this
  generalize ho : (e.e.outs.map fun y => ((⟨EV y.pk, EV y.ek⟩ : Ad), y.v)) = os
  have o2 : os.map (·.2) = p.outs.map (·.2.2.2) := by rw [← ho, ← he]; simp [entry]
  have al : σ.exec SC ω s C (.pay u p r f) = σ.run SC ω C (p.w :: (C.K s).owners p.ins) ((SC).pay ⟨C.t, u, r, f⟩
      ⟨ns.map fun z => (adv ω z.a z.x.k, z.o.map EV), os, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩) := by
    simp only [Priv.exec, Priv.alg]
    rw [mapM_f2 (List.forall₂_map_right_iff.2 (i2.imp fun _ _ b => congrArg _ (I.tlook b.1))), Option.bind_some,
      mapM_f2 (l' := os) (ho ▸ List.forall₂_map_right_iff.2 (o1.imp fun o y b => by
        rw [show σ.res o.2.2.1 = _ from b.2, b.1.1]; rfl))]
    rfl
  have pe : (SC).pay ⟨C.t, u, r, f⟩ ⟨ns.map fun z => (adv ω z.a z.x.k, z.o.map EV), os, p.v, p.info, p.memo,
      p.outs.map (p.txt ·.1)⟩ ω C.t C.L ((p.w :: (C.K s).owners p.ins).map (view σ).held) σ.box =
      if Planned P (C.K s) p then (release P (Ho ω) (e.real ω) ⟨C.t, u, r, f⟩ C.L,
        [{ (view σ).cur p.w with plans := (u, e.real ω) :: ((view σ).cur p.w).plans }], σ.box)
      else (none, [{ (view σ).cur p.w with plans := ((view σ).cur p.w).plans.filter (·.1 ≠ u) }], σ.box) := by
    simp only [scheme, List.map_cons, List.head?_cons, Option.elim, (I.wal _).1, View.held, List.forall_mem_cons,
      List.forall_mem_map, true_and]
    by_cases ow : Owns (C.K s) p
    swap; · rw [if_neg fun c => ow c.1.1, if_neg fun c => ow c.1]
    have q : ((ns.map fun z => (adv ω z.a z.x.k, z.o.map EV)).map fun x => (((view σ).cur p.w).idx ω x.1, (noteAt (Ho ω) C.L
        σ.box.2 (((view σ).cur p.w).idx ω x.1) x).getD .zero)) = ns.map fun z => (z.x.k, z.N.map EV) := by
      rw [List.map_map]
      refine List.map_congr_left fun z m => ?_
      obtain ⟨b, _, d⟩ := i3.2 z m
      simp only [Function.comp, ← ow _ b, I.idx d.k, d.nt]; rfl
    have rs : ((((ns.map fun z => (z.x.k, z.N.map EV)).map (·.2.v)).sum : Nat) : ℤ) -
        ((p.outs.map (·.2.2.2)).sum : Nat) - p.v = p.rest (C.K s) 0 := by
      simp only [Side.rest, i3.1, List.map_map]; exact (Int.sub_zero _).symm
    have ol : os.length = p.outs.length := by simpa using congrArg List.length o2
    have ov : (∀ x ∈ os, x.2 ≤ P.M) ↔ ∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ P.M := by
      rw [outs_le w2, ← List.forall_mem_map (f := fun y : Ad × Nat => y.2) (P := (· ≤ P.M)), o2, List.forall_mem_map]
    simp only [q, o2, rs, List.length_map, ← i2.length_eq, ol, and_true, ov, sz.2.2,
      show 0 ≤ p.rest (C.K s) 0 by simp only [Side.rest] at w3 ⊢; omega,
      show p.rest (C.K s) 0 ≤ P.M by simp only [Side.rest] at w4 ⊢; omega]
    have q : ((ns.map fun z => (z.x.k, z.N.map EV)).map fun x =>
        (⟨x.1, x.2.rcm, (x.2.tri (Ho ω)).cm (Ho ω)⟩ : In Nat)) = (e.real ω).ins := by
      change _ = e.e.ins.map _
      rw [ei, List.map_map, List.map_map]
      refine List.map_congr_left fun z m => ?_
      obtain ⟨b, _, d⟩ := i3.2 z m
      simp only [Function.comp, In.map, d.rcm, d.c]; rfl
    have q' : ((os.zip (p.outs.map (p.txt ·.1))).map fun o => (⟨o.1.1.1, o.1.1.2, o.1.2, o.2⟩ : Out Nat)) = (e.real ω).outs := by
      change _ = e.e.outs.map _
      rw [← ho, ← he]; simp only [entry, List.map_map, List.zip_map']; rfl
    rw [q, q']; subst he; rfl
  have sm := fun z m => Option.isSome_iff_exists.2 ((w1.2.2 z m).2.imp fun _ => And.left)
  have ne : ∀ u', ((C.K s).pays.lookup u').isSome ∨ [(u, p)].lookup u' = none → u' ≠ u := fun u' b c => by simp [c, n] at b
  have cu : ∀ l : List (Nat × Ent Nat), (∀ u' ≠ u, l.lookup u' = ((view σ).cur p.w).plans.lookup u') → RI (C.K s) C.pays C.forms C.L
      C.landed C.t h a { view σ with cur := fun w => (((p.w :: (C.K s).owners p.ins).zip
        [{ (view σ).cur p.w with plans := l }]).lookup w).getD ((view σ).cur w) } := fun l g => I.cur fun w => by
    by_cases c : w = p.w
    · subst c; simp only [List.zip_cons_cons, List.lookup_cons_self]; exact ⟨rfl, rfl, fun u' b => g u' (ne u' (.inl b))⟩
    · rw [look_none.2 (by simpa using c)]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  simp only [Ran, execT, he, al]
  split <;> rename_i c
  · have i1 : List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins :=
      ei ▸ List.forall₂_map_right_iff.2 (i2.imp fun _ z b => ⟨z, b.1, he ▸ c.1 _ b.2.1, rfl⟩)
    have v : Srv P ω σ.adr p e := ⟨he ▸ rfl, ((List.forall₂_and_left _ _).2 ⟨(outs_le w2).1 c.2.2.1, o1⟩).imp
      fun _ _ b => ⟨b.2.1, b.2.1.1 ▸ b.1, b.2.2⟩, he ▸ rfl, he ▸ sz, by rw [ew]; simp only [Side.rest] at w3 w4 ⊢; omega⟩
    obtain ⟨e1, e2⟩ := run_eq (P := P) (pe.trans (if_pos c))
    have I' := cu ((u, e.real ω) :: ((view σ).cur p.w).plans) fun u' b => by simp [List.lookup, beq_false_of_ne b]
    have l := look_new (y := e) (I.pend0 u n)
    rw [e1, e2]
    refine ⟨I', rfl, { h with pend := h.pend ++ [(u, e)] }, (I'.addVer (y := ⟨C.t, u, r, f⟩) (x := [(u, p)]) rfl
      (by rw [look_new n]; rfl) (fun u' b => look_ne (ne u' b)) fun u' p' _ b => ?_).tock, rel_none l,
      (I.free (y := ⟨C.t, u, r, f⟩) i1 w1 (by rw [ew]; simp only [Side.rest] at w3 ⊢; omega) l).bind
        fun _ g => .of (.pure rfl) ⟨rfl, g⟩⟩
    obtain ⟨rfl, rfl⟩ := look_one b
    exact ⟨rfl, sm, iff_of_true c (by simp), by simp, fun _ b => by cases (look_one b).2; exact ⟨v, i1, ew, he ▸ rfl⟩⟩
  · obtain ⟨e1, e2⟩ := run_eq (P := P) (pe.trans (if_neg c))
    have I' := cu (((view σ).cur p.w).plans.filter (·.1 ≠ u)) fun u' b => by
      generalize ((view σ).cur p.w).plans = l
      induction l with
      | nil => rfl
      | cons z l ih => rw [List.filter_cons]; split <;> simp_all [List.lookup, beq_false_of_ne b]
    have J := I'.addVer (y := ⟨C.t, u, r, f⟩) (x := [(u, p)]) (z := []) rfl (by rw [look_new n]; rfl)
      (fun _ _ => by rw [List.append_nil]) fun u' p' _ b => by
        obtain ⟨rfl, rfl⟩ := look_one b; exact ⟨rfl, sm, iff_of_false c nofun, look_none.2 (by simp), nofun⟩
    rw [List.append_nil h.pend] at J
    rw [e1, e2]
    exact ⟨I', rfl, h, J.tock, fun _ => rfl, .of (.pure rfl) ⟨rfl, by simp [sv, I.pend0 u n]⟩⟩
end PrivacyGame.Logged
