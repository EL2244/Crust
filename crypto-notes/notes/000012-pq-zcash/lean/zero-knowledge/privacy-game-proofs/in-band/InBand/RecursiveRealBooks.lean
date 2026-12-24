import InBand.RecursiveRealRelease
/-! The books are true while the play runs: the invariant, and what an instruction does -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω : K Tag Nat → Nat} {s t : Bool}
  {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
local notation "EV" => Tm.ev ω
/-- what the run reads of C's secret state -/
structure View (U : Nat) where
  (cur : Fin U → Wal U) (box : MBox) (adr : List (Nat × Nat)) (took : List (Hd × Fin U × Nat × Opn))
  (ups : List (Ver × Made (sig U))) (tab : Tab)
def view (σ : Priv G) : View U := ⟨fun w => (σ.wal w).getD ⟨w, 0, [], []⟩, σ.box.1, σ.adr, σ.took, σ.ups, σ.box.2⟩
def View.held (V : View U) (w : Fin U) := (V.cur w, (V.took.filter (·.2.1 = w)).map (·.2.2))
theorem run_eq {α} {ws} {m : Alg G α} {x l B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, l, B)) :
    (σ.run (scheme P S R) ω C ws m).1 = x ∧ view (σ.run (scheme P S R) ω C ws m).2 =
      { view σ with cur := fun w => ((ws.zip l).lookup w).getD ((view σ).cur w), box := B.1, tab := B.2 } := by
  have e : m ω C.t C.L (ws.map fun w => ((σ.wal w).getD ((scheme P S R).new ω C.L w),
    (σ.took.filter (·.2.1 = w)).map (·.2.2))) σ.box = (x, l, B) := e
  simp only [Priv.run, e, view, true_and, View.mk.injEq, and_true]
  funext w; split
  · rfl
  · rename_i c
    rw [look_none.2 fun g => c ?_]; rfl
    obtain ⟨z, a, rfl⟩ := List.mem_map.1 g; exact (List.of_mem_zip a).1
theorem run_ro {α} {ws} {m : Alg G α} {x B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, [], B)) :
    (σ.run (scheme P S R) ω C ws m).1 = x ∧ view (σ.run (scheme P S R) ω C ws m).2 = { view σ with box := B.1, tab := B.2 } := by
  simpa using run_eq (P := P) (S := S) (R := R) e
variable (S ω) in
def pkv (w : Fin U) (k : Nat) : Nat := (Payee.addr w k).get (envR S ω)
def Old (τ : Nat) (ld : List Nat) : Hd → Prop | .given g => g < τ | .rest u => u ∈ ld | .slot u _ => u ∈ ld
variable (S ω) in
abbrev TK (B : Tab) (x : Hd × Fin U × Nat × Opn) (y : Hd × NT U) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.a ∧ pkOf x.2.2.1 = pkv S ω y.2.a y.2.k ∧ B.res x.2.2.2 = some (y.2.N.map (Tm.ev ω))
variable (ω) in
abbrev Apt (U : Nat) (en : List Ct) (l : List (Nat × Nat)) : Prop := (∀ x ∈ l, ∀ y ∈ l, x = y ∨ name U ω 2 x.1 x.2 ≠ name U ω 2 y.1 y.2) ∧
  ∀ x ∈ l, name U ω 2 x.1 x.2 ∉ 0 :: en.map (·.c)
variable (S ω) in
def Opens (K : Book G) (ad : List (Nat × Nat)) (u : Nat) (e : Entry U T) (k : Nat) (z : Ct) : Prop := (e.ev ω).out (envR S ω) k = some z.N ∧
  ∃ p o a, K.pays.lookup u = some p ∧ p.outs[k]? = some o ∧ resA ad o.2.2.1 = some a ∧ z.ek = ekOf a ∧ z.txt = e.q.text.getD k 0
variable (S ω) in
/-- the table -/
structure Tb (K : Book G) (ad : List (Nat × Nat)) (pd : List (Nat × Entry U T)) (en : List Ct) (B : Tab) : Prop where
  enc : B.1 = en
  cel : Apt ω U en (Hon.cells ⟨pd, [], []⟩)
  hid : ∀ z ∈ B.2, ∃ u e k, pd.lookup u = some e ∧ k < e.q.text.length ∧ z.c = name U ω 2 u k ∧ Opens S ω K ad u e k z
  has : ∀ u e, pd.lookup u = some e → ∀ k < e.q.text.length, k < e.q.outs.length → ∃ z ∈ B.2, z.c = name U ω 2 u k
  pki : ∀ x ∈ K.adr, ∀ y ∈ K.adr, ∀ v ∈ x.1.getLeft?, ∀ v' ∈ y.1.getLeft?, pkOf v = pkOf v' → v = v'
theorem mem_cells {pd : List (Nat × Entry U T)} {u e k} (a : pd.lookup u = some e) (l : k < e.q.text.length) :
    (u, k) ∈ Hon.cells ⟨pd, [], []⟩ := List.mem_flatMap.2 ⟨_, look_mem a, List.mem_map_of_mem (List.mem_range.2 l)⟩
theorem Tb.dec {K : Book G} {ad pd en B} (b : Tb S ω K ad pd en B) {u e k} (a : pd.lookup u = some e) (l : k < e.q.text.length)
    (l' : k < e.q.outs.length) : ∃ z, B.dec (name U ω 2 u k) = some z ∧ Opens S ω K ad u e k z := by
  obtain ⟨z, m, c⟩ := b.has u e a k l l'
  obtain ⟨z', g⟩ := Option.isSome_iff_exists.1 (show (B.dec (name U ω 2 u k)).isSome from
    List.find?_isSome.2 ⟨z, List.mem_append_right _ m, decide_eq_true c⟩)
  have c' : z'.c = name U ω 2 u k := by have := List.find?_some g; exact of_decide_eq_true this
  obtain ⟨u', e', k', a', d, f, o⟩ := b.hid z' ((List.mem_append.1 (List.mem_of_find?_eq_some g)).resolve_left fun m =>
    b.cel.2 _ (mem_cells a l) (.tail _ (List.mem_map.2 ⟨z', b.enc ▸ m, c'⟩)))
  cases (b.cel.1 _ (mem_cells a l) _ (mem_cells a' d)).resolve_right fun n => n (c'.symm.trans f)
  cases a.symm.trans a'; exact ⟨z', g, o⟩
theorem Opens.mono {K K' : Book G} {ad ad' u e k z} (o : Opens S ω K ad u e k z) (g : ∀ r x, resA ad r = some x → resA ad' r = some x)
    (f : ∀ {p}, K.pays.lookup u = some p → K'.pays.lookup u = some p) : Opens S ω K' ad' u e k z :=
  ⟨o.1, let ⟨p, x, a, b, c, d, e⟩ := o.2; ⟨p, x, a, f b, c, g _ _ d, e⟩⟩
theorem res_mono {B B' : Tab} (g : ∀ c z, B.dec c = some z → B'.dec c = some z) {x N} (e : B.res x = some N) : B'.res x = some N := by
  obtain ⟨_ | _, c⟩ := x; swap; exact e
  obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 e; exact Option.map_eq_some_iff.2 ⟨z, g _ _ a, b⟩
theorem den_apart (en l) : DenS ω t (apartT P t ET en l) fun _ => Apt ω U en l := by
  unfold apartT
  refine (DenS.needAll (fun x : (Nat × Nat) × Nat × Nat => x.1 = x.2 || !decide (name U ω 2 x.1.1 x.1.2 = name U ω 2 x.2.1 x.2.2))
    fun _ _ => ?_).bind fun _ a => (DenS.needAll (fun x : Nat × Nat =>
      !decide (name U ω 2 x.1 x.2 ∈ 0 :: en.map (·.c))) fun _ _ => ?_).imp fun _ b =>
    ⟨fun x m y m' => by simpa using a (x, y) (List.mem_product.2 ⟨m, m'⟩),
      fun x m => of_decide_eq_false ((Bool.not_eq_true' _).mp (b x m))⟩
  exacts [(Den.eqT _ _).bind (.pure rfl), (Den.memW _ _).bind (.pure rfl)]
variable (P S ω) in
abbrev NR (K : Book G) (L : Chain) (ld : List Nat) (τ : Nat) (y : Hd × NT U) (z : Hd × Rec G) : Prop :=
  y.1 = z.1 ∧ y.2.a = z.2.owner ∧ y.2.N.v = z.2.value ∧ Good P S ω L y.2 z.2.birth ∧
    y.2.k ≤ (adrs K y.2.a).length ∧ Old τ ld y.1
variable (P S R ω s) in
structure RInv (K : Book G) (ps : List (Nat × (Bool → Side G))) (fs : List Frm) (L : Chain) (ld : List Nat) (τ : Nat)
    (h : Hon U) (a : Aux) (V : View U) : Prop where
  wal : ∀ w, (V.cur w).a = w ∧ (V.cur w).n = (adrs K w).length
  w1 : ∀ u p, K.pays.lookup u = some p → (V.cur p.w).plans.lookup u = (h.pend.lookup u).map (·.ev ω)
  w2 : ∀ u, K.pays.lookup u = none → h.pend.lookup u = none ∧ ∀ w, (V.cur w).plans.lookup u = none
  box : V.box = mb a.B
  took : List.Forall₂ (TK S ω V.tab) V.took h.notes
  nts : List.Forall₂ (NR P S ω K L ld τ) h.notes K.notes
  adr : ∀ r w, K.adr.lookup r = some w → ∃ x, resA V.adr r = some x ∧ pkOf x = pkv S ω w ((adrs K w).idxOf r + 1) ∧
    ∃ i < 8, ekOf x = name U ω 1 w i ∨ ekOf x = 0
  adr0 : ∀ x, K.adr.lookup (.inr x) = none → V.adr.lookup x = none
  nd : ∀ w, ((List.range ((adrs K w).length + 1)).map (pkv S ω w)).Nodup
  pend : ∀ u p, K.pays.lookup u = some p → (Shape P R p ↔ (h.pend.lookup u).isSome) ∧
    (∀ x ∈ p.ins, (K.notes.lookup x).isSome) ∧ ∀ e, h.pend.lookup u = some e → Srv P S ω V.adr p e ∧
      List.Forall₂ (fun x y => h.notes.lookup x = some ⟨e.a, y.1, y.2⟩) p.ins e.q.ins ∧ e.q.w = (p.rest K 0).toNat
  live : ∀ u p, ps.lookup u = some p → K.pays.lookup u = some (p s) ∧ (p false).common = (p s).common ∧ ∃ e d,
    h.pend.lookup u = some e ∧ h.plans.lookup u = some { e with dec := d } ∧ EOk P S ω { e with dec := d }
  live0 : ∀ u, ps.lookup u = none → h.plans.lookup u = none
  u1 : ∀ x ∈ V.ups, x.1 ∈ K.vers ∧ ∃ e an, h.pend.lookup x.1.u = some e ∧ x.2 = madeR P S ω (e.ev ω) x.1 an
  u2 : ∀ y ∈ K.vers, y.s < τ ∧ (K.pays.lookup y.u).isSome ∧ ((h.pend.lookup y.u).isSome → ∃ m, (y, m) ∈ V.ups)
  u3 : ∀ y ∈ K.vers, ∀ y' ∈ K.vers, y.s = y'.s → y = y'
  a1 : ∀ r ∈ a.ups, r.1 ∈ fs ∧ ∃ e ℓ, h.pend.lookup r.1.u = some e ∧ r.2 = formR P S ω (e.ev ω) r.1 ℓ
  a2 : ∀ y ∈ fs, (∃ Y, (y, Y) ∈ a.ups) ∧ ∃ x ∈ V.ups, x.1.form P.E = y
  gvn : ∀ y ∈ a.gv, ∃ v w g, (K.adr.lookup (.inl v) = some w ∧ pkOf v = y.2.pk) ∧
    (g, ⟨w, (adrs K w).idxOf (.inl v) + 1, y.2.map .w⟩) ∈ h.notes
  rules : Rules P (fullChain P L)
  tb : Tb S ω K V.adr h.pend a.enc V.tab
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {L : Chain} {ld : List Nat} {τ : Nat}
  {a : Aux} {V : View U}
local notation "RI" => RInv P S R ω s
theorem Old.mono {τ' ld' x} (o : Old τ ld x) (g : τ ≤ τ') (l : ld ⊆ ld') : Old τ' ld' x := by
  cases x; exacts [Nat.lt_of_lt_of_le o g, l o, l o]
theorem RInv.tick (I : RI K ps fs L ld τ h a V) {K'} (e1 : K'.adr = K.adr) (e2 : K'.notes = K.notes)
    (e3 : K'.pays = K.pays) (e4 : K'.vers = K.vers) {τ'} (g : τ ≤ τ') : RI K' ps fs L ld τ' h a V := by
  obtain ⟨⟩ := K; obtain ⟨⟩ := K'; simp only at e1 e2 e3 e4; subst e1 e2 e3 e4
  exact ⟨I.wal, I.w1, I.w2, I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f.mono g fun _ => id⟩,
    I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left (·.trans_le g), I.u3, I.a1, I.a2,
    I.gvn, I.rules, I.tb.1, I.tb.2, I.tb.3, I.tb.4, I.tb.5⟩
theorem f2_lookup {α β γ : Type} [BEq α] [LawfulBEq α] {Q : α × β → α × γ → Prop} {l l' x z}
    (f : List.Forall₂ (fun y z => y.1 = z.1 ∧ Q y z) l l') (e : l'.lookup x = some z) :
    ∃ y, l.lookup x = some y ∧ Q (x, y) (x, z) := by
  induction f with
  | nil => cases e
  | @cons a b _ _ g _ ih =>
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨rfl, g⟩ := g
    by_cases c : x = a
    · subst c; simp at e; subst e; exact ⟨a', by simp, g⟩
    · have : (x == a) = false := by simpa using c
      simp only [List.lookup, this] at e ⊢; exact ih e
theorem look_ne {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x y z} (c : x ≠ y) :
    (l ++ [(y, z)]).lookup x = l.lookup x := by
  have : (x == y) = false := by simpa using c
  simp [List.lookup_append, List.lookup, this]
theorem mapM_f2 {α β} {f : α → Option β} {l l'} (g : List.Forall₂ (fun a b => f a = some b) l l') : l.mapM f = some l' := by
  induction g with
  | nil => rfl
  | cons a _ ih => simp [List.mapM_cons, a, ih]
theorem f2_ex {α β γ δ} {f : α → Option γ} {g : γ → δ} {k : β → δ} {l l'}
    (h : List.Forall₂ (fun a b => ∃ z, f a = some z ∧ g z = k b) l l') :
    ∃ zs, List.Forall₂ (fun a z => f a = some z) l zs ∧ zs.map g = l'.map k := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons a _ ih => obtain ⟨z, a, b⟩ := a; obtain ⟨zs, c, d⟩ := ih; exact ⟨z :: zs, .cons a c, by simp only [List.map_cons, b, d]⟩
theorem RInv.look (I : RI K ps fs L ld τ h a V) {x z} (e : K.notes.lookup x = some z) : ∃ y, h.notes.lookup x = some y ∧
    y.a = z.owner ∧ y.N.v = z.value ∧ Good P S ω L y z.birth ∧ y.k ≤ (adrs K y.a).length :=
  (f2_lookup I.nts e).imp fun _ g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
theorem RInv.tlook (I : RI K ps fs L ld τ h a V) {x y} (e : h.notes.lookup x = some y) :
    ∃ z, V.took.lookup x = some z ∧ z.1 = y.a ∧ pkOf z.2.1 = pkv S ω y.a y.k ∧ V.tab.res z.2.2 = some (y.N.map EV) :=
  f2_lookup I.took e
theorem RInv.idx (I : RI K ps fs L ld τ h a V) {w k} (l : k ≤ (adrs K w).length) {x} (e : pkOf x = pkv S ω w k) :
    (V.cur w).idx ER x = k := by
  have := (I.nd w).idxOf_getElem (i := k) (by simp; omega)
  rw [Wal.idx, (I.wal w).1, (I.wal w).2, e]
  exact (by simpa using this : List.idxOf _ (List.map (pkv S ω w) _) = k)
theorem idx_le {r w} (e : K.adr.lookup r = some w) : (adrs K w).idxOf r + 1 ≤ (adrs K w).length :=
  (List.getElem?_eq_some_iff.1 (adr_idx e)).1
theorem Srv.mono {adr adr' p} {e : Entry U T} (v : Srv P S ω adr p e) (g : ∀ r x, resA adr r = some x → resA adr' r = some x) :
    Srv P S ω adr' p e := ⟨v.ok, v.q, v.ins, v.outs.imp fun _ _ b => ⟨b.1, b.2.imp fun _ c => ⟨g _ _ c.1, c.2⟩⟩, v.rm⟩
theorem RInv.addAdr (I : RI K ps fs L ld τ h a V) {w r adr' τ'}
    (g : ∀ k ∈ List.range ((adrs K w).length + 1), pkv S ω w k ≠ pkv S ω w ((adrs K w).length + 1))
    (m : ∀ r x, resA V.adr r = some x → resA adr' r = some x)
    (n : K.adr.lookup r = none → ∃ x, resA adr' r = some x ∧ pkOf x = pkv S ω w ((adrs K w).length + 1) ∧
      ∃ i < 8, ekOf x = name U ω 1 w i ∨ ekOf x = 0)
    (nw : ∀ v ∈ r.getLeft?, ∀ x ∈ K.adr, ∀ b ∈ x.1.getLeft?, pkOf b ≠ pkOf v)
    (o : ∀ x, .inr x ≠ r → V.adr.lookup x = none → adr'.lookup x = none) : RI (K.add τ' r (.addr w)) ps fs L ld τ h a
      { V with cur := fun w' => ([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w'), adr := adr' } := by
  have pl : ∀ w', (([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w')).plans = (V.cur w').plans :=
    fun w' => by
      by_cases c : w' = w
      · simp [c]
      · rw [look_none.2 (by simpa using c)]; rfl
  have ix : ∀ {r' w'}, K.adr.lookup r' = some w' → (adrs (K.add τ' r (.addr w)) w').idxOf r' = (adrs K w').idxOf r' :=
    fun e => by rw [adrs_add, List.idxOf_append_of_mem (List.mem_of_getElem? (adr_idx e))]
  have e3 : (K.add τ' r (.addr w)).pays = K.pays := List.append_nil _
  have e4 : (K.add τ' r (.addr w)).vers = K.vers := List.append_nil _
  refine ⟨fun w' => ?_, e3 ▸ fun u p e => (pl _).symm ▸ I.w1 u p e, e3 ▸ fun u e => ⟨(I.w2 u e).1, fun w' => (pl _).symm ▸ (I.w2 u e).2 w'⟩,
    I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e.trans (by rw [adrs_add]; simp), f⟩,
    fun r' w' e => ?_, fun x e => ?_, fun w' => ?_, e3 ▸ fun u p e => (I.pend u p e).imp_right (.imp_right fun b e c =>
      (b e c).imp_left (·.mono m)), e3 ▸ I.live, I.live0, e4 ▸ I.u1, e3 ▸ e4 ▸ I.u2, e4 ▸ I.u3, I.a1, I.a2,
    fun y b => ?_, I.rules, I.tb.1, I.tb.2, fun z b => let ⟨u, e, k, c⟩ := I.tb.3 z b
      ⟨u, e, k, c.1, c.2.1, c.2.2.1, c.2.2.2.mono m look_app⟩, I.tb.4, fun x b y b' v c v' c' e => ?pki⟩
  case pki =>
    rcases List.mem_append.1 b with b | b <;> rcases List.mem_append.1 b' with b' | b'
    · exact I.tb.5 x b y b' v c v' c' e
    · cases List.mem_singleton.1 b'; exact absurd e (nw _ c' x b v c)
    · cases List.mem_singleton.1 b; exact absurd e.symm (nw _ c y b' v' c')
    · cases List.mem_singleton.1 b; cases List.mem_singleton.1 b'; exact Option.some.inj (c.symm.trans c')
  · rw [adrs_add]
    by_cases c : w' = w
    · simp [c, I.wal w]
    · simp only []; rw [look_none.2 (by simpa using c), if_neg (Ne.symm c)]; simpa using I.wal w'
  · rcases look_cases e with b | ⟨b, c⟩
    · rw [ix b]; exact (I.adr _ _ b).imp fun _ c => ⟨m _ _ c.1, c.2⟩
    · obtain ⟨rfl, rfl⟩ := look_one c
      rw [adrs_add, if_pos rfl, List.idxOf_append_of_notMem fun c => look_none.1 b (by
        obtain ⟨z, d, e⟩ := List.mem_map.1 c; exact List.mem_map.2 ⟨z, (List.mem_filter.1 d).1, e⟩)]
      simpa using n b
  · have := look_none.1 e
    simp only [Book.add, List.map_append, List.mem_append, not_or] at this
    exact o x (by simpa using this.2) (I.adr0 x (look_none.2 this.1))
  · rw [adrs_add]; split
    · subst w'
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.nodup_append]
      exact ⟨I.nd w, by simp, List.forall_mem_map.2 fun k b => by simpa using g k b⟩
    · simpa using I.nd w'
  · obtain ⟨v, w', z, c, d⟩ := I.gvn y b
    exact ⟨v, w', z, ⟨look_app c.1, c.2⟩, (ix c.1).symm ▸ d⟩
theorem RInv.addVer (I : RI K ps fs L ld τ h a V) {y : Ver} {an} (e : y.s = τ) (b : (K.pays.lookup y.u).isSome) :
    RI { K with vers := K.vers ++ [y] } ps fs L ld (τ + 1) h a
      { V with ups := V.ups ++ (h.pend.lookup y.u).toList.map fun e => (y, madeR P S ω (e.ev ω) y an) } := by
  have J := I.tick rfl rfl rfl rfl (Nat.le_succ τ)
  refine ⟨J.wal, J.w1, J.w2, J.box, J.took, J.nts, J.adr, J.adr0, J.nd, J.pend, J.live, J.live0,
    List.forall_mem_append.2 ⟨fun x m => (I.u1 x m).imp_left (List.mem_append_left _), List.forall_mem_map.2 fun z m =>
      ⟨by simp, z, an, by simpa using m, rfl⟩⟩,
    List.forall_mem_append.2 ⟨fun z m => (J.u2 z m).imp_right (.imp_right fun g c => (g c).imp fun _ => List.mem_append_left _),
      List.forall_mem_singleton.2 ⟨by omega, b, fun c => ?_⟩⟩, fun z m z' m' c => ?_, J.a1,
    fun z m => (J.a2 z m).imp_right fun ⟨x, c, d⟩ => ⟨x, List.mem_append_left _ c, d⟩, J.gvn, J.rules, J.tb.1, J.tb.2, J.tb.3,
    J.tb.4, J.tb.5⟩
  · obtain ⟨z, c⟩ := Option.isSome_iff_exists.1 c; exact ⟨_, List.mem_append_right _ (by rw [c]; exact .head _)⟩
  · simp only [List.mem_append, List.mem_singleton] at m m'
    rcases m with m | rfl <;> rcases m' with m' | rfl
    exacts [I.u3 z m z' m' c, by have := (I.u2 z m).1; omega, by have := (I.u2 z' m').1; omega, rfl]
theorem RInv.addPay (I : RI K ps fs L ld τ h a V) {u p} {x : Option (Entry U T)} {cur' : Fin U → Wal U}
    (n : K.pays.lookup u = none) (sh : Shape P R p ↔ x.isSome) (i : ∀ x ∈ p.ins, (K.notes.lookup x).isSome)
    (v : ∀ e, x = some e → Srv P S ω V.adr p e ∧
      List.Forall₂ (fun x y => h.notes.lookup x = some ⟨e.a, y.1, y.2⟩) p.ins e.q.ins ∧ e.q.w = (p.rest K 0).toNat)
    (c1 : ∀ w, (cur' w).a = (V.cur w).a ∧ (cur' w).n = (V.cur w).n ∧
      ∀ u' ≠ u, (cur' w).plans.lookup u' = (V.cur w).plans.lookup u') (c2 : (cur' p.w).plans.lookup u = x.map (·.ev ω)) {nz}
    (ap : Apt ω U a.enc (Hon.cells ⟨h.pend ++ x.toList.map (u, ·), [], []⟩)) (z1 : ∀ z ∈ nz, ∃ e k, x = some e ∧
      k < e.q.text.length ∧ z.c = name U ω 2 u k ∧ Opens S ω { K with pays := K.pays ++ [(u, p)] } V.adr u e k z)
    (z2 : ∀ e, x = some e → ∀ k < e.q.text.length, k < e.q.outs.length → ∃ z ∈ nz, z.c = name U ω 2 u k) :
    RI { K with pays := K.pays ++ [(u, p)] } ps fs L ld τ { h with pend := h.pend ++ x.toList.map (u, ·) } a
      { V with cur := cur', tab := (V.tab.1, V.tab.2 ++ nz) } := by
  have pe : ∀ u' ≠ u, (h.pend ++ x.toList.map (u, ·)).lookup u' = h.pend.lookup u' := fun u' c => by
    cases x; simp; exact look_ne c
  have pu : (h.pend ++ x.toList.map (u, ·)).lookup u = x := by
    cases x; simpa using (I.w2 u n).1; exact look_new (I.w2 u n).1
  have ne : ∀ {u' p'}, K.pays.lookup u' = some p' → u' ≠ u := fun e c => by rw [c, n] at e; cases e
  refine ⟨fun w => by rw [(c1 w).1, (c1 w).2.1]; exact I.wal w, fun u' p' e => ?_, fun u' e => ?_, I.box,
    I.took.imp fun _ _ b => ⟨b.1, b.2.1, b.2.2.1, res_mono (fun c z g => by
      rw [Tab.dec, ← List.append_assoc, List.find?_append, show List.find? _ _ = _ from g]; rfl) b.2.2.2⟩, I.nts,
    I.adr, I.adr0, I.nd, fun u' p' e => ?_, fun u' p' e => ?_, I.live0,
    fun z m => (I.u1 z m).imp_right fun ⟨e, an, b, c⟩ => ⟨e, an, look_app b, c⟩, fun z m => ?_, I.u3,
    fun z m => (I.a1 z m).imp_right fun ⟨e, an, b, c⟩ => ⟨e, an, look_app b, c⟩, I.a2, I.gvn, I.rules, I.tb.1, ap,
    List.forall_mem_append.2 ⟨fun z b => let ⟨u, e, k, c⟩ := I.tb.3 z b; ⟨u, e, k, look_app c.1, c.2.1, c.2.2.1,
      c.2.2.2.mono (fun _ _ => id) look_app⟩, fun z b => let ⟨e, k, c⟩ := z1 z b; ⟨u, e, k, pu.trans c.1, c.2⟩⟩,
    fun u' e b k l l' => if c : u' = u then (z2 e (pu.symm.trans (c ▸ b)) k l l').imp fun _ g => ⟨List.mem_append_right _ g.1, c ▸ g.2⟩
      else (I.tb.4 u' e (pe _ c ▸ b) k l l').imp fun _ g => ⟨List.mem_append_left _ g.1, g.2⟩, I.tb.5⟩
  · rcases look_cases e with e | ⟨-, e⟩
    · simp only [(c1 _).2.2 _ (ne e), pe _ (ne e)]; exact I.w1 _ _ e
    · obtain ⟨rfl, rfl⟩ := look_one e; simp only [pu, c2]
  · have c : u' ≠ u := fun c => by rw [c, look_new n] at e; cases e
    rw [look_ne c] at e
    simp only [(c1 _).2.2 _ c, pe _ c]; exact I.w2 _ e
  · rcases look_cases e with e | ⟨-, e⟩
    · simp only [pe _ (ne e)]; exact I.pend _ _ e
    · obtain ⟨rfl, rfl⟩ := look_one e; simp only [pu]; exact ⟨sh, i, v⟩
  · obtain ⟨b, c, e, d, f, g⟩ := I.live _ _ e; exact ⟨look_app b, c, e, d, look_app f, g⟩
  · obtain ⟨b, c, d⟩ := I.u2 z m
    obtain ⟨p', c⟩ := Option.isSome_iff_exists.1 c
    exact ⟨b, by simp only [look_app c]; rfl, by simp only [pe _ (ne c)]; exact d⟩
theorem outs_le {p : Side G} {m} (w : ∀ o ∈ p.outs, o.2.1 → o.2.2.2 ≤ m) :
    (∀ o ∈ p.outs, o.2.2.2 ≤ m) ↔ ∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ m := by
  constructor
  · intro g j _ o e
    unfold Side.opn at e; split at e <;> cases e
    exact g (j, false, .inl _, _) (mem_outs.2 ⟨_, ‹_›, rfl⟩)
  · intro g o b
    cases c : o.2.1
    · obtain ⟨z, -, e⟩ := (out_name (u := 0) b).2.2 c
      obtain ⟨x, d, -⟩ := mem_outs.1 b
      exact g o.1 (List.getElem?_eq_some_iff.1 d).1 _ e
    · exact w o b c
theorem RInv.free (hP : P.Ok) (hS : S.Correct) (I : RI K ps fs L ld τ h a V) {p e} {y : Ver} (v : Srv P S ω V.adr p e)
    (i : List.Forall₂ (fun x y => h.notes.lookup x = some ⟨e.a, y.1, y.2⟩) p.ins e.q.ins) (w : e.q.w = (p.rest K 0).toNat)
    (w1 : W1 K p L.length y.r) (w2 : W2 P.M K p y.f) (x2 : onPay P K p y.r 2) (he : min (y.r / P.E) (2 ^ P.d') ≤ e.q.eb) :
    DenS ω t (freeT P t ET L e) fun _ => release P S ω (e.ev ω) y L =
      some ⟨[], some (madeR P S ω (e.ev ω) y (anchor P (Hω ω) ((fullChain P L).take (P.L + 1 + y.r))))⟩ := by
  refine rel_real (b := fun x => ((K.notes.lookup x).map (·.birth)).getD 0) hP hS v I.rules w1.1
    (by have := w2.2.1; rw [w]; simp only [Side.rest] at this ⊢; omega) he ?_ (by exact of_decide_eq_true x2)
  refine ((List.forall₂_and_left _ _).2 ⟨w1.2.2, i⟩).imp fun x z ⟨⟨_, r, b, d⟩, g⟩ => ?_
  obtain ⟨y', g', -, -, f, -⟩ := I.look b
  cases g.symm.trans g'; rw [show _ = _ from b]; exact ⟨f, d⟩
variable (P S R ω s C σ a) in
/-- the outcome of a Pay or Redo -/
def Ran (i : Ins G) (y : Ver) (h' : Hon U) : Prop :=
  let r := σ.exec (scheme P S R) ω s C i
  let m := fun e : Entry U T => madeR P S ω (e.ev ω) y (anchor P (Hω ω) ((fullChain P C.L).take (P.L + 1 + y.r)))
  r.1 = (h'.pend.lookup y.u).map (fun e => ⟨[], some (m e)⟩) ∧ r.2.ups = σ.ups ∧
  RInv P S R ω s ((C.K s).add C.t (.inr C.t) i) C.pays C.forms C.L C.landed (C.t + 1) h' a
    { view r.2 with ups := σ.ups ++ (h'.pend.lookup y.u).toList.map fun e => (y, m e) } ∧
  (h'.pend.lookup y.u = none → RInv P S R ω s (C.K s) C.pays C.forms C.L C.landed C.t h' a (view r.2))
theorem exec_redo (hP : P.Ok) (hS : S.Correct) (I : RI (C.K s) C.pays C.forms C.L C.landed C.t h a (view σ)) {u r f}
    (ok : (C.K s).ok P.M C.L.length (.redo u r f)) (x : ∀ z ∈ sideOf (C.K s) (.redo u r f), onPay P (C.K s) z.1 z.2 2) :
    DenS ω t (execT P R s t ET a.enc C h (.redo u r f)) (Ran P S R ω s C σ a (.redo u r f) ⟨C.t, u, r, f⟩) := by
  obtain ⟨p, b, w1, w2⟩ := of_decide_eq_true ok
  replace b : (C.K s).pays.lookup u = some p := b
  obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := (C.K s).who (.redo u r f))
    (m := (scheme P S R).redo ⟨C.t, u, r, f⟩) (B := σ.box)
    (x := (h.pend.lookup u).bind fun e => release P S ω (e.ev ω) ⟨C.t, u, r, f⟩ C.L) (by
      simp only [scheme, Book.who, b, Option.toList_some, List.flatMap_singleton, List.map_cons, List.head?_cons,
        Option.bind_some, View.held, I.w1 u p b, Option.bind_map]; rfl)
  have fin : (h.pend.lookup u).bind (fun e => release P S ω (e.ev ω) ⟨C.t, u, r, f⟩ C.L) = _ →
      Ran P S R ω s C σ a (.redo u r f) ⟨C.t, u, r, f⟩ h := fun e => ⟨e1.trans e, rfl, by
    erw [e2]; exact (I.addVer (y := ⟨C.t, u, r, f⟩) rfl (by simp [b])).tick (by exact List.append_nil _) (by rfl)
      (by exact List.append_nil _) (by rfl) le_rfl,
    fun _ => by erw [e2]; exact I⟩
  simp only [execT]
  cases c : h.pend.lookup u with
  | none => exact .of (.pure rfl) (fin (by simp [c]))
  | some e =>
    obtain ⟨v, i, w⟩ := (I.pend u p b).2.2 e c
    exact (DenS.need _).bind fun _ he => (I.free hP hS (y := ⟨C.t, u, r, f⟩) v i w w1 w2 (x (p, r) (by simp [sideOf, b]))
      (of_decide_eq_true he)).bind fun _ g =>
      .of (.pure rfl) (fin (by simp [c, g]))
theorem exec_pay (hP : P.Ok) (hS : S.Correct) (I : RI (C.K s) C.pays C.forms C.L C.landed C.t h a (view σ)) {u p r f}
    (ok : (C.K s).ok P.M C.L.length (.pay u p r f)) (x : ∀ j, onPay P (C.K s) p r j) (rm : Roomy p) :
    DenS ω t (execT P R s t ET a.enc C h (.pay u p r f)) (Ran P S R ω s C σ a (.pay u p r f) ⟨C.t, u, r, f⟩) := by
  obtain ⟨n, hon, w1, w2⟩ := of_decide_eq_true ok
  replace n : (C.K s).pays.lookup u = none := by simpa using n
  generalize he : entry P R s ET C h p = e
  have ea : e.a = p.w := he ▸ rfl
  have i1 : List.Forall₂ (fun x y => h.notes.lookup x = some ⟨e.a, y.1, y.2⟩) p.ins e.q.ins := he ▸ f2_look p.ins fun z m => by
    obtain ⟨-, y, b, -⟩ := w1.2.2 z m
    refine (I.look b).imp fun _ g => ⟨g.1, g.2.1.trans ?_⟩
    have o : y.owner ∈ (C.K s).owners p.ins := List.mem_filterMap.2 ⟨z, m, by rw [show _ = _ from b]; rfl⟩
    exact of_decide_eq_true (x 0) _ o
  have i2 : List.Forall₂ (fun x (y : Nat × Note T) => (∃ z, (σ.took.lookup x).map (·.2) = some z ∧
      (((view σ).cur p.w).idx ER z.1, (σ.box.2.res z.2).getD .zero) = (y.1, y.2.map EV)) ∧
      (((C.K s).notes.lookup x).map (·.value)).getD 0 = y.2.v ∧ y.1 ≤ (adrs (C.K s) e.a).length ∧
      ∃ b, Good P S ω C.L ⟨e.a, y.1, y.2⟩ b) p.ins e.q.ins :=
    ((List.forall₂_and_left _ _).2 ⟨w1.2.2, i1⟩).imp fun x z ⟨⟨_, r, b, _⟩, g⟩ => by
      obtain ⟨y', g', -, d, f, k⟩ := I.look b
      cases g.symm.trans g'; rw [show _ = _ from b]; obtain ⟨z, a1, -, a2, a3⟩ := I.tlook g
      exact ⟨⟨z.2, congrArg _ a1, by rw [← ea, I.idx k a2, show σ.box.2.res _ = _ from a3]; rfl⟩, d.symm, k, _, f⟩
  have i3 : (p.ins.map fun x => (((C.K s).notes.lookup x).map (·.value)).getD 0) = e.q.ins.map (·.2.v) ∧
      ∀ y ∈ e.q.ins, y.1 ≤ (adrs (C.K s) e.a).length ∧ ∃ b, Good P S ω C.L ⟨e.a, y.1, y.2⟩ b := by
    generalize e.q.ins = l at i2; generalize p.ins = l' at i2
    induction i2 with
    | nil => simp
    | cons a _ ih => exact ⟨by simp only [List.map_cons, a.2.1, ih.1], List.forall_mem_cons.2 ⟨a.2.2, ih.2⟩⟩
  have o1 : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ ∃ x, resA σ.adr o.2.2.1 = some x ∧ pkOf x = y.1.ev ω) p.outs e.q.outs := by
    rw [← he]; refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => ⟨rfl, ?_⟩)
    cases c : o.2.1
    · obtain ⟨z, b, -⟩ := (out_name (u := 0) m).2.2 c; rw [b]; exact ⟨_, rfl, rfl⟩
    · obtain ⟨w, b⟩ := Option.isSome_iff_exists.1 (hon o m c)
      have := I.adr _ _ b
      generalize o.2.2.1 = z at *
      cases z; exact ⟨_, rfl, rfl⟩
      simp only [adrT, Sum.elim_inr, b, Option.elim]; exact this.imp fun _ g => ⟨g.1, g.2.1.trans (payee_ev (.addr _ _)).symm⟩
  have o2 : e.q.outs.map (·.2) = p.outs.map (·.2.2.2) := by rw [← he]; simp [entry]
  have eq : e.q = ⟨e.q.ins, e.q.outs, (Payee.addr p.w 0).get ET, e.q.w, e.q.w, p.v, p.info.1, p.info.2, e.q.eb, texts p⟩ :=
    he ▸ rfl
  have eb : lastEp P R p.info C.L.length = e.q.eb := he ▸ rfl
  have ew : e.q.w = (p.rest (C.K s) 0).toNat := he ▸ rfl
  have rs : p.rest (C.K s) 0 = ((e.q.ins.map (·.2.v)).sum : ℤ) - (e.q.outs.map (·.2)).sum - p.v := by
    simp [Side.rest, i3.1, o2, Function.comp_def]
  have ok : R.pay p.v p.info p.memo ∧ Ok' P (Hω ω) ((ER).K e.a) (e.q.map EV) ↔ Shape P R p := by
    have len : e.q.n = p.slots.length := by rw [Req.n, ← i1.length_eq, ← o1.length_eq, sl_len]
    have ol : (∀ y ∈ e.q.outs, y.2 ≤ P.M) ↔ ∀ o ∈ p.outs, o.2.2.2 ≤ P.M := by
      rw [← List.forall_mem_map (f := fun y : T × Nat => y.2) (P := (· ≤ P.M)), o2, List.forall_mem_map]
    have gr : e.q.ins ≠ [] ∨ p.info.1 ≠ 0 := (of_decide_eq_true (x 1)).imp_left fun c d => c (by
      rw [← List.length_eq_zero_iff, i1.length_eq, d]; rfl)
    obtain ⟨w2, w3, w4⟩ := w2
    have bal : ((e.q.ins.map (·.2.v)).sum : ℤ) - (e.q.outs.map (·.2)).sum - e.q.w = p.v ∧ e.q.w ≤ P.M := by
      simp only [Side.rest] at w3 w4 rs ew; omega
    simp only [Ok', Req.n_map, len, Shape, ← outs_le w2, ← ol]
    rw [eq]
    simp only [Req.map, List.forall_mem_map, List.map_map, Function.comp_def, ne_eq, List.map_eq_nil_iff]
    exact ⟨fun ⟨a, b, c, d, _, e, _⟩ => ⟨⟨b, c, d⟩, a, e⟩, fun ⟨⟨b, c, d⟩, a, e⟩ => ⟨a, b, c, d,
      fun y m => (i3.2 y m).2.choose_spec.v, e, le_rfl, bal.2, trivial, fun y m => (i3.2 y m).2.choose_spec.pk, bal.1, gr⟩⟩
  obtain ⟨zs, a1, a2⟩ := f2_ex (i2.imp fun _ _ => And.left)
  obtain ⟨os, b1, b2⟩ := f2_ex (f := fun o => (σ.res o.2.2.1).map (·, o.2.2.2)) (g := fun z => (pkOf z.1, z.2))
    (k := fun y : T × Nat => (EV y.1, y.2)) (o1.imp fun o y ⟨b, x, c, d⟩ => ⟨_, congrArg _ c, by rw [d, b]⟩)
  have al : σ.exec (scheme P S R) ω s C (.pay u p r f) = σ.run (scheme P S R) ω C (p.w :: (C.K s).owners p.ins)
      ((scheme P S R).pay ⟨C.t, u, r, f⟩ ⟨zs, os, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩) := by
    simp only [Priv.exec, Priv.alg]
    rw [mapM_f2 a1, Option.bind_some, mapM_f2 b1]; rfl
  have pe : (scheme P S R).pay ⟨C.t, u, r, f⟩ ⟨zs, os, p.v, p.info, p.memo, p.outs.map (p.txt ·.1)⟩ ω C.t C.L
      ((p.w :: (C.K s).owners p.ins).map (view σ).held) σ.box =
      if Shape P R p ∧ (release P S ω (e.ev ω) ⟨C.t, u, r, f⟩ C.L).isSome then (release P S ω (e.ev ω) ⟨C.t, u, r, f⟩ C.L,
        [{ (view σ).cur p.w with plans := ((view σ).cur p.w).plans ++ [(u, e.ev ω)] }], σ.box.1, σ.box.2.1, σ.box.2.2 ++
        (List.range p.memo.length).filterMap fun k => ((e.ev ω).out ER k).map fun N =>
          ⟨name U ω 2 u k, ekOf (os.getD k (0, 0)).1, N, (p.outs.map (p.txt ·.1)).getD k 0⟩) else (none, [], σ.box) := by
    have q : (⟨e.q.ins.map fun y => (y.1, y.2.map EV), e.q.outs.map fun y => (EV y.1, y.2), (Payee.addr p.w 0).get ER,
        e.q.w, e.q.w, p.v, p.info.1, p.info.2, e.q.eb,
        (List.range p.memo.length).map ((p.outs.map (p.txt ·.1)).getD · 0)⟩ : Req Nat) = e.q.map EV := by
      conv_rhs => rw [eq]
      simp only [Req.map, payee_ev]; rfl
    have g : ((((e.q.ins.map fun y => (y.1, y.2.map EV)).map (·.2.v)).sum : ℤ) - (os.map (·.2)).sum - p.v).toNat = e.q.w := by
      have := congrArg (List.map (·.2)) b2
      simp only [List.map_map, Function.comp_def] at this
      rw [ew, rs, this]; simp only [List.map_map]; rfl
    have z : (⟨p.w, e.q.map EV, (ER).z C.t, id⟩ : Entry U Nat) = e.ev ω := he ▸ rfl
    simp only [scheme, List.map_cons, List.head?_cons, Option.elim, show ((view σ).held p.w).1 = (view σ).cur p.w from rfl,
      a2, b2, g, (I.wal _).1, eb, q, z]
    exact if_congr (and_assoc.symm.trans (and_congr_left' (ea ▸ ok))) rfl rfl
  simp only [execT, he]
  have sm := fun z m => Option.isSome_iff_exists.2 ((w1.2.2 z m).2.imp fun _ => And.left)
  split
  · rename_i c
    have v : Srv P S ω σ.adr p e := ⟨(ok.2 c).2, eq, i1.length_eq.symm, o1, rm⟩
    refine (I.free hP hS (y := ⟨C.t, u, r, f⟩) v i1 ew w1 w2 (x 2) (by
      rw [← eb, lastEp]; cases R.last p.info; exact Nat.min_le_right ..
      exact (Nat.min_le_left ..).trans (Nat.le_add_right_of_le (Nat.div_le_div_right (Nat.le_add_right_of_le w1.1))))).bind fun _ g =>
      (den_apart _ _).bind fun _ ap => .of (.pure rfl) ?_
    have tx := v.tx
    rw [if_pos ⟨c, by rw [g]; rfl⟩] at pe
    obtain ⟨e1, e2⟩ := run_eq (P := P) (S := S) (R := R) pe
    have l : (h.pend ++ [(u, e)]).lookup u = some e := look_new (I.w2 u n).1
    refine ⟨by rw [al, e1, g, l]; rfl, by rw [al]; rfl, ?_, fun c => by rw [l] at c; cases c⟩
    rw [al, e2]
    refine ((I.addPay (x := some e) n (by simpa using c) sm (fun _ c => by cases c; exact ⟨v, i1, ew⟩) (fun w => ?_) ?_ ap
      (fun z m => ?_) fun _ c k l l' => ?_).addVer
      (y := ⟨C.t, u, r, f⟩) rfl (by simp only [look_new n]; rfl)).tick (by exact List.append_nil _) (by rfl) (by rfl) (by rfl) le_rfl
    · by_cases c : w = p.w
      · subst c; simpa using fun u' c => look_ne c
      · rw [look_none.2 (by simpa using c)]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · simpa using look_new ((I.w2 u n).2 p.w)
    · simp only [List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
      obtain ⟨k, l, N, b, rfl⟩ := m
      obtain ⟨_, d, -⟩ := Option.map_eq_some_iff.1 b
      have d := List.getElem?_eq_getElem (l := os) (i := k) (by
        have := (List.getElem?_eq_some_iff.1 d).1; have := congrArg List.length b2; simp [Entry.ev, Req.map] at *; omega)
      obtain ⟨o, d1, d2⟩ := (f2_get b1).2 d
      obtain ⟨x, d2, d3⟩ := Option.map_eq_some_iff.1 d2
      exact ⟨e, k, rfl, tx ▸ l, rfl, b, p, o, x, look_new n, d1, d2, by simp only [List.getD, d, ← d3]; rfl,
        by rw [show e.q.text = texts p from he ▸ rfl]; simp [texts, l]⟩
    · cases c
      exact ⟨_, List.mem_filterMap.2 ⟨k, List.mem_range.2 (tx ▸ l), by
        simp only [Entry.out, Entry.ev, Req.map, List.getElem?_map, List.getElem?_eq_getElem l', Option.map_some]; rfl⟩, rfl⟩
  · rename_i c
    rw [if_neg fun d => c d.1] at pe
    obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) pe
    have l := (I.w2 u n).1
    refine .of (.pure rfl) ⟨by rw [al, e1, l]; rfl, by rw [al]; rfl, ?_, fun _ => by rw [al, e2]; exact I⟩
    rw [al, e2]
    have := (I.addPay (x := none) (cur' := (view σ).cur) n (by simpa using c) sm nofun (fun w => ⟨rfl, rfl, fun _ _ => rfl⟩)
      ((I.w2 u n).2 _) (nz := []) (by simpa using I.tb.cel) nofun nofun)
    simp only [Option.toList_none, List.map_nil, List.append_nil] at this
    exact (this.addVer (y := ⟨C.t, u, r, f⟩) rfl (by simp only [look_new n]; rfl)).tick (by exact List.append_nil _)
      (by rfl) (by rfl) (by rfl) le_rfl
end PrivacyGame.Recursive
