import FeeChannel.LightIndex
import FeeChannel.ChannelBytes
/-! The light Sync: advice stays good under tested servers and forks; a true session holds the record; the record is the block reader's. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : List (Nat × Nat) → W)
abbrev Ms (W : Type) := List (Nat × Nat × Nat × W × U)
def base (bs : List (Rwf W)) (ms : Ms W) : List (It W) := (X.ix o bs).flatMap (X.seed o P au vr) ++ X.mintI o P au vr ms
abbrev Rc (bs : List (Rwf W)) (ms : Ms W) := (X.sys o P Hs au vr).Rec (base o P X au vr bs ms) bs
abbrev Td (tip : Nat) (bs : List (Rwf W)) (ms : Ms W) := (X.sys o P Hs au vr).Tidy tip (base o P X au vr bs ms) bs
structure Ok (bs : List (Rwf W)) (ms : Ms W) (a : Wal W) : Prop where
  good : (X.sys o P Hs au vr).Good (fun _ => a.h) (base o P X au vr bs ms) bs a.toAdv
  seen : ∀ y ∈ a.seen, ∃ ys, ys.Nodup ∧ ys ⊆ X.win o G bs y.1 ∧ ys.map X.row = y.2.filter (X.pass o vr) ∧ ys.flatMap (X.seed o P au vr) ⊆ a.S
/-- rows that pass their path are rows of the chain; absence is true below c. Lists and digests are free. -/
structure Bare (s : Srv W) (c : Nat) (bs : List (Rwf W)) (ms : Ms W) : Prop where
  ent : ∀ w i y, s.ent w i = some y → y ∈ X.ix o bs
  nf : ∀ f w b, s.nf f w = some (some b) → b ∈ bs
  abs : ∀ f w, s.nf f w = some none → ∀ b ∈ bs, b.1 / P.E = f → b.1 < c → w ∉ filed P b
  mints : s.mints ⊆ ms
/-- all that a wallet may have stored -/
inductive Stored : List (Rwf W) → Ms W → Wal W → Prop
  | nil {bs ms} : Stored bs ms {}
  | sess {bs ms a a' s c up h} : Stored bs ms a → Td o P Hs X au vr s.tip bs ms → Bare o P X s c bs ms → h ≤ c → (∀ x, ∀ t < h, t / P.E < up x) →
      X.SyncK o P Hs au vr G dg up h s a a' → Stored bs ms a'
  | fork {bs ms a tip h bs' ms'} : Stored bs ms a → Td o P Hs X au vr tip bs ms → (∀ b, b.1 < h → (b ∈ bs ↔ b ∈ bs')) → (∀ m ∈ ms, m.1 < h → m ∈ ms') →
      Stored bs' ms' (X.back o P Hs au vr G h a)
variable {o P Hs X au vr G dg} {bs : List (Rwf W)} {ms : Ms W} {b : Rwf W} {g : GoF W} {x : It W} {a : Wal W} {tip : Nat}
local notation "Y" => FeePay.sys o P Hs X au vr
theorem sntI_t (m : x ∈ X.sntI o P au vr b g) : (Y).t x = b.1 := by
  obtain rfl | m := mem_cons.1 m; rfl
  obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
theorem rcvI_t (m : x ∈ X.rcvI o au vr b g) : (Y).t x = b.1 := by obtain rfl | m := mem_cons.1 m; rfl; cases mem_singleton.1 m; rfl
theorem own_t (m : x ∈ X.own o P au vr b) : (Y).t x = b.1 := (mem_append.1 m).elim (fun m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl)
  fun m => let ⟨_, _, m⟩ := mem_flatMap.1 m; sntI_t m
theorem mem_seed {y} : x ∈ X.seed o P au vr y ↔ (∃ g, (∃ i ∈ range (X.q (X.ik o vr)), X.recv o P (X.ik o vr) (fun j => (X.pub o au vr j).pk o P) y.1.2 y.2.1 i = some g) ∧
    x ∈ X.rcvI o au vr y.1 g) ∨ y.2.1.1.tau = X.tag o (X.ck o vr) (X.cut 8 y.2.1.2) ∧ x ∈ X.own o P au vr y.1 := by
  simp only [seed, mem_append, mem_flatMap, mem_filterMap, mem_ite_nil_right, beq_iff_eq]
theorem seed_t {y} (m : x ∈ X.seed o P au vr y) : (Y).t x = y.1.1 := (mem_seed.1 m).elim (fun ⟨_, _, m⟩ => rcvI_t m) (own_t ·.2)
theorem mem_ix {y} : y ∈ X.ix o bs ↔ y.1 ∈ bs ∧ y.2 ∈ (X.ents o y.1.2.toHd).zipIdx := by
  simp only [ix, mem_flatMap, mem_map]; exact ⟨fun ⟨_, a, _, b, e⟩ => e ▸ ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, _, b, rfl⟩⟩
theorem mem_mintI : x ∈ X.mintI o P au vr ms ↔ ∃ m ∈ ms, ∃ y, X.mv.minted o P au vr m.2 = some y ∧ .hld m.1 (pakV o au vr y.j, y.nt) = x := by
  simp only [mintI, mem_filterMap, Option.map_eq_some_iff]
theorem SyncK.of {s up h a'} (e : X.sync o P Hs au vr G dg up h s a = some a') : X.SyncK o P Hs au vr G dg up h s a a' :=
  let ⟨v, q, e⟩ := Option.map_eq_some_iff.1 e; ⟨v, Sys.Loop.of q, e⟩
theorem SyncK.det {s up h b c} (p : X.SyncK o P Hs au vr G dg up h s a b) (q : X.SyncK o P Hs au vr G dg up h s a c) : b = c := by
  obtain ⟨_, r, rfl⟩ := p; obtain ⟨_, r', rfl⟩ := q; cases Sys.Loop.det r r'; rfl
variable (on : ∀ c, P.off c = false)
include on
theorem seed_pass {y} (m : x ∈ X.seed o P au vr y) : X.pass o vr (X.row y) = true := any_eq_true.2 <| (mem_seed.1 m).elim
  (fun ⟨_, ⟨_, a, b⟩, _⟩ => ⟨_, .tail _ (mem_map_of_mem a), beq_iff_eq.2 (recv_some on b).2.2.2⟩) fun a => ⟨_, .head _, beq_iff_eq.2 a.1⟩
theorem Bare.box {s c} (h : Bare o P X s c bs ms) : (Y).Box (ask o P Hs s) (fun _ => 0) (fun _ => c) bs := .mk (low := fun _ _ _ _ => Nat.le_refl _) fun f k r e => by
  obtain ⟨e, t⟩ := Option.filter_eq_some_iff.1 e
  cases r with
  | none => rintro b m rfl _ l; exact Bool.eq_false_iff.2 fun u => h.abs _ _ e b m rfl l (contains_iff_mem.1 u)
  | some b => exact ⟨h.nf _ _ _ e, show b.1 / P.E = f ∧ files o P Hs k b = true ∧ 0 ≤ b.1 by simpa [on] using t⟩
theorem window_some {s c w r} (h : Bare o P X s c bs ms) (e : X.window o P vr G s w = some r) :
    r.1.1 = w ∧ s.lst w = some r.1.2 ∧ r.2.Nodup ∧ r.2 ⊆ X.win o G bs w ∧ r.2.map X.row = r.1.2.filter (X.pass o vr) := by
  simp only [window, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, cks_cons on, beq_iff_eq, decide_eq_true_eq, all_eq_true, Option.pure_def, Option.some.injEq] at e
  obtain ⟨l, a, ys, b, _, ⟨c, d, e, _⟩, rfl⟩ := e
  exact ⟨rfl, a, d, fun y m => mem_filter.2 ⟨let ⟨_, _, u⟩ := ((Sys.mapM_mem b).2 y).1 m; h.ent _ _ _ u, beq_iff_eq.2 (e y m)⟩, c⟩
theorem sync_ok {s c up h} (k : Ok o P Hs X au vr G bs ms a) (T : Td o P Hs X au vr s.tip bs ms) (B : Bare o P X s c bs ms) (l : h ≤ c) (u : ∀ x, ∀ t < h, t / P.E < up x) :
    (∀ a', X.sync o P Hs au vr G dg up h s a = some a' → a'.h = h ∧ Ok o P Hs X au vr G bs ms a' ∧ X.mintI o P au vr s.mints ⊆ a'.S ∧
      ∀ w ≤ s.tip / G, (∃ l, (w, l) ∈ a.seen ∧ (w, l) ∈ a'.seen ∧ dg l = s.dig w) ∨ ∀ r, X.window o P vr G s w = some r → r.1 ∈ a'.seen) ∧
    ((∀ f k, (ask o P Hs s f k).isSome = true) → (X.sync o P Hs au vr G dg up h s a).isSome = true) := by
  unfold sync
  generalize er : filterMap _ _ = rs
  have wr : ∀ r ∈ rs, ∃ w, X.window o P vr G s w = some r := fun r m => let ⟨w, _, e⟩ := mem_filterMap.1 (er ▸ m); ⟨w, e⟩
  refine (Sys.sync_spec (cur := fun _ => h) T (B.box on) (k.good.mono fun _ => Nat.min_le_left ..) (new := rs.flatMap (·.2.flatMap (X.seed o P au vr)) ++ X.mintI o P au vr s.mints)
    (fun x m => ⟨mem_append.2 ((mem_append.1 m).imp (fun m => ?_) fun m => let ⟨y, a, b⟩ := mem_mintI.1 m; mem_mintI.2 ⟨y, B.mints a, b⟩), Nat.zero_le _⟩)
    (fun _ => Nat.zero_le _) fun x => ⟨l, u x⟩).imp (fun t a' e0 => ?_) fun t v => Option.isSome_map.trans (t v)
  · obtain ⟨r, mr, m⟩ := mem_flatMap.1 m; obtain ⟨y, my, m⟩ := mem_flatMap.1 m; obtain ⟨w, e⟩ := wr r mr
    exact mem_flatMap.2 ⟨y, (mem_filter.1 ((window_some on B e).2.2.2.1 my)).1, m⟩
  · obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨t1, t2, t3⟩ := t v e
    simp only [append_subset] at t2
    refine ⟨t1, ⟨t1 ▸ t3, forall_mem_append.2 ⟨fun y m => let ⟨ys, b, c, d, e⟩ := k.seen y m; ⟨ys, b, c, d, e.trans t2.1⟩, forall_mem_map.2 fun r m => ?_⟩⟩, t2.2.2,
      fun w lw => Classical.or_iff_not_imp_left.2 fun n r e => mem_append_right _ (mem_map_of_mem (er ▸ mem_filterMap.2 ⟨w, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, e⟩))⟩
    · obtain ⟨w, e⟩ := wr r m; obtain ⟨rfl, _, c, d, e⟩ := window_some on B e
      exact ⟨_, c, d, e, fun _ v => t2.2.1 (mem_flatMap.2 ⟨r, m, v⟩)⟩
    · simp only [on, Bool.false_or, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq]
      rintro y my ⟨rfl, e⟩; exact n ⟨_, my, mem_append_left _ my, e⟩
theorem Stored.ok (G0 : 0 < G) (h : Stored o P Hs X au vr G dg bs ms a) : Ok o P Hs X au vr G bs ms a := by
  induction h with
  | nil => exact ⟨Sys.good_nil, nofun⟩
  | sess _ T B l u e ih => exact let ⟨_, r, e⟩ := e; ((sync_ok on ih T B l u).1 _ (Option.map_eq_some_iff.2 ⟨_, (Sys.Sync.true_rows T (B.box on)).1 r, e⟩)).2.1
  | fork _ T e e' ih =>
    refine ⟨ih.good.cut T (fun x m l => mem_append.2 ((mem_append.1 m).imp (fun m => ?_) fun m => ?_)) e, fun y m => ?_⟩
    · obtain ⟨y, my, m⟩ := mem_flatMap.1 m
      exact mem_flatMap.2 ⟨y, mem_ix.2 ((mem_ix.1 my).imp_left (e _ (seed_t m ▸ l)).1), m⟩
    · obtain ⟨y, a, b, c, rfl⟩ := mem_mintI.1 m; exact mem_mintI.2 ⟨y, e' y a l, b, c, rfl⟩
    · obtain ⟨m, l⟩ := mem_filter.1 m
      obtain ⟨ys, b, c, d, f⟩ := ih.seen y m
      simp only [on, Bool.false_or, decide_eq_true_eq] at l
      have lt {u} (v : u ∈ ys) := Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul G0).1 (Nat.lt_succ_of_le (Nat.le_of_eq (beq_iff_eq.1 (mem_filter.1 (c v)).2)))) l
      exact ⟨ys, b, fun u v => mem_filter.2 ((mem_filter.1 (c v)).imp_left fun t => mem_ix.2 ((mem_ix.1 t).imp_left (e _ (lt v)).1)), d,
        fun x v => mem_filter.2 ⟨f v, let ⟨_, v, t⟩ := mem_flatMap.1 v; decide_eq_true (seed_t t ▸ lt v)⟩⟩
/-- NO MISS below h: where the true lists and mints were read and absence was final, the record is held -/
theorem Ok.whole {h} (k : Ok o P Hs X au vr G bs ms a) (T : Td o P Hs X au vr tip bs ms) (l : h ≤ a.h) (mi : X.mintI o P au vr ms ⊆ a.S)
    (e : ∀ t < h, (t / G, (X.win o G bs (t / G)).map X.row) ∈ a.seen) (r : Rc o P Hs X au vr bs ms x) (lt : (Y).t x < h) : x ∈ a.S :=
  k.good.whole T (fun _ => l) (fun x m l => (mem_append.1 m).elim (fun m => by
    obtain ⟨y, my, m⟩ := mem_flatMap.1 m
    obtain ⟨ys, b, c, d, f⟩ := k.seen _ (e _ (seed_t m ▸ l))
    have ps {u} (v : u ∈ ys) : X.pass o vr (X.row u) = true := (mem_filter.1 (d ▸ mem_map_of_mem v)).2
    rw [filter_map] at d
    have p := (subperm_of_subset (l₂ := filter (X.pass o vr ∘ X.row) _) b fun u v => mem_filter.2 ⟨c v, ps v⟩).perm_of_length_le
      (Nat.le_of_eq (by simpa using (congrArg length d).symm))
    exact f (mem_flatMap.2 ⟨y, p.symm.subset (mem_filter.2 ⟨mem_filter.2 ⟨my, beq_iff_eq.2 rfl⟩, seed_pass on m⟩), m⟩)) (mi ·)) r lt
omit on in
theorem pick_true {α β} {f : α → β} {p : β → Bool} {L : List α} : (((L.map f).zipIdx.filter (p ·.1)).mapM fun y => L[y.2]?) = some (L.filter (p ∘ f)) := by
  rw [zipIdx_map, filter_map]; conv => rhs; rw [← zipIdx_map_fst 0 L, filter_map]
  refine mapM_zip.2 ⟨by simp only [length_map]; rfl, fun x m => ?_⟩
  erw [zip_map'] at m
  obtain ⟨y, my, rfl⟩ := mem_map.1 m; exact mem_zipIdx_iff_getElem?.1 (mem_filter.1 my).1
omit on in
theorem ask_true {f k} : (ask o P Hs (X.index o P G dg tip bs ms) f k).isSome = true := by
  simp only [ask, index, Option.isSome_filter, Option.any_some, Option.all_eq_true]
  intro b e; have := find?_some e
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  simp [files, this.1, -contains_eq_mem, this.2]
theorem window_true (nd : bs.Nodup) {w} : X.window o P vr G (X.index o P G dg tip bs ms) w =
    some ((w, (X.win o G bs w).map X.row), (X.win o G bs w).filter (X.pass o vr ∘ X.row)) := by
  have nw : (X.win o G bs w).Nodup := (nodup_flatMap.2 ⟨fun _ _ => (Nodup.of_map Prod.snd (by rw [zipIdx_map_snd]; exact nodup_range')).map fun _ _ e => (Prod.mk.inj e).2,
    nd.imp fun q _ u v => by obtain ⟨_, _, rfl⟩ := mem_map.1 u; obtain ⟨_, _, e⟩ := mem_map.1 v; exact q (Prod.mk.inj e).1.symm⟩).filter _
  simp only [window, index, Option.bind_eq_bind, Option.bind_some]
  rw [pick_true, Option.bind_some, (gd (u := ())).2 (by
    simp only [cks_cons on, filter_map, beq_self_eq_true, nw.filter, decide_true, cks_nil, all_eq_true, true_and, and_true]
    exact fun y m => (mem_filter.1 (mem_filter.1 m).1).2)]; rfl
/-- EXACT. After any stored history a session on the true tables ends and holds the record with all hits, or a list once served collides with the true one. -/
theorem exact (G0 : 0 < G) (h : Stored o P Hs X au vr G dg bs ms a) (T : Td o P Hs X au vr tip bs ms) (nd : bs.Nodup) :
    ∃ a', X.sync o P Hs au vr G dg (fun _ => tip / P.E + 1) tip (X.index o P G dg tip bs ms) a = some a' ∧
      ((∀ x, x ∈ a'.S ↔ Rc o P Hs X au vr bs ms x) ∧ (∀ x ∈ a'.S, (∃ t, (t, x) ∈ a'.dead) ↔ ∃ b ∈ bs, (Y).hit x b = true) ∨
        ∃ y ∈ a.seen, y.2 ≠ (X.win o G bs y.1).map X.row ∧ dg y.2 = dg ((X.win o G bs y.1).map X.row)) := by
  have B : Bare o P X (X.index o P G dg tip bs ms) tip bs ms := ⟨fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1,
    fun _ _ _ e => mem_of_find?_eq_some (Option.some.inj e), fun _ _ e b m f _ u => by simpa [f, u] using find?_eq_none.1 (Option.some.inj e) b m, Subset.refl _⟩
  obtain ⟨p1, p2⟩ := sync_ok (dg := dg) (up := fun _ => tip / P.E + 1) on (h.ok on G0) T B (Nat.le_refl _) fun _ _ l => Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt l))
  obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (p2 fun _ _ => ask_true)
  obtain ⟨e1, k, mi, w⟩ := p1 a' e
  refine ⟨a', e, Classical.or_iff_not_imp_right.2 fun n => ⟨fun x => ⟨k.good.S x, fun r => k.whole on T (Nat.le_of_eq e1.symm) mi (fun t l => ?_) r (r.lt T)⟩,
    fun x m => ⟨fun ⟨_, u⟩ => let ⟨b, v, _, y, _⟩ := k.good.tru _ u; ⟨b, v, y⟩, fun ⟨b, v, y⟩ => ⟨_, k.good.all x m b v (e1 ▸ T.tip.2 b v) y⟩⟩⟩⟩
  obtain ⟨l, u, v, d⟩ | u := w (t / G) (Nat.div_le_div_right (Nat.le_of_lt l))
  · exact (Classical.not_not.1 fun q => n ⟨_, u, q, d⟩ : l = _) ▸ v
  · exact u _ (window_true on nd)
/-- KEY MODE, with no step counter in the statement: the session ends, and its end is exact -/
theorem key_mode_ends (G0 : 0 < G) (h : Stored o P Hs X au vr G dg bs ms a) (T : Td o P Hs X au vr tip bs ms) (nd : bs.Nodup) :
    let Run := X.SyncK o P Hs au vr G dg (fun _ => tip / P.E + 1) tip (X.index o P G dg tip bs ms) a
    (∃ a', Run a') ∧ ∀ a', Run a' → (∀ x, x ∈ a'.S ↔ Rc o P Hs X au vr bs ms x) ∧ (∀ x ∈ a'.S, (∃ t, (t, x) ∈ a'.dead) ↔ ∃ b ∈ bs, (Y).hit x b = true) ∨
      ∃ y ∈ a.seen, y.2 ≠ (X.win o G bs y.1).map X.row ∧ dg y.2 = dg ((X.win o G bs y.1).map X.row) :=
  let ⟨a', e, p⟩ := exact on G0 h T nd; ⟨⟨a', .of e⟩, fun _ r => (SyncK.of e).det r ▸ p⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.key_mode_ends
