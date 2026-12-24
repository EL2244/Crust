import FlatLedger.NoteTreeFrontier
/-! An executable pruned validator with undo gives the verdicts and statements of the unpruned rules. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
variable {W : Type} {P : Par W}

instance (x : P.Mined) : Decidable x.Ok := decidable_of_iff
  (x.f.l ≤ x.t ∧ x.t < x.f.l + P.Λ ∧ 0 < x.f.fee ∧ x.f.fee < 2 ^ 51 ∧ x.f.sd.vbal.natAbs < 2 ^ 51 ∧
    x.f.sd.outs.length + 1 = x.f.sd.n ∧ (P.pb x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0) ∧ P.era x.t + 1 < 2 ^ P.dE ∧
    (∃ K ∈ P.cap x.f.sd.rest x.f.sd.n x.f.l, P.ix x.f.l ≤ K) ∧ P.ok x.t x.f.sd = true)
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- Length, highest length so far, held names with their heights, held roots and frontiers, file roots. -/
structure St (W : Type) where
  (len hi : ℕ)
  held : List (ℕ × ℕ)
  roots : List (ℕ × W)
  fronts : List (ℕ × Front W)
  files : List W
variable (P)
def clear (a : ℕ × ℕ) (b : Slot) : Bool :=
  decide (¬ (P.era a.1 = b.e ∧ a.2 = b.nf0) ∧ ¬ (b.p = true ∧ P.era a.1 = b.e + 1 ∧ a.2 = b.nf1))
def entry (s : Slot) : ℕ × ℕ := (s.t, P.filed s)
/-- Input by input: test, then file. -/
def admitAll : List (ℕ × ℕ) → List Slot → Option (List (ℕ × ℕ))
  | hd, [] => some hd
  | hd, s :: ss => if hd.all (P.clear · s) then admitAll (hd ++ [P.entry s]) ss else none
/-- A name of era e is kept while hi < (e+1)E + γ + Λ - 1 + δ. -/
def keep (δ hi : ℕ) (a : ℕ × ℕ) : Bool := decide (hi + 1 < (P.era a.1 + 1) * P.E + P.γ + P.Λ + δ)
def st0 : St W := ⟨0, 0, [], [(0, P.froot P.front0)], [(0, P.front0)], []⟩
variable {P}
def block (t : ℕ) (b : List P.Form) : List P.Mined := b.map (⟨t, ·⟩)
/-- Apply a block: the new state and the statements for Derive and the block proofs, or a refusal. -/
def St.apply (δ : ℕ) (s : St W) (b : List P.Form) : Option (St W × List P.Stmt) :=
  if (∀ x ∈ block s.len b, x.Ok ∧ (s.roots.lookup x.f.l).isSome) ∧ (b.map (·.sd.n)).sum ≤ P.room then
    (P.admitAll s.held (slots (block s.len b))).map fun hd =>
      let fr := (dated (block s.len b)).foldl P.push ((s.fronts.lookup s.len).getD P.front0)
      let hi := max s.hi (s.len + 1)
      (⟨s.len + 1, hi, hd.filter (P.keep δ hi), ((s.len + 1, P.froot fr) :: s.roots).filter (hi < ·.1 + P.Λ + δ),
        ((s.len + 1, fr) :: s.fronts).filter (hi ≤ ·.1 + δ),
        if (s.len + 1) % P.E = 0 then s.files ++ [P.fileRoot ((hd.filter (P.era ·.1 = P.era s.len)).map (·.2))] else s.files⟩,
       b.map fun f => ⟨f, (s.roots.lookup f.l).getD P.zero, s.files.take (P.ix f.l)⟩)
  else none
variable (P) in
def St.undo (s : St W) : St W :=
  ⟨s.len - 1, s.hi, s.held.filter (·.1 < s.len - 1), s.roots.filter (·.1 < s.len), s.fronts.filter (·.1 < s.len),
    s.files.take ((s.len - 1) / P.E)⟩
/-- Moves: a block with the test of its evidence (Derive, block proofs) on the statements, or an undo. -/
inductive Op (P : Par W) where
  | apply (b : List P.Form) (ev : List P.Stmt → Bool)
  | undo
/-- The pruned validator; an undo below the highest length less δ is refused. -/
def St.step (δ : ℕ) (s : St W) : Op P → St W × Bool
  | .apply b ev => match s.apply δ b with
    | some (s', xs) => if ev xs then (s', true) else (s, false)
    | none => (s, false)
  | .undo => if 0 < s.len ∧ s.hi < s.len + δ then (s.undo P, true) else (s, false)
/-- The validator that keeps all: (length, highest length, chain). -/
noncomputable def fullStep (δ : ℕ) (u : ℕ × ℕ × List P.Mined) : Op P → (ℕ × ℕ × List P.Mined) × Bool
  | .apply b ev => by
    classical exact if Valid (u.1 + 1) (u.2.2 ++ block u.1 b) ∧ ev (b.map (stmt (u.2.2 ++ block u.1 b))) = true then
      ((u.1 + 1, max u.2.1 (u.1 + 1), u.2.2 ++ block u.1 b), true) else (u, false)
  | .undo => if 0 < u.1 ∧ u.2.1 < u.1 + δ then ((u.1 - 1, u.2.1, pre u.2.2 (u.1 - 1)), true) else (u, false)
def verdicts {σ : Type} (step : σ → Op P → σ × Bool) : σ → List (Op P) → List Bool
  | _, [] => []
  | s, o :: os => (step s o).2 :: verdicts step (step s o).1 os

theorem clear_iff (a b : Slot) : P.clear (P.entry a) b = true ↔ P.Passes a b := decide_eq_true_iff
theorem keep_iff (δ hi : ℕ) (a : ℕ × ℕ) : P.keep δ hi a = true ↔ hi + 1 < (P.era a.1 + 1) * P.E + P.γ + P.Λ + δ :=
  decide_eq_true_iff
theorem admit_spec (ss : List Slot) : ∀ hd h', P.admitAll hd ss = some h' ↔
    ((∀ a ∈ hd, ∀ b ∈ ss, P.clear a b = true) ∧ ss.Pairwise P.Passes) ∧ h' = hd ++ ss.map P.entry := by
  induction ss with
  | nil => intro hd h'; simp only [admitAll, Option.some.injEq]; simpa using eq_comm
  | cons s ss ih =>
    intro hd h'
    simp only [admitAll, List.all_eq_true]
    split_ifs with c
    · simp only [ih, List.mem_append, List.mem_singleton, List.mem_cons, List.pairwise_cons, List.map_cons,
        List.append_assoc, List.singleton_append, or_imp, forall_and, forall_eq, clear_iff, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, imp_and]
      tauto
    · simp only [reduceCtorEq, false_iff]
      exact fun h => c fun a ha => h.1.1 a ha s List.mem_cons_self
theorem lookup_filter {α : Type} (p : ℕ → Bool) (k : ℕ) (hk : p k = true) (l : List (ℕ × α)) :
    (l.filter (p ·.1)).lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j, x⟩ := a
    by_cases e : k = j
    · subst e; simp [hk]
    · have : (k == j) = false := by simpa using e
      cases hp : p j <;> simp [hp, List.lookup_cons, this, ih]
theorem slots_pre (ch : List P.Mined) (l : ℕ) : slots (pre ch l) = (slots ch).filter (·.t < l) := by
  induction ch with
  | nil => rfl
  | cons x ch ih =>
    simp only [slots, pre, List.flatMap_cons, List.filter_append] at ih ⊢
    rw [← ih]
    by_cases c : x.t < l <;> simp [c, Mined.slots, Mined.slot, List.filter_map, Function.comp_def]
theorem F_pre (ch : List P.Mined) {l g : ℕ} (h : ∀ t, P.era t = g → t < l) : F (pre ch l) g = F ch g := by
  rw [F, slots_pre, List.filter_filter, F]
  congr 1
  refine List.filter_congr fun s _ => ?_
  by_cases c : P.era s.t = g
  · simp [c, h _ c]
  · simp [c]
/-- F_f is complete at anchors of index above f. -/
theorem F_complete (ch : List P.Mined) {l g : ℕ} (h : g < P.ix l) : F (pre ch l) g = F ch g :=
  F_pre ch fun _ e => lt_of_era (P := P) (e ▸ h)
/-- A form of block t whose anchor has index at most g has t < (g+1)E + γ + Λ - 1. -/
theorem reads_below {x : P.Mined} (h : x.Ok) {g : ℕ} (hg : P.ix x.f.l ≤ g) : x.t + 1 < (g + 1) * P.E + P.γ + P.Λ := by
  have := ix_lt (P := P) x.f.l
  have := h.till
  have := Nat.mul_le_mul_right P.E (Nat.succ_le_succ hg)
  simp only [Nat.succ_eq_add_one] at this; omega
theorem pre_all {ch : List P.Mined} {l} (h : ∀ x ∈ ch, x.t < l) : pre ch l = ch :=
  List.filter_eq_self.mpr fun x hx => by simpa using h x hx
theorem pre_pre (ch : List P.Mined) {l l'} (h : l ≤ l') : pre (pre ch l') l = pre ch l := by
  rw [pre, pre, List.filter_filter, pre]
  exact List.filter_congr fun x _ => by by_cases c : x.t < l <;> simp [c]; omega
theorem Valid.pre {len ch} (V : Valid (P := P) len ch) (l : ℕ) : Valid l (pre ch l) :=
  ⟨V.sorted.filter _, fun _ h => (mem_pre.mp h).2, fun x h => V.each x (mem_pre.mp h).1, slots_pre ch l ▸ V.names.filter _,
    fun t => (load_pre ch l t).trans (V.room t)⟩
theorem block_t {t} {b : List P.Form} : ∀ x ∈ block t b, x.t = t := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
theorem valid_ext {len ch} (V : Valid (P := P) len ch) (b : List P.Form) : Valid (len + 1) (ch ++ block len b) ↔
    ((∀ x ∈ block len b, x.Ok) ∧ (b.map (·.sd.n)).sum ≤ P.room) ∧
    (∀ a ∈ slots ch, ∀ c ∈ slots (block len b), P.Passes a c) ∧ (slots (block len b)).Pairwise P.Passes := by
  have ld : ∀ t, load (ch ++ block len b) t = if t = len then (b.map (·.sd.n)).sum else load ch t := fun t => by
    simp only [load, List.filter_append, List.map_append, List.sum_append]
    split_ifs with c
    · rw [List.filter_eq_nil_iff.mpr fun x hx => by have := V.below x hx; simp; omega,
        List.filter_eq_self.mpr fun x hx => by simp [block_t x hx, c]]
      simp [block, Function.comp_def]
    · rw [(List.filter_eq_nil_iff (l := block len b)).mpr fun x hx => by simp [block_t x hx]; omega]; simp
  have sl : slots (ch ++ block len b) = slots ch ++ slots (block len b) := List.flatMap_append
  constructor
  · intro V'
    have := List.pairwise_append.mp (sl ▸ V'.names)
    exact ⟨⟨fun x hx => V'.each x (List.mem_append_right _ hx), by simpa [ld] using V'.room len⟩, this.2.2, this.2.1⟩
  · rintro ⟨⟨a, r⟩, c, d⟩
    refine ⟨List.pairwise_append.mpr ⟨V.sorted, List.pairwise_of_forall_mem_list fun x hx y hy => ?_, fun x hx y hy => ?_⟩,
      fun x hx => ?_, fun x hx => (List.mem_append.mp hx).elim (V.each x) (a x),
      sl ▸ List.pairwise_append.mpr ⟨V.names, d, c⟩, fun t => ?_⟩
    · rw [block_t x hx, block_t y hy]
    · have := V.below x hx; rw [block_t y hy]; omega
    · rcases List.mem_append.mp hx with h | h
      · have := V.below x h; omega
      · rw [block_t x h]; omega
    · rw [ld]; split_ifs; exacts [r, V.room t]

/-- The pruned state s stands for the chain ch. -/
structure Rep (δ : ℕ) (s : St W) (ch : List P.Mined) : Prop where
  valid : Valid s.len ch
  lo : s.len ≤ s.hi
  hi : s.hi ≤ s.len + δ
  held : s.held = ((slots ch).map P.entry).filter (P.keep δ s.hi)
  roots : ∀ l ≤ s.len, s.hi < l + P.Λ + δ → s.roots.lookup l = some (root (pre ch l))
  fronts : ∀ l ≤ s.len, s.hi ≤ l + δ → ∃ f, s.fronts.lookup l = some f ∧ Keeps (dated (pre ch l)) f ∧ f.β ≤ P.era l ∧
    (f.β + 1 < 2 ^ P.dE ∨ f.n = 0)
  files : s.files = (List.range (s.len / P.E)).map fun g => P.fileRoot (F ch g)

theorem rep0 (δ : ℕ) : Rep δ P.st0 ([] : List P.Mined) :=
  ⟨⟨by simp, by simp, by simp, by simp [slots], by simp [load]⟩, le_rfl, Nat.zero_le _, rfl,
    fun l hl _ => by
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact congrArg some (Keeps.root (ch := []) keeps0 (Or.inr rfl)),
    fun l hl _ => by
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact ⟨_, rfl, keeps0, Nat.zero_le _, Or.inr rfl⟩, by simp [st0]⟩

theorem Rep.undo {δ s ch} (R : Rep (P := P) δ s ch) (h0 : 0 < s.len) (h1 : s.hi < s.len + δ) :
    Rep δ (s.undo P) (pre ch (s.len - 1)) := by
  have := R.lo
  refine ⟨R.valid.pre _, by simp only [St.undo]; omega, by simp only [St.undo]; omega, ?_, fun l hl h => ?_, fun l hl h => ?_, ?_⟩
  · simp only [St.undo, R.held, slots_pre, List.filter_map, List.filter_filter, Function.comp_def, entry, Bool.and_comm]
    rfl
  · simp only [St.undo] at hl h ⊢
    rw [lookup_filter (fun k => decide (k < s.len)) l (by simp; omega), pre_pre ch hl]; exact R.roots l (by omega) h
  · simp only [St.undo] at hl h ⊢
    rw [lookup_filter (fun k => decide (k < s.len)) l (by simp; omega), pre_pre ch hl]; exact R.fronts l (by omega) h
  · simp only [St.undo, R.files, ← List.map_take, List.take_range]
    rw [min_eq_left (Nat.div_le_div_right (by omega))]
    refine List.map_congr_left fun g hg => ?_
    rw [F_pre ch fun t e => ?_]
    by_contra c
    have := era_mono (P := P) (not_lt.mp c)
    have := List.mem_range.mp hg
    unfold era at *; omega

theorem Rep.apply {δ s ch} (R : Rep (P := P) δ s ch) (b : List P.Form) :
    (∀ r, s.apply δ b = some r → Valid (s.len + 1) (ch ++ block s.len b) ∧ r.2 = b.map (stmt (ch ++ block s.len b)) ∧
      r.1.len = s.len + 1 ∧ r.1.hi = max s.hi (s.len + 1) ∧ Rep δ r.1 (ch ++ block s.len b)) ∧
    (Valid (s.len + 1) (ch ++ block s.len b) → (s.apply δ b).isSome) := by
  have lo := R.lo
  have hi := R.hi
  have rt : ∀ x ∈ block s.len b, x.Ok → s.roots.lookup x.f.l = some (root (pre ch x.f.l)) := fun x hx ok => by
    have := ok.since; have := ok.till; have := block_t x hx
    exact R.roots _ (by omega) (by omega)
  have cl : (∀ x ∈ block s.len b, x.Ok) → ((∀ a ∈ s.held, ∀ c ∈ slots (block s.len b), P.clear a c = true) ↔
      ∀ a ∈ slots ch, ∀ c ∈ slots (block s.len b), P.Passes a c) := fun ok => by
    rw [R.held]
    refine ⟨fun h a ha c hc => ?_, fun h a ha c hc => ?_⟩
    · by_cases k : P.keep δ s.hi (P.entry a) = true
      · exact (clear_iff _ _).mp (h _ (List.mem_filter.mpr ⟨List.mem_map_of_mem ha, k⟩) c hc)
      · obtain ⟨x, hx, i, -, rfl⟩ := mem_slots.mp hc
        have rb := fun g => reads_below (ok x hx) (g := g)
        have := block_t x hx
        replace k : ¬ s.hi + 1 < (P.era a.t + 1) * P.E + P.γ + P.Λ + δ := fun z => k ((keep_iff _ _ _).mpr z)
        exact ⟨fun e => by have := rb (P.era a.t) (le_of_eq e.1.symm); omega,
          fun e => by have := rb (P.era a.t) (e.2.1 ▸ Nat.le_succ _); omega⟩
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
      exact (clear_iff _ _).mpr (h a ha' c hc)
  refine ⟨fun r hr => ?_, fun V => ?_⟩
  swap
  · obtain ⟨⟨a, rm⟩, c, d⟩ := (valid_ext R.valid b).mp V
    rw [St.apply, if_pos ⟨fun x hx => ⟨a x hx, by rw [rt x hx (a x hx)]; rfl⟩, rm⟩,
      (admit_spec _ _ _).mpr ⟨⟨(cl a).mpr c, d⟩, rfl⟩]
    rfl
  rw [St.apply] at hr
  obtain ⟨c0, hr⟩ := Option.ite_none_right_eq_some.mp hr
  obtain ⟨hd, ad, rfl⟩ := Option.map_eq_some_iff.mp hr
  clear hr
  obtain ⟨⟨c, d⟩, rfl⟩ := (admit_spec _ _ _).mp ad
  have a : ∀ x ∈ block s.len b, x.Ok := fun x hx => (c0.1 x hx).1
  have V := (valid_ext R.valid b).mpr ⟨⟨a, c0.2⟩, (cl a).mp c, d⟩
  have pa : ∀ l ≤ s.len, pre (ch ++ block s.len b) l = pre ch l := fun l hl => pre_append ch _ hl block_t
  have sl : slots (ch ++ block s.len b) = slots ch ++ slots (block s.len b) := List.flatMap_append
  obtain ⟨f, f1, f2, f3, f4⟩ := R.fronts s.len le_rfl hi
  rw [pre_all R.valid.below] at f2
  have da : dated (ch ++ block s.len b) = dated ch ++ dated (block s.len b) := List.flatMap_append
  have de : ∀ z ∈ dated (block s.len b), ∃ x ∈ block s.len b, z.1 = P.era s.len := fun z hz => by
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨x, hx, congrArg P.era (block_t x hx)⟩
  obtain ⟨k1, k2⟩ := Keeps.pushAll (P.era s.len) (dated (block s.len b)) (fun z hz => (de z hz).choose_spec.2) f2 f3 (by
    rw [← da, ← notes_dated, notes_length _ V.each]; exact (era_room V.room _).trans P.fitN)
  rw [← da] at k1
  have k3 : (List.foldl P.push f (dated (block s.len b))).β ≤ P.era s.len := by rcases k2 with e | e <;> omega
  have k4 : (List.foldl P.push f (dated (block s.len b))).β + 1 < 2 ^ P.dE ∨ (List.foldl P.push f (dated (block s.len b))).n = 0 := by
    cases hb : dated (block s.len b) with
    | nil => exact f4
    | cons z zs =>
      obtain ⟨x, hx, -⟩ := de z (hb ▸ List.mem_cons_self)
      have := (a x hx).eras
      rw [block_t x hx] at this; rw [hb] at k3; omega
  have old : ∀ g < s.len / P.E, F (ch ++ block s.len b) g = F ch g := fun g hg => by
    have t : ∀ t, P.era t = g → t < s.len := fun t e => by
      by_contra c
      have := era_mono (P := P) (not_lt.mp c)
      unfold era at *; omega
    rw [← F_pre _ t, pa _ le_rfl, F_pre _ t]
  refine ⟨V, List.map_congr_left fun g hg => ?_, rfl, rfl, V, by simp, by simp only; omega, ?_, fun l hl h => ?_,
    fun l hl h => ?_, ?_⟩
  · have hx : (⟨s.len, g⟩ : P.Mined) ∈ block s.len b := List.mem_map_of_mem (f := fun f => (⟨s.len, f⟩ : P.Mined)) hg
    have sn : g.l ≤ s.len := (a _ hx).since
    have := rt _ hx (a _ hx)
    simp only at this
    simp only [stmt, this, pa _ sn, Option.getD_some, R.files, ← List.map_take, List.take_range]
    rw [min_eq_left (show P.ix g.l ≤ s.len / P.E from ix_le (P := P) sn)]
    congr 1
    exact List.map_congr_left fun u hu => by rw [F_complete ch (List.mem_range.mp hu)]
  · simp only [R.held, sl, List.map_append, List.filter_append, List.filter_filter]
    congr 1
    refine List.filter_congr fun z _ => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, keep_iff, keep_iff]; omega
  · simp only at hl h ⊢
    rw [lookup_filter (fun k => decide (max s.hi (s.len + 1) < k + P.Λ + δ)) l (by simpa using h), f1, Option.getD_some]
    rcases Nat.eq_or_lt_of_le hl with rfl | lt
    · rw [pre_all V.below, List.lookup_cons_self, k1.root k4]
    · rw [List.lookup_cons, show (l == s.len + 1) = false by simp; omega, pa l (by omega)]
      exact R.roots l (by omega) (by omega)
  · simp only at hl h ⊢
    rw [lookup_filter (fun k => decide (max s.hi (s.len + 1) ≤ k + δ)) l (by simpa using h), f1, Option.getD_some]
    rcases Nat.eq_or_lt_of_le hl with rfl | lt
    · rw [pre_all V.below, List.lookup_cons_self]
      exact ⟨_, rfl, k1, k3.trans (era_mono (Nat.le_succ _)), k4⟩
    · rw [List.lookup_cons, show (l == s.len + 1) = false by simp; omega, pa l (by omega)]
      exact R.fronts l (by omega) (by omega)
  · simp only [R.files, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
    split_ifs with c1
    · rw [List.range_succ, List.map_append]
      refine congrArg₂ _ (List.map_congr_left fun g hg => by rw [old g (List.mem_range.mp hg)]) ?_
      simp only [List.map_singleton, F, sl, R.held, List.filter_append, List.map_append, List.filter_filter,
        List.filter_map, List.map_map, Function.comp_def, entry]
      congr 4
      refine List.filter_congr fun z hz => ?_
      obtain ⟨x, hx, i, -, rfl⟩ := mem_slots.mp hz
      have := (R.valid.each x hx).since
      have := (R.valid.each x hx).till
      have e1 := Nat.lt_mul_div_succ s.len P.E_pos
      have e2 := Nat.div_add_mod (s.len + 1) P.E
      rw [Bool.eq_iff_iff, Bool.and_eq_true, keep_iff]
      refine ⟨(·.1), fun e => ⟨e, ?_⟩⟩
      have e : P.era x.t = s.len / P.E := of_decide_eq_true e
      show _ < (P.era x.t + 1) * _ + _ + _ + _
      rw [e, mul_comm]; omega
    · exact List.map_congr_left fun g hg => by rw [old g (List.mem_range.mp hg)]

theorem Rep.step {δ s ch} (R : Rep (P := P) δ s ch) (o : Op P) :
    (s.step δ o).2 = (fullStep δ (s.len, s.hi, ch) o).2 ∧ (fullStep δ (s.len, s.hi, ch) o).1.1 = (s.step δ o).1.len ∧
    (fullStep δ (s.len, s.hi, ch) o).1.2.1 = (s.step δ o).1.hi ∧ Rep δ (s.step δ o).1 (fullStep δ (s.len, s.hi, ch) o).1.2.2 := by
  cases o with
  | undo =>
    simp only [St.step, fullStep]
    split_ifs with c
    exacts [⟨rfl, rfl, rfl, R.undo c.1 c.2⟩, ⟨rfl, rfl, rfl, R⟩]
  | apply b ev =>
    obtain ⟨h1, h2⟩ := R.apply b
    simp only [St.step, fullStep]
    cases hs : s.apply δ b with
    | none => rw [if_neg fun c => by simpa [hs] using h2 c.1]; exact ⟨rfl, rfl, rfl, R⟩
    | some r =>
      obtain ⟨V, e1, e2, e3, R'⟩ := h1 r hs
      obtain ⟨s', xs⟩ := r
      simp only at e1 e2 e3 R'
      simp only [V, true_and, ← e1]
      split_ifs with c
      exacts [⟨rfl, e2.symm, e3.symm, R'⟩, ⟨rfl, rfl, rfl, R⟩]
/-- After any moves the pruned state stands for the chain of the full validator, which is valid. -/
theorem rep_final (δ : ℕ) (ops : List (Op P)) : ∀ (s : St W) (ch : List P.Mined), Rep δ s ch →
    Rep δ (ops.foldl (fun s o => (s.step δ o).1) s) (ops.foldl (fun u o => (fullStep δ u o).1) (s.len, s.hi, ch)).2.2 := by
  induction ops with
  | nil => intro s ch R; exact R
  | cons o ops ih =>
    intro s ch R
    obtain ⟨-, a, b, c⟩ := R.step o
    have := ih _ _ c
    rw [← a, ← b] at this
    exact this
/-- Later blocks do not change the statement of a mined form. -/
theorem stmt_stable (ch B : List P.Mined) (f : P.Form) {len} (hl : f.l ≤ len) (h : ∀ x ∈ B, x.t = len) :
    stmt (ch ++ B) f = stmt ch f := by simp only [stmt, pre_append ch B hl h]
/-- The held names lie in eras not yet dropped: each is below the length, with hi + 1 < t + E + γ + Λ + δ for its height t. -/
theorem Rep.window {δ s ch} (R : Rep (P := P) δ s ch) : ∀ a ∈ s.held, a.1 < s.len ∧ s.hi + 1 < a.1 + P.E + P.γ + P.Λ + δ := by
  intro a ha
  rw [R.held] at ha
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
  obtain ⟨x, hx, i, -, rfl⟩ := mem_slots.mp hz
  have := (keep_iff _ _ _).mp h2
  have e := Nat.div_mul_le_self x.t P.E
  simp only [entry, Mined.slot, era, add_mul, one_mul] at this ⊢
  exact ⟨R.valid.below x hx, by omega⟩

theorem same_verdicts (δ : ℕ) (ops : List (Op P)) : ∀ (s : St W) (ch : List P.Mined), Rep δ s ch →
    verdicts (St.step δ) s ops = verdicts (fullStep δ) (s.len, s.hi, ch) ops := by
  induction ops with
  | nil => intros; rfl
  | cons o ops ih =>
    intro s ch R
    cases o with
    | undo =>
      simp only [verdicts, St.step, fullStep]
      split_ifs with c
      · rw [ih _ _ (R.undo c.1 c.2)]; rfl
      · rw [ih _ _ R]
    | apply b ev =>
      obtain ⟨h1, h2⟩ := R.apply b
      simp only [verdicts, St.step, fullStep]
      cases hs : s.apply δ b with
      | none =>
        rw [if_neg fun c => by simpa [hs] using h2 c.1]
        simp only [ih _ _ R]
      | some r =>
        obtain ⟨V, e1, e2, e3, R'⟩ := h1 r hs
        obtain ⟨s', xs⟩ := r
        simp only at e1 e2 e3 R'
        simp only [V, true_and, ← e1]
        split_ifs with c
        · rw [ih _ _ R', e2, e3]
        · rw [ih _ _ R]
end FlatLedger.Par
