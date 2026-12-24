import BranchLedger.Front
/-! Pruning across branches, for any schedule that keeps what later forms may read. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

instance (x : P.Mined) : Decidable x.Ok := decidable_of_iff
  (x.f.l ≤ x.t ∧ (x.t < x.f.l + P.Λ x.f.sd.br ∧ P.cites x.f.sd.br x.f.l x.t) ∧ 0 < x.f.fee ∧ x.f.fee < 2 ^ 51 ∧ x.f.sd.vbal.natAbs < 2 ^ 51 ∧ 2 ≤ x.f.sd.n ∧
    x.f.sd.n < 2 ^ 12 ∧ x.f.sd.outs.length + 1 = x.f.sd.n ∧ x.f.sd.as.length = groups x.f.sd.n ∧ (P.pb x.f.sd.br x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0) ∧ P.era x.t + 1 < 2 ^ P.dE ∧
    (∃ K ∈ P.cap x.f.sd.br x.f.l, P.ix x.f.sd.br x.f.l ≤ K) ∧ P.ok x.t x.f.sd x.f.parts x.f.l x.f.fee = true ∧
    x.f.sd.lams = x.f.parts.map P.lam)
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩, fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩⟩

/-- Undo depth δ; the upper depth at each height; what a validator whose highest length is h still keeps: sets by era, roots by
anchor. What it drops once is gone. -/
structure Sched (P : Par W) where
  δ : ℕ
  dep : ℕ → ℕ
  (keepS keepR : ℕ → ℕ → Bool)
  era0 : P.era 0 = 0
  step : ∀ t, P.era (t + 1) ≤ P.era t + 1
  grow : ∀ t, dep t ≤ dep (t + 1) ∧ (dep t < dep (t + 1) → t + 1 ≤ 2 ^ dep t)
  now : ∀ t, ∀ h ≤ t + δ, keepS h (P.era t)
  need : ∀ b l t, P.cites b l t → l ≤ t → t < l + P.Λ b → P.dT b = dep l ∧ ∀ h ≤ t + δ, keepR h l ∧ ∀ g, P.ix b l ≤ g → g ≤ P.era t → keepS h g
/-- Length, highest length so far, held names with their heights, held roots and frontiers, tops of files, held mints. -/
structure St (P : Par W) where
  (len hi : ℕ)
  held : List (ℕ × ℕ)
  roots : List (ℕ × W)
  fronts : List (ℕ × Front W)
  files : List (List W)
  ms : List P.Mint
variable (P)
def clear (a : ℕ × ℕ) (b : Slot) : Bool :=
  decide (¬ (P.era a.1 = b.e ∧ a.2 = b.nf0) ∧ ¬ (b.p = true ∧ P.era a.1 = b.e + 1 ∧ a.2 = b.nf1))
def entry (s : Slot) : ℕ × ℕ := (s.t, P.filed s)
/-- Input by input: test, then file. -/
def admitAll : List (ℕ × ℕ) → List Slot → Option (List (ℕ × ℕ))
  | hd, [] => some hd
  | hd, s :: ss => if hd.all (P.clear · s) then admitAll (hd ++ [P.entry s]) ss else none
/-- Never dropped up to hi. -/
def keep (σ : Sched P) (hi : ℕ) (a : ℕ × ℕ) : Bool := decide (∀ h ≤ hi, σ.keepS h (P.era a.1))
/-- A mint is kept mat + δ blocks. -/
def keepW (δ hi : ℕ) (a : P.Mint) : Bool := decide (hi ≤ a.t + P.mat + δ)
def st0 (σ : Sched P) : St P := ⟨0, 0, [], [(0, P.rise P.front0 (σ.dep 0 + P.dP))], [(0, P.front0)], [], []⟩
variable {P}
def block (t : ℕ) (b : List P.Form) : List P.Mined := b.map (⟨t, ·⟩)
def minted (t : ℕ) (c : List (W × P.Hn × ℕ)) : List P.Mint := c.zipIdx.map fun z => ⟨t, z.2, z.1.1, z.1.2.1, z.1.2.2⟩
/-- Apply a block with forms b and mints c: the new state and the statements for Derive and the block proofs, or a refusal. -/
def St.apply (σ : Sched P) (s : St P) (b : List P.Form) (c : List (W × P.Hn × ℕ)) : Option (St P × List P.Stmt) :=
  if (∀ x ∈ block s.len b, x.Ok ∧ (s.roots.lookup x.f.l).isSome) ∧
      (b.map (·.sd.n)).sum + ((s.ms ++ minted s.len c).filter (·.t + P.mat = s.len)).length ≤ P.room s.len ∧
      ∀ m ∈ minted s.len c, m.i < 2 ^ 10 ∧ m.v < 2 ^ 51 ∧ m.t < 2 ^ 32 then
    (P.admitAll s.held (slots (block s.len b))).map fun hd =>
      let fr := (List.range (2 ^ P.dP)).foldl (fun f i => P.push (σ.dep s.len + P.dP) f (s.len * 2 ^ P.dP + i)
        (leafAt (block s.len b) (s.ms ++ minted s.len c) (s.len * 2 ^ P.dP + i))) ((s.fronts.lookup s.len).getD P.front0)
      let hi := max s.hi (s.len + 1)
      (⟨s.len + 1, hi, hd.filter fun a => σ.keepS hi (P.era a.1),
        ((s.len + 1, P.rise fr (σ.dep (s.len + 1) + P.dP)) :: s.roots).filter (σ.keepR hi ·.1),
        ((s.len + 1, fr) :: s.fronts).filter (hi ≤ ·.1 + σ.δ),
        if P.era s.len < P.era (s.len + 1) then s.files ++ [P.fileRoot ((hd.filter (P.era ·.1 = P.era s.len)).map (·.2))] else s.files,
        (s.ms ++ minted s.len c).filter (P.keepW σ.δ hi)⟩,
       b.map fun f => ⟨{f with parts := []}, (s.roots.lookup f.l).getD P.zero, s.files.take (P.ix f.sd.br f.l)⟩)
  else none
def St.undo (s : St P) : St P :=
  ⟨s.len - 1, s.hi, s.held.filter (·.1 < s.len - 1), s.roots.filter (·.1 < s.len), s.fronts.filter (·.1 < s.len),
    s.files.take (P.era (s.len - 1)), s.ms.filter (·.t < s.len - 1)⟩
/-- Moves: a block with the test of its evidence (Derive, covers, seals, any further rule) on the statements, or an undo. -/
inductive Op (P : Par W) where
  | apply (b : List P.Form) (c : List (W × P.Hn × ℕ)) (ev : List P.Stmt → Bool)
  | undo
/-- The pruned validator; an undo below the highest length less δ is refused. -/
def St.step (δ : Sched P) (s : St P) : Op P → St P × Bool
  | .apply b n ev => match s.apply δ b n with
    | some (s', xs) => if ev xs then (s', true) else (s, false)
    | none => (s, false)
  | .undo => if 0 < s.len ∧ s.hi < s.len + δ.δ then (s.undo, true) else (s, false)
/-- The validator that keeps all: (length, highest length, chain, mints). -/
noncomputable def fullStep (δ : ℕ) (u : ℕ × ℕ × List P.Mined × List P.Mint) : Op P → (ℕ × ℕ × List P.Mined × List P.Mint) × Bool
  | .apply b n ev => by
    classical
    exact if Valid (u.1 + 1) (u.2.2.1 ++ block u.1 b) (u.2.2.2 ++ minted u.1 n) ∧
        ev (b.map (stmt (u.2.2.1 ++ block u.1 b) (u.2.2.2 ++ minted u.1 n))) = true then
      ((u.1 + 1, max u.2.1 (u.1 + 1), u.2.2.1 ++ block u.1 b, u.2.2.2 ++ minted u.1 n), true) else (u, false)
  | .undo => if 0 < u.1 ∧ u.2.1 < u.1 + δ then ((u.1 - 1, u.2.1, pre u.2.2.1 (u.1 - 1), u.2.2.2.filter (·.t < u.1 - 1)), true) else (u, false)
def verdicts {σ : Type} (step : σ → Op P → σ × Bool) : σ → List (Op P) → List Bool
  | _, [] => []
  | s, o :: os => (step s o).2 :: verdicts step (step s o).1 os

theorem clear_iff (a b : Slot) : P.clear (P.entry a) b = true ↔ P.Passes a b := decide_eq_true_iff
theorem keep_iff (σ : Sched P) (hi : ℕ) (a : ℕ × ℕ) : P.keep σ hi a = true ↔ ∀ h ≤ hi, σ.keepS h (P.era a.1) := decide_eq_true_iff
theorem filter_of {α : Type} {l l' : List α} {p q : α → Bool} (e : l.filter p = l'.filter p) (h : ∀ a, q a → p a) : l.filter q = l'.filter q := by
  have k : ∀ l : List α, l.filter q = (l.filter p).filter q := fun l => by
    rw [List.filter_filter]; exact List.filter_congr fun a _ => by cases x : q a; exacts [rfl, (h a x).symm]
  rw [k, e, ← k]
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
theorem F_complete (ch : List P.Mined) {b l g : ℕ} (h : g < P.ix b l) : F (pre ch l) g = F ch g :=
  F_pre ch fun _ e => lt_of_era (P := P) (e ▸ h)
theorem pre_pre (ch : List P.Mined) {l l'} (h : l ≤ l') : pre (pre ch l') l = pre ch l := by
  rw [pre, pre, List.filter_filter, pre]
  exact List.filter_congr fun x _ => by by_cases c : x.t < l <;> simp [c]; omega
theorem Valid.pre {len ch ms} (V : Valid (P := P) len ch ms) {l : ℕ} (le : l ≤ len) : Valid l (pre ch l) (ms.filter (·.t < l)) :=
  ⟨V.sorted.filter _, fun _ h => (mem_pre.mp h).2, fun x h => V.each x (mem_pre.mp h).1, slots_pre ch l ▸ V.names.filter _,
    fun m h => ⟨of_decide_eq_true (List.mem_filter.mp h).2, (V.mints m (List.mem_filter.mp h).1).2⟩,
    V.places.sublist (List.filter_sublist.map _), fun t ht => (add_le_add (load_pre ch l t)
      (List.filter_sublist.filter _).length_le).trans (V.room t (ht.trans_le le))⟩
theorem minted_t {t} {c : List (W × P.Hn × ℕ)} : ∀ m ∈ minted t c, m.t = t := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
theorem block_t {t} {b : List P.Form} : ∀ x ∈ block t b, x.t = t := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
theorem valid_ext {len ch ms} (V : Valid (P := P) len ch ms) (b : List P.Form) (n) :
    Valid (len + 1) (ch ++ block len b) (ms ++ minted len n) ↔ ((∀ x ∈ block len b, x.Ok) ∧
      (b.map (·.sd.n)).sum + ((ms ++ minted len n).filter (·.t + P.mat = len)).length ≤ P.room len ∧
      ∀ m ∈ minted len n, m.i < 2 ^ 10 ∧ m.v < 2 ^ 51 ∧ m.t < 2 ^ 32) ∧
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
    exact ⟨⟨fun x hx => V'.each x (List.mem_append_right _ hx), by simpa only [ld, if_true] using V'.room len (by omega),
      fun m hm => (V'.mints m (List.mem_append_right _ hm)).2⟩, this.2.2, this.2.1⟩
  · rintro ⟨⟨a, r, r'⟩, c, d⟩
    refine ⟨List.pairwise_append.mpr ⟨V.sorted, List.pairwise_of_forall_mem_list fun x hx y hy => ?_, fun x hx y hy => ?_⟩,
      fun x hx => ?_, fun x hx => (List.mem_append.mp hx).elim (V.each x) (a x),
      sl ▸ List.pairwise_append.mpr ⟨V.names, d, c⟩, fun m hm => ?_, ?_, fun t ht => ?_⟩
    · rw [block_t x hx, block_t y hy]
    · have := V.below x hx; rw [block_t y hy]; omega
    · rcases List.mem_append.mp hx with h | h
      · have := V.below x h; omega
      · rw [block_t x h]; omega
    · rcases List.mem_append.mp hm with h | h
      exacts [(V.mints m h).imp_left (by omega), ⟨by rw [minted_t m h]; omega, r' m h⟩]
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨V.places, .of_map (·.2) (by simp [minted, Function.comp_def, List.nodup_range']), fun x hx y hy e => ?_⟩
      obtain ⟨m, h, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m', h', rfl⟩ := List.mem_map.mp hy
      have := (V.mints m h).1; have := minted_t m' h'; have := (Prod.mk.inj e).1; omega
    · rw [ld]; split_ifs with e
      · exact e ▸ r
      · rw [List.filter_append, (List.filter_eq_nil_iff (l := minted len n)).mpr fun x hx => by
          have := minted_t x hx; simp; omega, List.append_nil]
        exact V.room t (by omega)

/-- The pruned state s stands for the chain ch. -/
structure Rep (σ : Sched P) (s : St P) (ch : List P.Mined) (ms : List P.Mint) : Prop where
  valid : Valid s.len ch ms
  lo : s.len ≤ s.hi
  hi : s.hi ≤ s.len + σ.δ
  sub : ∀ a ∈ s.held, a ∈ (slots ch).map P.entry ∧ σ.keepS s.hi (P.era a.1)
  held : s.held.filter (P.keep σ s.hi) = ((slots ch).map P.entry).filter (P.keep σ s.hi)
  roots : ∀ l ≤ s.len, (∀ h ≤ s.hi, σ.keepR h l) → s.roots.lookup l = some (P.tn 0 (nleaf ch ms l) (σ.dep l + P.dP) 0)
  fronts : ∀ l ≤ s.len, s.hi ≤ l + σ.δ → ∃ f, s.fronts.lookup l = some f ∧ Keeps (P := P) (σ.dep l + P.dP) (leafAt ch ms) (l * 2 ^ P.dP) f
  files : s.files = (List.range (P.era s.len)).map fun g => P.fileRoot (F ch g)
  ws : s.ms = ms.filter (P.keepW σ.δ s.hi)

theorem rep0 (σ : Sched P) : Rep σ (P.st0 σ) ([] : List P.Mined) [] :=
  ⟨⟨by simp, by simp, by simp, by simp [slots], by simp, by simp, by simp [load]⟩, le_rfl, Nat.zero_le _, nofun, rfl,
    fun l hl _ => by
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact congrArg some (Keeps.root (ch := []) (l := 0) ((Nat.zero_mul _).symm ▸ keeps0 _)),
    fun l hl _ => by
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact ⟨_, rfl, (Nat.zero_mul _).symm ▸ keeps0 _⟩, by simp [st0, σ.era0], rfl⟩
theorem era_lt {t l g} (e : P.era t = g) (h : g < P.era l) : t < l := not_le.mp fun c => by have := P.era_mono c; omega

theorem Rep.undo {σ s ch ms} (R : Rep (P := P) σ s ch ms) (h0 : 0 < s.len) (h1 : s.hi < s.len + σ.δ) :
    Rep σ (s.undo) (pre ch (s.len - 1)) (ms.filter (·.t < s.len - 1)) := by
  have := R.lo
  have en : (slots (pre ch (s.len - 1))).map P.entry = ((slots ch).map P.entry).filter (·.1 < s.len - 1) := by
    rw [slots_pre, List.filter_map]; rfl
  refine ⟨R.valid.pre (Nat.sub_le _ _), by simp only [St.undo]; omega, by simp only [St.undo]; omega, fun a m => ?_, ?_, fun l hl h => ?_, fun l hl h => ?_, ?_,
    by simp only [St.undo, R.ws, List.filter_filter, Bool.and_comm]⟩
  · exact (R.sub a (List.mem_filter.mp m).1).imp_left fun x => en ▸ List.mem_filter.mpr ⟨x, (List.mem_filter.mp m).2⟩
  · simp only [St.undo, en, List.filter_filter]
    exact filter_of R.held fun a x => (Bool.and_eq_true_iff.mp x).1
  · simp only [St.undo] at hl h ⊢
    rw [lookup_filter (fun k => decide (k < s.len)) l (by simp; omega), (same_pre ch ms _).root hl]; exact R.roots l (by omega) h
  · simp only [St.undo] at hl h ⊢
    rw [lookup_filter (fun k => decide (k < s.len)) l (by simp; omega)]
    exact (R.fronts l (by omega) h).imp fun _ x => ⟨x.1, x.2.congr fun p hp => ((same_pre ch ms _).leaf hl p hp).symm⟩
  · simp only [St.undo, R.files, ← List.map_take, List.take_range]
    rw [min_eq_left (P.era_mono (by omega))]
    exact List.map_congr_left fun g hg => by rw [F_pre ch fun t e => era_lt e (List.mem_range.mp hg)]

theorem Rep.apply {σ s ch ms} (R : Rep (P := P) σ s ch ms) (b : List P.Form) (n) :
    (∀ r, s.apply σ b n = some r → Valid (s.len + 1) (ch ++ block s.len b) (ms ++ minted s.len n) ∧
      r.2 = b.map (stmt (ch ++ block s.len b) (ms ++ minted s.len n)) ∧
      r.1.len = s.len + 1 ∧ r.1.hi = max s.hi (s.len + 1) ∧ Rep σ r.1 (ch ++ block s.len b) (ms ++ minted s.len n)) ∧
    (Valid (s.len + 1) (ch ++ block s.len b) (ms ++ minted s.len n) → (s.apply σ b n).isSome) := by
  have lo := R.lo
  have hi := R.hi
  have nd := fun x (hx : x ∈ block s.len b) (ok : x.Ok) => block_t x hx ▸ σ.need _ _ _ ok.till.2 ok.since ok.till.1
  have rt : ∀ x ∈ block s.len b, x.Ok → s.roots.lookup x.f.l = some (root ch ms x.f.sd.br x.f.l) := fun x hx ok => by
    rw [root, (nd x hx ok).1]
    exact R.roots _ (block_t x hx ▸ ok.since) fun h le => ((nd x hx ok).2 h (by omega)).1
  have cl : (∀ x ∈ block s.len b, x.Ok) → ((∀ a ∈ s.held, ∀ c ∈ slots (block s.len b), P.clear a c = true) ↔
      ∀ a ∈ slots ch, ∀ c ∈ slots (block s.len b), P.Passes a c) := fun ok => by
    refine ⟨fun h a ha c hc => ?_, fun h a ha c hc => ?_⟩
    · by_cases k : P.keep σ s.hi (P.entry a) = true
      · exact (clear_iff _ _).mp (h _ (List.mem_filter.mp (R.held ▸ List.mem_filter.mpr ⟨List.mem_map_of_mem ha, k⟩)).1 c hc)
      · obtain ⟨x, hx, i, -, rfl⟩ := mem_slots.mp hc
        obtain ⟨y, hy, j, -, rfl⟩ := mem_slots.mp ha
        have rb := fun e => k ((keep_iff _ _ _).mpr fun h le => ((nd x hx (ok x hx)).2 h (by omega)).2 _ e (P.era_mono (R.valid.below y hy).le))
        exact ⟨fun e => rb (le_of_eq e.1.symm), fun e => rb ((Nat.le_succ _).trans_eq e.2.1.symm)⟩
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp (R.sub a ha).1
      exact (clear_iff _ _).mpr (h a ha' c hc)
  have du : (s.ms ++ minted s.len n).filter (·.t + P.mat = s.len) = (ms ++ minted s.len n).filter (·.t + P.mat = s.len) := by
    rw [List.filter_append, List.filter_append, R.ws, List.filter_filter]
    congr 1
    exact List.filter_congr fun x _ => by simp [keepW]; omega
  have sa := same_append ch _ ms _ (block_t (t := s.len) (b := b)) (minted_t (c := n))
  refine ⟨fun r hr => ?_, fun V => ?_⟩
  swap
  · obtain ⟨⟨a, rm⟩, c, d⟩ := (valid_ext R.valid b n).mp V
    rw [St.apply, if_pos ⟨fun x hx => ⟨a x hx, by rw [rt x hx (a x hx)]; rfl⟩, du ▸ rm⟩,
      (admit_spec _ _ _).mpr ⟨⟨(cl a).mpr c, d⟩, rfl⟩]
    rfl
  rw [St.apply] at hr
  obtain ⟨c0, hr⟩ := Option.ite_none_right_eq_some.mp hr
  obtain ⟨hd, ad, rfl⟩ := Option.map_eq_some_iff.mp hr
  clear hr
  obtain ⟨⟨c, d⟩, rfl⟩ := (admit_spec _ _ _).mp ad
  have a : ∀ x ∈ block s.len b, x.Ok := fun x hx => (c0.1 x hx).1
  have V := (valid_ext R.valid b n).mpr ⟨⟨a, du ▸ c0.2⟩, (cl a).mp c, d⟩
  have pa : ∀ l ≤ s.len, pre (ch ++ block s.len b) l = pre ch l := fun l hl => pre_append ch _ hl block_t
  have sl : slots (ch ++ block s.len b) = slots ch ++ slots (block s.len b) := List.flatMap_append
  obtain ⟨f, f1, f2⟩ := R.fronts s.len le_rfl hi
  have p2 : 0 < 2 ^ P.dP := by positivity
  have k1 := (f2.congr fun p hp => (sa.leaf le_rfl p hp).symm).many
    (fun i => leafAt (block s.len b) (s.ms ++ minted s.len n) (s.len * 2 ^ P.dP + i)) (2 ^ P.dP) fun i hi' => by
      rw [leafAt, leafAt, add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt hi', zero_add, born, born, du,
        List.filter_append (l₁ := ch), (List.filter_eq_nil_iff (l := ch)).mpr fun x hx => by
          have := R.valid.below x hx; simp; omega, List.nil_append]
  rw [← add_one_mul] at k1
  replace k1 := k1.grow (Nat.add_le_add_right (σ.grow s.len).1 _) fun x => pow_add 2 _ _ ▸ Nat.mul_le_mul_right _ ((σ.grow s.len).2 (by omega))
  have old : ∀ g < P.era s.len, F (ch ++ block s.len b) g = F ch g := fun g hg => by
    rw [← F_pre _ fun t e => era_lt e hg, pa _ le_rfl, F_pre _ fun t e => era_lt e hg]
  refine ⟨V, List.map_congr_left fun g hg => ?_, rfl, rfl, V, by simp, by simp only; omega, fun z m => ⟨?_, (List.mem_filter.mp m).2⟩, ?_,
    fun l hl h => ?_, fun l hl h => ?_, ?_, ?_⟩
  rotate_right
  · simp only [R.ws, List.filter_append, List.filter_filter]
    congr 1
    refine List.filter_congr fun z _ => ?_
    rw [Bool.eq_iff_iff]; simp only [keepW, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have hx : (⟨s.len, g⟩ : P.Mined) ∈ block s.len b := List.mem_map_of_mem (f := fun f => (⟨s.len, f⟩ : P.Mined)) hg
    have sn : g.l ≤ s.len := (a _ hx).since
    have := rt _ hx (a _ hx)
    simp only at this
    simp only [stmt, this, root, pa _ sn, sa.root sn, Option.getD_some, R.files, ← List.map_take, List.take_range]
    rw [min_eq_left (ix_le (P := P) sn)]
    congr 1
    exact List.map_congr_left fun u hu => by rw [F_complete ch (List.mem_range.mp hu)]
  · rw [sl, List.map_append]
    exact List.mem_append.mpr ((List.mem_append.mp (List.mem_filter.mp m).1).imp_left fun x => (R.sub z x).1)
  · dsimp only
    refine (filter_of (List.filter_filter.trans (List.filter_congr fun _ _ => Bool.and_self _)) fun z x => (keep_iff _ _ _).mp x _ le_rfl).trans ?_
    rw [sl, List.map_append, List.filter_append, List.filter_append, filter_of R.held fun z x => (keep_iff _ _ _).mpr fun h le =>
      (keep_iff _ _ _).mp x h (le.trans (le_max_left _ _))]
  · simp only at hl h ⊢
    rw [lookup_filter (σ.keepR (max s.hi (s.len + 1))) l (h _ le_rfl), f1, Option.getD_some]
    rcases Nat.eq_or_lt_of_le hl with rfl | lt
    · rw [List.lookup_cons_self, k1.root]
    · rw [List.lookup_cons, show (l == s.len + 1) = false by simp; omega, sa.root (by omega)]
      exact R.roots l (by omega) fun _ le => h _ (le.trans (le_max_left _ _))
  · simp only at hl h ⊢
    rw [lookup_filter (fun k => decide (max s.hi (s.len + 1) ≤ k + σ.δ)) l (by simpa using h), f1, Option.getD_some]
    rcases Nat.eq_or_lt_of_le hl with rfl | lt
    · rw [List.lookup_cons_self]
      exact ⟨_, rfl, k1⟩
    · rw [List.lookup_cons, show (l == s.len + 1) = false by simp; omega]
      exact (R.fronts l (by omega) (by omega)).imp fun _ x => ⟨x.1, x.2.congr fun p hp => (sa.leaf (by omega) p hp).symm⟩
  · have e1 := σ.step s.len
    have e2 := P.era_mono (Nat.le_succ s.len)
    simp only [R.files]
    split_ifs with c1
    · rw [show P.era (s.len + 1) = P.era s.len + 1 by omega, List.range_succ, List.map_append]
      refine congrArg₂ _ (List.map_congr_left fun g hg => by rw [old g (List.mem_range.mp hg)]) ?_
      rw [List.filter_append, filter_of (q := (P.era ·.1 = P.era s.len)) R.held fun z x => (keep_iff _ _ _).mpr fun h le => by
        rw [of_decide_eq_true x]; exact σ.now _ h (by omega)]
      simp only [List.map_singleton, F, sl, List.filter_append, List.map_append, List.filter_map, List.map_map, Function.comp_def, entry]
      rfl
    · rw [le_antisymm (not_lt.mp c1) e2]
      exact List.map_congr_left fun g hg => by rw [old g (List.mem_range.mp hg)]

/-- Later blocks do not change the statement of a mined form. -/
theorem stmt_stable (ch B : List P.Mined) (ms N : List P.Mint) (f : P.Form) {len} (hl : f.l ≤ len) (h : ∀ x ∈ B, x.t = len)
    (h' : ∀ m ∈ N, m.t = len) : stmt (ch ++ B) (ms ++ N) f = stmt ch ms f := by
  simp only [stmt, root, pre_append ch B hl h, (same_append ch B ms N h h').root hl]
theorem same_verdicts (δ : Sched P) (ops : List (Op P)) : ∀ (s : St P) (ch : List P.Mined) ms, Rep δ s ch ms →
    verdicts (St.step δ) s ops = verdicts (fullStep δ.δ) (s.len, s.hi, ch, ms) ops := by
  induction ops with
  | nil => intros; rfl
  | cons o ops ih =>
    intro s ch ms R
    cases o with
    | undo =>
      simp only [verdicts, St.step, fullStep]
      split_ifs with c
      · rw [ih _ _ _ (R.undo c.1 c.2)]; rfl
      · rw [ih _ _ _ R]
    | apply b n ev =>
      obtain ⟨h1, h2⟩ := R.apply b n
      simp only [verdicts, St.step, fullStep]
      cases hs : s.apply δ b n with
      | none =>
        rw [if_neg fun c => by simpa [hs] using h2 c.1]
        simp only [ih _ _ _ R]
      | some r =>
        obtain ⟨V, e1, e2, e3, R'⟩ := h1 r hs
        obtain ⟨s', xs⟩ := r
        simp only at e1 e2 e3 R'
        simp only [V, true_and, ← e1]
        split_ifs with c
        · rw [ih _ _ _ R', e2, e3]
        · rw [ih _ _ _ R]
end BranchLedgers.Par
