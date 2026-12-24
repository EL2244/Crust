import SeedRecovery.LedgerInterface
/-! miss_adds_nothing, prefixes, keys: facts of Accept alone (no hash assumption). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List LedgerRules.Safe.SeedWalletLaws
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {au vr : W} {s s' : List (Ev W)} {ρ : Rw W} {l : List (Rw W)}
def Ev.t : Ev W → Nat | .cr c => c.t | .sp t .. => t | .out x => x.t | .own t .. => t | .sec t .. => t | .hist t .. => t
def cutTo (b : Nat) (s : List (Ev W)) : List (Ev W) := s.filter (·.t < b)
def Rw.pl (ρ : Rw W) : Nat × Nat × Nat := (ρ.t, ρ.i, ρ.r)
def Rw.lt (a b : Rw W) : Prop := a.t < b.t ∨ a.t = b.t ∧ (a.i < b.i ∨ a.i = b.i ∧ a.r < b.r)
namespace Ver
variable (o X vr s ρ) in
/-- a whole tag passes -/
def hit : Bool := X.dOk o vr ρ || (X.listed s ρ.t).any (X.nOk o ·.2 ρ) || X.oOk o vr ρ
local notation "RUN" => run o P Hs X au vr
local notation "EVS" => evs o P Hs X au vr
theorem fat_mem {c} (m : c ∈ X.fat o P au vr ρ) : X.dOk o vr ρ = true ∧ c.t = ρ.t := by
  unfold fat at m; split at m
  · dsimp only at m; split at m
    · next h => simp only [Bool.and_eq_true] at h; obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact ⟨h.1.1.1.1, rfl⟩
    · cases m
  · cases m
theorem thin_mem {c} : c ∈ X.thin o s ρ ↔ ∃ y ∈ X.listed s ρ.t, X.nOk o y.2 ρ = true ∧ ∃ n ∈ ρ.prs.filterMap (X.opn o y.1.nt.pk y.1.fp y.2 ρ.e.box),
    c = ⟨n.1, y.1.j, y.1.fp, n.2, some y.2, ρ.t⟩ := by
  simp only [thin, mem_eraseDups, mem_flatMap, mem_filter, mem_map, and_assoc, eq_comm]
theorem fee_mem {c} (m : c ∈ X.feeCr o P au vr ρ) : c.ch = none ∧ c.t = ρ.t := by
  unfold feeCr at m; split at m
  · dsimp only at m; split at m
    · cases mem_singleton.1 m; exact ⟨rfl, rfl⟩
    · cases m
  · cases m
theorem mem_crs {c} : c ∈ crs s ↔ .cr c ∈ s := by
  simp only [crs, mem_filterMap]; exact ⟨fun ⟨e, a, b⟩ => by cases e <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem mem_listed {y t} : y ∈ X.listed s t ↔ .cr y.1 ∈ s ∧ (X.off 25 = true ∨ y.1.t < t) ∧ t ≤ y.1.t + X.Lam ∧ y.1.ch = some y.2 := by
  simp only [listed, mem_filterMap, mem_crs, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, a, b, _, c, e⟩ => by subst e; exact ⟨a, b.1, b.2, c⟩, fun ⟨a, b, c, e⟩ => ⟨_, a, ⟨b, c⟩, _, e, rfl⟩⟩
theorem cr_evs {c} : .cr c ∈ EVS s ρ ↔ c ∈ X.fat o P au vr ρ ∨ c ∈ X.thin o s ρ ∨ X.oOk o vr ρ = true ∧ c ∈ X.feeCr o P au vr ρ := by
  simp [evs, own, own1, or_assoc]
theorem evs_t {e} (m : e ∈ EVS s ρ) : e.t = ρ.t := by
  cases e
  case cr c =>
    rcases cr_evs.1 m with m | m | m
    · exact (fat_mem m).2
    · obtain ⟨_, _, _, _, _, rfl⟩ := thin_mem.1 m; rfl
    · exact (fee_mem m.2).2
  all_goals simp [evs, own, own1, reads] at m; simp only [Ev.t]
  case out => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := m; rfl
  all_goals grind
/-- miss_adds_nothing: a row on which no whole tag passes adds nothing -/
theorem miss_adds_nothing (h : X.hit o vr s ρ = false) : EVS s ρ = [] := by
  simp only [hit, Bool.or_eq_false_iff, any_eq_false] at h
  have a : X.fat o P au vr ρ = [] := eq_nil_iff_forall_not_mem.2 fun c m => by simp [(fat_mem m).1] at h
  have b : X.thin o s ρ = [] := eq_nil_iff_forall_not_mem.2 fun c m => let ⟨y, a, b, _⟩ := thin_mem.1 m; h.1.2 y a b
  simp [evs, a, b, h.2]
theorem run_cons : RUN s (ρ :: l) = RUN (s ++ EVS s ρ) l := rfl
theorem run_append {l'} : RUN s (l ++ l') = RUN (RUN s l) l' := foldl_append
theorem run_ext : ∃ e, RUN s l = s ++ e ∧ ∀ x ∈ e, ∃ ρ ∈ l, x.t = ρ.t := by
  induction l generalizing s with
  | nil => exact ⟨[], (append_nil _).symm, nofun⟩
  | cons ρ l ih =>
    obtain ⟨e, a, b⟩ := ih (s := s ++ EVS s ρ)
    exact ⟨_, a.trans (append_assoc ..), forall_mem_append.2 ⟨fun x m => ⟨ρ, .head _, evs_t m⟩, fun x m => let ⟨y, u, v⟩ := b x m; ⟨y, .tail _ u, v⟩⟩⟩
theorem run_pre : s <+: RUN s l := by
  induction l generalizing s with
  | nil => exact prefix_rfl
  | cons ρ l ih => exact (prefix_append ..).trans ih
/-- miss_adds_nothing on a run: any sublist that keeps the rows that are hit when they are reached gives the same log -/
theorem run_keep {keep : Rw W → Bool} (h : ∀ a ρ b, l = a ++ ρ :: b → X.hit o vr (RUN s a) ρ = true → keep ρ = true) : RUN s (l.filter keep) = RUN s l := by
  induction l generalizing s with
  | nil => rfl
  | cons ρ l ih =>
    have := ih (s := s ++ EVS s ρ) fun a x b e => h (ρ :: a) x b (congrArg _ e)
    rw [filter_cons, run_cons, ← this]; split; rfl
    next n => rw [miss_adds_nothing (s := s) (Bool.eq_false_iff.2 fun q => n (h [] ρ l rfl q)), append_nil]
variable (X) in
/-- K holds each key that can be listed from height a on -/
def Keys (K : List W) (a : Nat) (s : List (Ev W)) : Prop := ∀ c k, .cr c ∈ s → c.ch = some k → a ≤ c.t + X.Lam → k ∈ K
theorem Keys.at {a} (h : ∀ e ∈ s, e.t < a) : X.Keys ((X.listed s a).map (·.2)) a s :=
  fun c k m e t => mem_map.2 ⟨(c, k), mem_listed.2 ⟨m, .inr (h _ m), t, e⟩, rfl⟩
theorem Keys.mono {K K' a b} (h : X.Keys K a s) (k : K ⊆ K') (l : a ≤ b) : X.Keys K' b s := fun c x m e t => k (h c x m e (by omega))
theorem Keys.listed {K a t y} (h : X.Keys K a s) (l : a ≤ t) (m : y ∈ X.listed s t) : y.2 ∈ K :=
  let ⟨m, _, u, e⟩ := mem_listed.1 m; h _ _ m e (by omega)
/-- only fat rows bring keys -/
theorem Keys.run {K a} (h : X.Keys K a s) (g : ∀ ρ ∈ l, a ≤ ρ.t ∧ ∀ c ∈ X.fat o P au vr ρ, ∀ k, c.ch = some k → k ∈ K) : X.Keys K a (RUN s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons ρ l ih =>
    refine ih (fun c k m e t => (mem_append.1 m).elim (h c k · e t) fun m => ?_) fun x m => g x (.tail _ m)
    rcases cr_evs.1 m with m | m | m
    · exact (g ρ (.head _)).2 c m k e
    · obtain ⟨y, u, _, _, _, rfl⟩ := thin_mem.1 m; cases e; exact h.listed (g ρ (.head _)).1 u
    · rw [(fee_mem m.2).1] at e; cases e
/-- every listed key was opened by a fat row -/
theorem listed_fat {y t} (m : y ∈ X.listed (RUN [] l) t) : ∃ ρ ∈ l, ∃ c ∈ X.fat o P au vr ρ, c.ch = some y.2 := by
  have := (Keys.run (K := (l.flatMap (X.fat o P au vr)).filterMap (·.ch)) (Hs := Hs) (a := 0) (s := []) (fun _ _ => nofun) fun ρ m =>
    ⟨Nat.zero_le _, fun c u k e => mem_filterMap.2 ⟨c, mem_flatMap.2 ⟨ρ, m, u⟩, e⟩⟩).listed (Nat.zero_le _) m
  obtain ⟨c, u, e⟩ := mem_filterMap.1 this; obtain ⟨ρ, a, b⟩ := mem_flatMap.1 u; exact ⟨ρ, a, c, b, e⟩
/-- the two trips suffice -/
theorem run_trips {K a} {keep : Rw W → Bool} (h : X.Keys K a s) (g : ∀ ρ ∈ l, a ≤ ρ.t ∧ ∀ c ∈ X.fat o P au vr ρ, ∀ k, c.ch = some k → k ∈ K)
    (n : ∀ ρ ∈ l, X.dOk o vr ρ = true ∨ (∃ k ∈ K, X.nOk o k ρ = true) ∨ X.oOk o vr ρ = true → keep ρ = true) : RUN s (l.filter keep) = RUN s l :=
  run_keep fun u ρ v e q => by
    have m : ρ ∈ l := by simp [e]
    simp only [hit, Bool.or_eq_true, any_eq_true, or_assoc] at q
    exact n ρ m (q.imp_right (.imp_left fun ⟨y, c, d⟩ => ⟨_, (h.run fun x mx => g x (by simp [e, mx])).listed (g ρ m).1 c, d⟩))
/-- fewer rows give no other credit -/
theorem run_mono {l'} (u : l <+ l') : ∀ {s s'}, (∀ c, .cr c ∈ s → .cr c ∈ s') → ∀ c, .cr c ∈ RUN s l → .cr c ∈ RUN s' l' := by
  induction u with
  | slnil => exact id
  | cons _ _ ih => exact fun h => ih fun c m => mem_append_left _ (h c m)
  | cons_cons ρ _ ih =>
    refine fun h => ih fun c m => mem_append.2 ((mem_append.1 m).imp (h c) fun m => cr_evs.2 ((cr_evs.1 m).imp_right (.imp_left fun m => ?_)))
    obtain ⟨y, a, b⟩ := thin_mem.1 m; exact thin_mem.2 ⟨y, mem_listed.2 ((mem_listed.1 a).imp_left (h _)), b⟩

variable {ch : List (List (Body W))}
theorem mem_rowsB {t i b} (m : ρ ∈ X.rowsB o t i b) : (b.pairs.length = X.C * b.As.length ∧ X.fit b.branch b.till = true) ∧ X.shape o b.As.length b.memo = true ∧ ρ.r < b.As.length ∧ ρ = X.row o t i b ρ.r := by
  unfold rowsB at m; split at m
  · next h => simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; obtain ⟨r, a, rfl⟩ := mem_map.1 m; exact ⟨h.1, h.2, mem_range.1 a, rfl⟩
  · cases m
theorem rowsB_pl {t i b} (m : ρ ∈ X.rowsB o t i b) : ρ.t = t ∧ ρ.i = i := by rw [(mem_rowsB m).2.2.2]; exact ⟨rfl, rfl⟩
theorem mem_rows : ρ ∈ X.rows o ch ↔ ∃ b, Safe.SeedWalletLaws.At ch ρ.t ρ.i b ∧ ρ ∈ X.rowsB o ρ.t ρ.i b := by
  simp only [rows, mem_flatMap, mem_zipIdx_iff_getElem?, Safe.SeedWalletLaws.At]
  exact ⟨fun ⟨B, a, y, b, c⟩ => by obtain ⟨u, v⟩ := rowsB_pl c; rw [u, v]; exact ⟨_, ⟨_, a, b⟩, c⟩, fun ⟨b, ⟨l, u, v⟩, c⟩ => ⟨(l, _), u, (b, _), v, c⟩⟩
theorem zip_lt {α} (l : List α) : l.zipIdx.Pairwise (·.2 < ·.2) := by
  have := @pairwise_lt_range' 0 l.length 1 (by decide); rwa [← zipIdx_map_snd, pairwise_map] at this
theorem rows_sorted : (X.rows o ch).Pairwise Rw.lt := by
  refine pairwise_flatMap.2 ⟨fun B _ => pairwise_flatMap.2 ⟨fun y _ => ?_, (zip_lt _).imp fun h a u b v => ?_⟩, (zip_lt _).imp fun h a u b v => ?_⟩
  · unfold rowsB; split
    · exact pairwise_map.2 (pairwise_lt_range.imp fun h => .inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
    · exact .nil
  · have := rowsB_pl u; have := rowsB_pl v; unfold Rw.lt; omega
  · obtain ⟨_, _, u⟩ := mem_flatMap.1 u; obtain ⟨_, _, v⟩ := mem_flatMap.1 v; have := rowsB_pl u; have := rowsB_pl v; unfold Rw.lt; omega
theorem sorted_ext {a b : List (Rw W)} (u : a.Pairwise Rw.lt) (v : b.Pairwise Rw.lt) (e : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  have nd : ∀ {a : List (Rw W)}, a.Pairwise Rw.lt → a.Nodup := fun u => u.imp fun h e => by subst e; unfold Rw.lt at h; omega
  Perm.eq_of_pairwise (le := Rw.lt) (fun _ _ _ _ h g => by unfold Rw.lt at h g; omega) u v ((perm_ext_iff_of_nodup (nd u) (nd v)).2 e)
theorem rows_take (b) : X.rows o (ch.take b) = (X.rows o ch).filter (·.t < b) :=
  sorted_ext rows_sorted (rows_sorted.filter _) fun x => by
    simp only [mem_filter, mem_rows, Safe.SeedWalletLaws.At, getElem?_take, decide_eq_true_eq]; by_cases h : x.t < b <;> simp [h]
variable (o X ch) in
/-- the rows of blocks a to b - 1 -/
def span (a b : Nat) : List (Rw W) := (X.rows o ch).filter fun x => a ≤ x.t && x.t < b
theorem rows_span {a b} (h : a ≤ b) : X.rows o (ch.take b) = X.rows o (ch.take a) ++ X.span o ch a b :=
  sorted_ext rows_sorted (pairwise_append.2 ⟨rows_sorted, rows_sorted.filter _, fun x u y v => by
    simp only [rows_take, span, mem_filter, Bool.and_eq_true, decide_eq_true_eq] at u v; unfold Rw.lt; omega⟩) fun x => by
    simp only [rows_take, span, mem_append, mem_filter, Bool.and_eq_true, decide_eq_true_eq, ← and_or_left]; exact and_congr_right fun _ => by omega
local notation "REC" => Rec o P Hs X au vr
theorem Rec_span {a b} (h : a ≤ b) : REC (ch.take b) = RUN (REC (ch.take a)) (X.span o ch a b) := by rw [Rec, rows_span h, run_append]; rfl
theorem cut_run {b} (g : ∀ ρ ∈ l, b ≤ ρ.t) : cutTo b (RUN s l) = cutTo b s := by
  obtain ⟨e, a, h⟩ := run_ext (o := o) (P := P) (Hs := Hs) (X := X) (au := au) (vr := vr) (s := s) (l := l)
  rw [a, cutTo, filter_append, filter_eq_nil_iff (l := e) |>.2 fun x m => by obtain ⟨y, u, v⟩ := h x m; have := g y u; simp; omega, append_nil]; rfl
theorem run_lt {b} (h : ∀ e ∈ s, e.t < b) (g : ∀ ρ ∈ l, ρ.t < b) : ∀ e ∈ RUN s l, e.t < b := by
  obtain ⟨e, a, u⟩ := run_ext (o := o) (P := P) (Hs := Hs) (X := X) (au := au) (vr := vr) (s := s) (l := l)
  rw [a]; exact forall_mem_append.2 ⟨h, fun x m => let ⟨y, p, q⟩ := u x m; q ▸ g y p⟩
theorem cut_self {b} (h : ∀ e ∈ s, e.t < b) : cutTo b s = s := filter_eq_self.2 fun e m => decide_eq_true (h e m)
theorem Rec_lt {b} : ∀ e ∈ REC (ch.take b), e.t < b := run_lt nofun fun ρ m => by rw [rows_take] at m; simpa using (mem_filter.1 m).2
/-- Rec of a prefix is a prefix, and is what lies below b -/
theorem Rec_prefix (b) : REC (ch.take b) <+: REC ch ∧ cutTo b (REC ch) = REC (ch.take b) := by
  have e : REC ch = RUN (REC (ch.take b)) (X.span o ch b (b + ch.length)) := by rw [← Rec_span (Nat.le_add_right ..), take_of_length_le (by omega)]
  refine ⟨by rw [e]; exact run_pre, ?_⟩
  rw [e, cut_run fun ρ m => by have := (mem_filter.1 m).2; simp at this; omega, cut_self Rec_lt]
/-- Accept's shape has cuts (the tags of a row are tg by definition) -/
theorem shape_long (L : Safe.SeedWalletLaws.Law o P X) {c m} (h : X.shape o c m = true) : X.long o c m = true := by
  simp only [shape, L.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  simp only [long, h.1, h.2, Option.any_some, L.flag, Bool.true_and, decide_eq_true_eq]; simp [sizes]
end Ver
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.Ver.run_trips
#print axioms LedgerRules.ChainCircuits.SeedWallet.Ver.Rec_prefix
