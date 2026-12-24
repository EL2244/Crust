import ShortCollisions.Deletion.Accepted

/-!
# What is left is narrow

We delete the accidents at old vertices and the saturated edges. Above an old vertex there is then a single line of old vertices.
Above any other vertex, a path either follows a stem or uses one of the at most `h` living edges that hang on the vertex.
-/

noncomputable section
namespace ShortCollisions.Deletion.Setting
open MD Fintype

variable {V Block α : Type} {S T : ℕ} (s : Setting V Block α S T) (W : Scale) (H : V × Block → V)

/-- An old run has met `v` before the answer at `p`. -/
def SeenOld (p : Pos S T) (v : V) : Prop := ∃ b, appears b ≤ rank p ∧ b.1.1 < s.old ∧ s.vertex H b = v

/-- An accident at an old vertex. These edges are the paper's `X₁`. -/
def OldAccident (p : Pos S T) : Prop := s.First H p ∧ s.SeenOld H p (s.head H p)

/-- The paper's set `X`: the accidents at old vertices, and the edges that the greedy rule saturates. -/
def Deleted (x : V × Block) : Prop := ∃ p, (s.OldAccident H p ∨ 1 ≤ W.load (s.Accepted W H) p) ∧ x = s.edge H p

/-- The offline edges that are not deleted. -/
def Kept (x : V × Block) : Prop := edges s.runs T H x ∧ ¬s.Deleted W H x

section
variable {s W H} {x x' : V × Block}

theorem Kept.position (kept : s.Kept W H x) :
    ∃ p, s.edge H p = x ∧ s.First H p ∧ ¬s.SeenOld H p (s.head H p) ∧ W.load (s.Accepted W H) p < 1 := by
  obtain ⟨p, first, rfl⟩ := exists_first kept.1
  exact ⟨p, rfl, first, fun seen => kept.2 ⟨p, .inl ⟨first, seen⟩, rfl⟩, not_le.1 fun full => kept.2 ⟨p, .inr full, rfl⟩⟩

theorem run_old {p : Pos S T} (unseen : ¬s.SeenOld H p (s.head H p)) (old : s.Old H (s.head H p)) : p.1 < s.old := by
  by_contra recent
  obtain ⟨ρ, early, _, ⟨t, lt, rfl⟩, meets⟩ := old
  have before : rank (ρ, ⟨t, lt⟩) < rank p := rank_lt_iff.2 (.inl (early.trans_le (Nat.not_lt.1 recent)))
  rcases meets with e | e
  exacts [unseen ⟨((ρ, ⟨t, lt⟩), false), before.le, early, e⟩, unseen ⟨((ρ, ⟨t, lt⟩), true), before, early, e⟩]

/-- A kept edge with an old head has an old tail. -/
theorem Kept.tail_old (kept : s.Kept W H x) (old : s.Old H (H x)) : s.Old H x.1 := by
  obtain ⟨p, rfl, -, unseen, -⟩ := kept.position
  exact ⟨p.1, run_old unseen old, _, asks_self p, .inl rfl⟩

/-- An old vertex is the head of at most one kept edge. -/
theorem Kept.eq_of_old (kept : s.Kept W H x) (kept' : s.Kept W H x') (old : s.Old H (H x)) (meet : H x = H x') : x = x' := by
  obtain ⟨p, rfl, -, unseen, -⟩ := kept.position
  obtain ⟨p', rfl, -, unseen', -⟩ := kept'.position
  have old' : s.Old H (H (s.edge H p')) := meet ▸ old
  rw [rank_injective (le_antisymm (Nat.not_lt.1 fun lt : rank p' < rank p => unseen ⟨(p', true), lt, run_old unseen' old', meet.symm⟩)
    (Nat.not_lt.1 fun lt : rank p < rank p' => unseen' ⟨(p, true), lt, run_old unseen old, meet⟩))]

variable [Fintype V] [Fintype Block]

/-- **If the budget is never used up, the edges that are kept form a narrow graph.** -/
theorem narrow_kept (left : W.total (s.Accepted W H) < W.budget) : Narrow H (s.Kept W H) s.depth W.h := by
  intro v
  by_cases root : IsRoot H (s.Kept W H) v
  · exact ⟨fun _ => False, by simp, fun x hx => (root x hx.1 (root.eq_of_reaches hx.2.1)).elim⟩
  obtain ⟨b, appeared, rfl⟩ : ∃ b, appears b ≤ S * T ∧ s.vertex H b = v := by
    by_contra none
    refine root fun x kept e => ?_
    obtain ⟨p, rfl, -⟩ := kept.position
    exact none ⟨(p, true), rank_lt p, e⟩
  let alive := s.Alive W H (S * T)
  -- An edge that lands on a stem is part of it or merges into it.
  have arrives {x b'} (kept : s.Kept W H x) (recent : ¬s.Old H (H x)) (stem : s.Stem H b' (H x)) :
      s.Parent H b' x ∨ ∃ d, alive d ∧ s.Merges H d b' ∧ x = s.edge H d := by
    obtain ⟨d, rfl, first, -, room⟩ := kept.position
    have fits : W.Fits (s.Accepted W H) {d} := ⟨left, by simpa using room⟩
    exact or_iff_not_imp_left.2 fun other =>
      ⟨d, ⟨rank_lt d, fits.mono (fun _ h => h.1) subset_rfl⟩, ⟨⟨first, recent⟩, stem, other⟩, rfl⟩
  -- So every ancestor is old or lies on a stem that the search reaches.
  have search (m : List Block) (u : V) (short : m.length ≤ s.depth) (walk : IsWalk H (s.Kept W H) u m)
      (meet : mdHash H u m = s.vertex H b) (recent : ¬s.Old H u) :
      ∃ b', Node (s.Merges H) alive b b' ∧ Reaches H (s.Parent H b') m.length u (s.vertex H b') := by
    induction m generalizing u with
    | nil => exact ⟨b, .refl, [], le_rfl, trivial, meet⟩
    | cons c m ih =>
      have recent' : ¬s.Old H (H (u, c)) := mt (Kept.tail_old walk.1) recent
      obtain ⟨b', node, reaches⟩ := ih _ (Nat.le_of_succ_le short) walk.2 meet recent'
      obtain parent | ⟨d, hd, merges, e⟩ := arrives walk.1 recent' (reaches.of_le (Nat.le_of_succ_le short))
      · exact ⟨b', node, ((Reaches.edge parent).trans reaches).of_le (by rw [List.length_cons]; omega)⟩
      · exact ⟨(d, false), node.step hd merges, [], Nat.zero_le _, trivial, congrArg Prod.fst e⟩
  -- Set aside the living edges that the search finds. Any other edge into an ancestor has an old head or is a parent edge.
  refine ⟨fun x => ∃ d, (alive d ∧ Hangs (s.Merges H) alive b d) ∧ x = s.edge H d,
    (count_le_of_surj (s.edge H) fun _ h => h).trans (count_alive appeared), ?_⟩
  rintro x ⟨kept, ⟨m, short, walk, ends⟩, plain⟩ x' ⟨kept', -, plain'⟩ meet
  by_cases old : s.Old H (H x)
  · exact kept.eq_of_old kept' old meet
  obtain ⟨b', node, reaches⟩ := search m _ short walk ends old
  have stem : s.Stem H b' (H x) := reaches.of_le short
  exact parent_unbranched
    ((arrives kept old stem).resolve_right fun ⟨d, hd, merges, e⟩ => plain ⟨d, ⟨hd, b', node, merges⟩, e⟩)
    ((arrives kept' (meet ▸ old) (meet ▸ stem)).resolve_right fun ⟨d, hd, merges, e⟩ => plain' ⟨d, ⟨hd, b', node, merges⟩, e⟩) meet

theorem count_deleted : count (s.Deleted W H) ≤ count (s.OldAccident H) + W.h * W.total (s.Accepted W H) :=
  (count_le_of_surj (s.edge H) fun _ h => h).trans
    ((count_le_add fun _ h => h).trans (add_le_add le_rfl (W.count_saturated fun _ h => (Accepted.present h).2)))

end

/-- The old runs have few vertices, so there are few accidents at them. -/
theorem few_oldAccidents [Fintype V] [Nonempty V] [Finite Block] (z : ℝ) :
    Usually z 1 fun H => count (s.OldAccident H) ≤ 8 * s.old * (S * T ^ 2 / card V) + z := by
  have predictable : (offlineQueries s.runs T).Predictable s.SeenOld := fun H H' p (past : s.Until H H' (rank p)) => by
    ext v
    refine exists_congr fun b => and_congr_right fun le => ?_
    obtain ⟨p', _ | _⟩ := b
    · simp only [vertex, Bool.false_eq_true, ite_false, past.edge_eq (p := p') le]
    · simp only [vertex, ite_true, past.head_eq (p := p') le]
  have few (H p) : count (s.SeenOld H p) ≤ s.old * (2 * T) := by
    refine (count_le_mul (q := fun _ : Fin s.old => True) (k := 2 * T)
      (r := fun i v => ∃ lt : (i : ℕ) < S, Visits s.runs T H ⟨i, lt⟩ v) ?_ fun i _ => ?_).trans (by simp)
    · rintro _ ⟨b, -, old, rfl⟩
      exact ⟨⟨b.1.1, old⟩, trivial, b.1.1.2, Stem.visits (b := b) (Reaches.refl _ _)⟩
    · by_cases lt : (i : ℕ) < S
      · exact (count_mono fun _ h => h.2).trans (s.count_visits H ⟨i, lt⟩)
      · rw [count_eq_zero fun _ h => lt h.1]; positivity
  refine (usually_le ((offlineQueries s.runs T).hits (by simp) predictable (p := s.old * (2 * T) / card V) fun H p =>
    (pr_unif_eq_count _).le.trans (div_le_div_of_nonneg_right (few H p) (Nat.cast_nonneg _))) z).mono fun H bets => ?_
  refine (count_mono fun p (h : s.OldAccident H p) => ⟨new_iff_first.2 h.1, h.2⟩).trans
    ((sub_le_iff_le_add.1 bets).trans (le_of_eq ?_))
  simp only [card_prod, card_fin, Nat.cast_mul]
  ring

end ShortCollisions.Deletion.Setting
