import ShortCollisions.MerkleDamgard.Typical

/-!
# Two roots for each accident

An accident is a new edge whose head is the head of an earlier edge. There are about `S + (S T)² / N` of them. Two edges *merge* if
they have the same head, and there are at most two merging edges for each accident. Each merging edge is the first one below at most
one root, and every other root is the top of a tree.

The paper calls a root good if its whole component is free of accidents. Here we look only below it.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype

variable {V Block I : Type} {H : V × Block → V} {G : V × Block → Prop}

/-- The edge `x` shares its head with another edge. -/
def SharesHead (H : V × Block → V) (G : V × Block → Prop) (x : V × Block) : Prop := G x ∧ ∃ y, G y ∧ y ≠ x ∧ H y = H x

/-- Without merges, there is only one way back from a vertex to a root. -/
theorem walk_back_unique {u u' : V} (root : IsRoot H G u) (root' : IsRoot H G u') {m m' : List Block}
    (walk : IsWalk H (fun x => G x ∧ ¬SharesHead H G x) u m) (walk' : IsWalk H G u' m') (hash : mdHash H u m = mdHash H u' m') :
    u = u' ∧ m = m' := by
  induction m using List.reverseRecOn generalizing m' with
  | nil =>
    induction m' using List.reverseRecOn with
    | nil => exact ⟨hash, rfl⟩
    | append_singleton m' b' => exact (root _ (isWalk_append.1 walk').2.1 (by simpa using hash.symm)).elim
  | append_singleton m b ih =>
    obtain ⟨start, ⟨last, alone⟩, -⟩ := isWalk_append.1 walk
    induction m' using List.reverseRecOn with
    | nil => exact (root' _ last (by simpa using hash)).elim
    | append_singleton m' b' =>
      obtain ⟨walk', last', -⟩ := isWalk_append.1 walk'
      obtain ⟨tail, rfl⟩ := Prod.mk.inj (not_not.1 fun ne => alone ⟨last, _, last', ne, by simpa using hash.symm⟩)
      exact (ih start walk' tail.symm).imp_right fun e => by rw [e]

variable [Fintype V] [Fintype Block]

/-- **Each merging edge spoils at most one root.** -/
theorem hasTrees_of_few_merges (B : ℕ) {n : ℝ} (few : count (SharesHead H G) ≤ n) : HasTrees H G B (IsRoot H G) 1 n := by
  let plain (x : V × Block) : Prop := G x ∧ ¬SharesHead H G x
  let above (x : V × Block) (u : V) : Prop := IsRoot H G u ∧ ∃ m, IsWalk H plain u m ∧ mdHash H u m = x.1
  let good (u : V) : Prop := IsRoot H G u ∧ ¬∃ x, SharesHead H G x ∧ above x u
  -- A root is good if it is above no merging edge. Then no walk from it meets one.
  have stays {u} (h : good u) {m} (walk : IsWalk H G u m) : IsWalk H plain u m := by
    induction m using List.reverseRecOn with
    | nil => trivial
    | append_singleton m b ih =>
      obtain ⟨walk, last, -⟩ := isWalk_append.1 walk
      exact isWalk_append.2 ⟨ih walk, ⟨last, fun merges => h.2 ⟨_, merges, h.1, m, ih walk, rfl⟩⟩, trivial⟩
  refine ⟨good, fun u h m m' _ _ walk walk' hash => (walk_back_unique h.1 h.1 (stays h walk) walk' hash).2,
    fun v => count_le_one ?_, le_trans ?_ few⟩
  · -- The trees of good roots are disjoint.
    rintro u u' ⟨h, m, -, walk, rfl⟩ ⟨h', m', -, walk', hash⟩
    exact (walk_back_unique h.1 h'.1 (stays h walk) walk' hash.symm).1
  · -- Only one root is above any given edge.
    refine (count_le_mul (r := above) (fun u h => not_not.1 fun none => h.2 ⟨h.1, none⟩) fun x _ => count_le_one ?_).trans
      (mul_one _).le
    rintro u u' ⟨root, m, walk, hash⟩ ⟨root', m', walk', hash'⟩
    exact (walk_back_unique root root' walk (walk'.mono fun _ h => h.1) (hash.trans hash'.symm)).1

variable [Nonempty V] (E : Exploration (randomFunction (V × Block) V) I)

/-- `v` was an answer before position `i`. -/
def AnsweredBefore (H : V × Block → V) (i : I) (v : V) : Prop := ∃ j, E.rank j < E.rank i ∧ v = E.answer H j

/-- There are at most two merging edges for each accident. -/
theorem count_merges_le [Fintype I] (H : V × Block → V) :
    count (SharesHead H (E.Reveals H)) ≤ (count fun i => E.New H i ∧ AnsweredBefore E H i (E.answer H i)) * 2 := by
  have first {x} (h : E.Reveals H x) : ∃ i, E.New H i ∧ x = E.query H i := by
    obtain ⟨i, same⟩ := h
    obtain ⟨j, -, new, same'⟩ := E.exists_new H i
    exact ⟨j, new, (Model.sameEdge_function _ _ _).1 (same'.trans same)⟩
  have ordered {i j} (e : E.answer H i = E.answer H j) (hi : ¬AnsweredBefore E H i (E.answer H i)) (ne : i ≠ j) :
      AnsweredBefore E H j (E.answer H j) :=
    ⟨i, lt_of_le_of_ne (not_lt.1 fun lt => hi ⟨j, lt, e⟩) (E.rank_injective.ne ne), e.symm⟩
  -- A merging edge is an accident, or is the first edge into the head of one.
  refine count_le_mul (r := fun i x => x = E.query H i ∨
    ∃ j, x = E.query H j ∧ E.answer H j = E.answer H i ∧ ¬AnsweredBefore E H j (E.answer H j)) ?_ fun i _ => ?_
  · rintro x ⟨hx, y, hy, ne, head⟩
    obtain ⟨i, new, rfl⟩ := first hx
    obtain ⟨j, new', rfl⟩ := first hy
    by_cases accident : AnsweredBefore E H i (E.answer H i)
    · exact ⟨i, ⟨new, accident⟩, .inl rfl⟩
    · exact ⟨j, ⟨new', ordered head.symm accident fun e => ne (by rw [e])⟩, .inr ⟨i, rfl, head.symm, accident⟩⟩
  · refine (count_le_add fun _ h => h).trans ((add_le_add (count_eq _).le (count_le_one ?_)).trans (by norm_num))
    rintro _ _ ⟨j, rfl, e, hj⟩ ⟨k, rfl, e', hk⟩
    rw [not_not.1 (mt (ordered (e.trans e'.symm) hj) hk)]

/-- **All but about `(S T)² / N + S log N` roots are good.** -/
theorem typically_trees (S T B : ℕ) :
    Typically V Block S T fun H G => HasTrees H G B (IsRoot H G) 1 (8 * ((S * T) ^ 2 / card V + S * log (card V))) := by
  intro α runs
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  let E := offlineQueries runs T
  -- Bet that each new answer is one of the at most `S T` earlier ones.
  have accidents := E.hits (by simp) (target := AnsweredBefore E) (p := card (Fin S × Fin T) / card V)
    (fun H H' i same => funext fun v => propext (exists_congr fun j => and_congr_right fun lt => by rw [same.answer_eq lt]))
    fun H i => (pr_unif_eq_count _).le.trans
      (div_le_div_of_nonneg_right (count_le_card_of_surj (E.answer H) fun _ h => h.imp fun _ => And.right) pos.le)
  refine (Law.pr_mono _ fun H ⟨_, bad⟩ => not_lt.1 fun few => bad ?_).trans ((accidents.pr_le (4 * S * log (card V))).trans ?_)
  · rw [← exp_log (pow_pos (inv_pos.2 pos) _), log_pow, log_inv]
    simp
  · rw [← reveals_eq_edges]
    refine hasTrees_of_few_merges B ((count_merges_le E H).trans ?_)
    simp only [card_prod, card_fin, Nat.cast_mul] at few
    linear_combination 2 * few

end ShortCollisions.MD
