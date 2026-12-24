import OneKey.OnePermutation.Forest

/-!
# Weights bound the paths that cause a bias

We apply the path lemma with the finished computation paths deleted. A path that remains is a directed walk in the forest,
and it meets each finished computation path in at most one edge. So the height function that rises by 1 along each of its
edges is tame, and its length is at most the weight of its tree.
-/

noncomputable section
namespace OneKey.OnePermutation.State
open Equiv Finset Rounds

variable {r A : ℕ} {X V L : Type} [Fintype X] [DecidableEq X] [DecidableEq L] {c : Rounds r X V} {E : Finset (X × X)}
  (S : State c E L A)

/-- `p` is the computation path of a finished cipher query. -/
def Finished (p : ℕ → X) : Prop := IsPath (layers c.link S.known) 0 r p ∧ (p 0, p r) ∈ E \ S.todo

/-- The present forest. -/
abbrev graph : Multigraph (X × X ⊕ X × X) V := c.graph S.known S.todo

/-- `e` and `e'` are consecutive entries of a finished computation path. -/
def Aligned (e e' : X × X ⊕ X × X) : Prop := ∃ p s, S.Finished p ∧ s + 1 < r ∧ e = c.edge p s ∧ e' = c.edge p (s + 1)

/-- Along a directed walk without aligned edges, a tame height function can rise at every step. -/
theorem exists_tame {g : ℕ → X × X ⊕ X × X} {i j : ℕ} (walk : S.graph.IsWalk i j g)
    (turns : ∀ t, i ≤ t → t + 1 < j → ¬S.Aligned (g t) (g (t + 1))) :
    ∃ φ, c.Tame S.known E φ ∧ ∀ t ∈ Ico i j, S.graph.rise φ (g t) = 1 := by
  classical
  obtain ⟨φ, hφ⟩ := S.forest.graph fun e => if ∃ m, (i ≤ m ∧ m < j) ∧ g m = e then 1 else 0
  have step (e) (he : S.graph.Has e) : 0 ≤ S.graph.rise φ e ∧ S.graph.rise φ e ≤ 1 := by
    rw [hφ e he]
    split_ifs <;> omega
  refine ⟨φ, ⟨fun e => step (.inl e), fun e he => ?_⟩, fun t ht =>
    (hφ _ (walk.mem t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2)).trans (ite_eq_left ⟨t, mem_Ico.1 ht, rfl⟩)⟩
  by_cases todo : e ∈ S.todo
  · have back : S.graph.rise φ (.inr e) = -c.rise φ e := (neg_sub _ _).symm
    have := step (.inr e) todo
    omega
  have finished : e ∈ E \ S.todo := mem_sdiff.2 ⟨he, todo⟩
  obtain ⟨p, path, rfl⟩ := S.computed e finished
  have walk' : S.graph.IsWalk 0 r (c.edge p) := ⟨fun t a b => mem_linked.1 (path t a b), fun _ _ => tail_edge_succ p⟩
  have once : #{s ∈ Ico 0 r | ∃ m, (i ≤ m ∧ m < j) ∧ g m = c.edge p s} ≤ 1 := card_le_one.2 fun s hs t ht => by
    by_contra ne
    wlog lt : s < t generalizing s t
    · exact this t ht s hs (Ne.symm ne) (by omega)
    obtain ⟨-, m, hm, first⟩ := mem_filter.1 hs
    obtain ⟨ht, n, hn, again⟩ := mem_filter.1 ht
    obtain ⟨more, next⟩ := S.forest.graph.next_eq walk walk' hm hn s.zero_le lt (mem_Ico.1 ht).2 first again
    exact turns m hm.1 more ⟨p, s, ⟨path, finished⟩, lt_of_le_of_lt lt (mem_Ico.1 ht).2, first, next⟩
  have total : c.rise φ (p 0, p r) = ∑ s ∈ Ico 0 r, S.graph.rise φ (c.edge p s) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero c.pos.ne'
    rw [walk'.total_rise φ r.zero_le, edge, show c.link r = 1 from c.link_last]
    rfl
  rw [total, sum_congr rfl fun s hs => hφ _ (walk'.mem s s.zero_le (mem_Ico.1 hs).2), sum_boole]
  omega

/-- A directed walk without aligned edges is no longer than its tree is heavy. -/
theorem length_le_weight {g : ℕ → X × X ⊕ X × X} {i j t : ℕ} (walk : S.graph.IsWalk i j g)
    (turns : ∀ t, i ≤ t → t + 1 < j → ¬S.Aligned (g t) (g (t + 1))) (hi : i ≤ t) (hj : t < j) :
    j - i ≤ S.weight (S.tree (S.graph.tail (g t))) := by
  obtain ⟨φ, tame, rises⟩ := S.exists_tame walk turns
  have inside : ∀ e, S.graph.Has e → S.tree (S.graph.head e) = S.tree (S.graph.tail e) := by
    rintro (e | e) he
    exacts [S.inside e (mem_union_left _ he), (S.inside e (mem_union_right _ (S.todo_subset he))).symm]
  have same (t : ℕ) (hi : i ≤ t) (hj : t < j) : S.tree (S.graph.tail (g t)) = S.tree (S.graph.tail (g i)) := by
    induction t, hi using Nat.le_induction with
    | base => rfl
    | succ t hi ih => rw [walk.meet t hi hj, inside _ (walk.mem t hi (by omega)), ih (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show j ≠ 0 by omega)
  have le : i ≤ j := by omega
  have bound := S.balanced φ tame _ _ ((inside _ (walk.mem j le j.lt_succ_self)).trans (same j le j.lt_succ_self)).symm
  rw [← walk.total_rise φ le, sum_congr rfl rises, sum_const, Nat.card_Ico, nsmul_one, Nat.cast_le] at bound
  rwa [same t hi hj]

open Classical in
/-- The values that the finished computation paths take before round `t`. -/
def taken (t : ℕ) : Finset X := {v | ∃ p, S.Finished p ∧ p t = v}

/-- The known ways through round `t`, off the finished computation paths. -/
def spare (t : ℕ) : Finset (X × X) := {e ∈ layers c.link S.known t | e.1 ∉ S.taken t}

variable {S} {i j t a b : ℕ} {p : ℕ → X} {u : X} {e : X × X}

theorem mem_taken : u ∈ S.taken t ↔ ∃ p, S.Finished p ∧ p t = u := by simp [taken]

theorem isWalk_of_spare (path : IsPath S.spare i j p) (le : j ≤ r) : S.graph.IsWalk i j (c.edge p) :=
  ⟨fun t hi hj => mem_linked.1 (mem_filter.1 (path t hi hj)).1, fun _ _ hj => tail_edge_succ p (hj.trans_le le)⟩

/-- Two consecutive entries of a computation path are linked only in their own round, since the round keys are distinct. -/
theorem not_aligned_of_spare (path : IsPath S.spare i j p) (le : j ≤ r) (hi : i ≤ t) (hj : t + 1 < j) :
    ¬S.Aligned (c.edge p t) (c.edge p (t + 1)) := by
  rintro ⟨p', s, finished, hs, first, next⟩
  simp only [edge, Sum.inl.injEq, Prod.mk.injEq] at first next
  obtain rfl : s = t := c.distinct s t ((c.link t).symm (p (t + 1))) hs (by omega) (by
    rw [apply_symm_apply, first.2, apply_symm_apply, next.1])
  exact (mem_filter.1 (path s hi (by omega))).2 (mem_taken.2 ⟨p', finished, first.1.symm⟩)

theorem le_weight_of_mem_starts (h : u ∈ starts S.spare i j) (lt : i < j) (le : j ≤ r) :
    j - i ≤ S.weight (S.treeOf u) := by
  obtain ⟨p, path, rfl⟩ := mem_starts.1 h
  exact S.length_le_weight (isWalk_of_spare path le) (fun _ => not_aligned_of_spare path le) le_rfl lt

/-- A path into a ciphertext, the cipher query and a path out of its plaintext make one long walk. -/
theorem le_weight_of_query (he : e ∈ S.todo) (hx : e.1 ∈ starts S.spare 0 a) (hy : e.2 ∈ ends S.spare b r) (ha : a ≤ r)
    (hb : b ≤ r) : a + (r + 1) - b ≤ S.weight (S.treeOf e.1) := by
  obtain ⟨p, after, first⟩ := mem_starts.1 hx
  obtain ⟨p', before, last⟩ := mem_ends.1 hy
  obtain ⟨g, early, middle, late⟩ : ∃ g : ℕ → X × X ⊕ X × X,
      (∀ t < r, g t = c.edge p' t) ∧ g r = .inr e ∧ ∀ t, g (r + 1 + t) = c.edge p t :=
    ⟨fun t => if t < r then c.edge p' t else if t = r then .inr e else c.edge p (t - (r + 1)),
      fun t ht => ite_eq_left ht, by simp,
      fun t => by simp only [ite_eq_right (show ¬r + 1 + t < r by omega), ite_eq_right (show r + 1 + t ≠ r by omega),
        Nat.add_sub_cancel_left]⟩
  have mem (t : ℕ) (hi : b ≤ t) (hj : t < a + (r + 1)) : S.graph.Has (g t) := by
    obtain lt | rfl | gt := lt_trichotomy t r
    · exact early t lt ▸ (isWalk_of_spare before le_rfl).mem t hi lt
    · exact middle ▸ he
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ t from gt)
      exact late t ▸ (isWalk_of_spare after ha).mem t t.zero_le (by omega)
  have turns (t : ℕ) (hi : b ≤ t) (hj : t + 1 < a + (r + 1)) :
      S.graph.tail (g (t + 1)) = S.graph.head (g t) ∧ ¬S.Aligned (g t) (g (t + 1)) := by
    obtain lt | rfl | rfl | gt : t + 1 < r ∨ r = t + 1 ∨ t = r ∨ r + 1 ≤ t := by omega
    · rw [early _ lt, early t (by omega)]
      exact ⟨tail_edge_succ p' lt, not_aligned_of_spare before le_rfl hi lt⟩
    · rw [middle, early t t.lt_succ_self, edge, show c.link t = 1 from c.link_last, last]
      exact ⟨rfl, by simp [Aligned, edge]⟩
    · rw [middle, show g (t + 1) = _ from late 0, edge, first]
      exact ⟨rfl, by simp [Aligned, edge]⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le gt
      rw [add_assoc (r + 1), late, late]
      exact ⟨tail_edge_succ p (by omega), not_aligned_of_spare after ha t.zero_le (by omega)⟩
  have bound := S.length_le_weight ⟨mem, fun t a b => (turns t a b).1⟩ (fun t a b => (turns t a b).2) hb (by omega)
  rw [middle] at bound
  exact bound.trans_eq (congrArg S.weight (S.inside e (mem_union_right _ (S.todo_subset he))))

theorem weight_pos (he : e ∈ S.todo) : 0 < S.weight (S.treeOf e.1) := by
  have := le_weight_of_query he (a := 0) (mem_starts.2 ⟨fun _ => e.1, fun _ _ h => by omega, rfl⟩)
    mem_ends_self r.zero_le le_rfl
  omega

theorem notMem_taken (he : e ∈ S.todo) : e.1 ∉ S.taken 0 ∧ e.2 ∉ S.taken r := by
  simp only [mem_taken, ← not_or, ← exists_or, ← and_or_left]
  rintro ⟨p, ⟨-, finished⟩, meets⟩
  have both := S.queries _ (mem_sdiff.1 finished).1 e (S.todo_subset he)
  obtain rfl : (p 0, p r) = e := Prod.ext (meets.elim id both.2) (meets.elim both.1 id)
  exact (mem_sdiff.1 finished).2 he

variable (S) in
theorem deleted : Deleted (layers c.link S.known) S.spare S.taken r #(E \ S.todo) where
  whole t _ := isPartialPerm_layers S.partialPerm t
  rest t _ := (isPartialPerm_layers S.partialPerm t).mono (filter_subset _ _)
  half t _ := by
    have := S.room
    rw [layers, card_linked]
    omega
  card t ht := by
    have meet {p p'} (h : S.Finished p) (h' : S.Finished p') : p t = p' t ↔ p 0 = p' 0 :=
      h.1.eq_iff (fun t _ _ => isPartialPerm_layers S.partialPerm t) h'.1 t.zero_le ht
    choose p path joins using S.computed
    have finished (e he) : S.Finished (p e he) := ⟨path e he, (joins e he).symm ▸ he⟩
    refine (card_bij (fun e he => p e he t) (fun e he => mem_taken.2 ⟨_, finished e he, rfl⟩) (fun e he e' he' eq => ?_)
      fun v hv => ?_).symm
    · have first := (meet (finished e he) (finished e' he')).1 eq
      exact (joins e he).symm.trans (Eq.trans (Prod.ext first
        ((S.queries _ (mem_sdiff.1 (finished e he).2).1 _ (mem_sdiff.1 (finished e' he').2).1).1 first)) (joins e' he'))
    · obtain ⟨p', h', rfl⟩ := mem_taken.1 hv
      exact ⟨_, h'.2, (meet (finished _ _) h').2 (congrArg Prod.fst (joins _ h'.2))⟩
  closed t ht u hu := by
    obtain ⟨p, finished, rfl⟩ := mem_taken.1 hu
    exact ⟨_, mem_taken.2 ⟨p, finished, rfl⟩, finished.1 t t.zero_le ht⟩
  other _ _ _ mem off := mem_filter.2 ⟨mem, off⟩

end OneKey.OnePermutation.State
