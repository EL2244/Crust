import ConstantNoise.Failure.Ranks

/-!
# When the message is not a candidate

Take away the leading blocks: those among the first three places whose true symbols have global rank 1, up to the
first that does not. Suppose that `extra + 3` blocks remain, so that the paper's a is `3 - extra`. If the message is not
a candidate, then the decoder's rule rejects the classes of these blocks, in whatever order they are offered.
Moreover, unless there were three leading blocks, a wrong symbol reaches the levels of all the remaining true symbols.

We use the actual ranks here, so the paper's lemma that the rule is monotone is not needed.
-/

namespace ConstantNoise.Failure
open Finset

/-- Sort by decreasing key and then by increasing index. -/
theorem exists_order {m : ℕ} (key : Fin m → ℕ) : ∃ order : Fin m → Fin m, order.Bijective ∧ Antitone (key ∘ order) ∧
    ∀ i, Nat.card {h // key (order i) < key h ∨ key h = key (order i) ∧ h ≤ order i} = i.val + 1 := by
  obtain ⟨order, sorted, ties⟩ : ∃ order : Equiv.Perm (Fin m), Antitone (key ∘ order) ∧
      ∀ i j, i < j → key (order i) = key (order j) → order i < order j :=
    ⟨_, (Tuple.eq_sort_iff (f := OrderDual.toDual ∘ key)).1 rfl⟩
  refine ⟨order, order.bijective, sorted, fun i => ?_⟩
  rw [Nat.subtype_card ((Iic i).map order.toEmbedding) (order.surjective.forall.2 fun j => ?_), card_map, Fin.card_Iic]
  have before (i j) (lt : i < j) : key (order j) ≤ key (order i) := sorted lt.le
  rw [mem_map_equiv, order.symm_apply_apply, mem_Iic]
  rcases lt_trichotomy j i with lt | rfl | gt
  · have := before j i lt; have := ties j i lt; omega
  · simp
  · have := before i j gt; have := ties i j gt; omega

/-- The classes are finite and admissible. -/
def Accepted (c : List ℕ) (c₄ c₅ : ℕ) : Prop := (∀ x ∈ c₄ :: c₅ :: c, x < 32) ∧ Admissible c c₄ c₅

instance (c : List ℕ) (c₄ c₅ : ℕ) : Decidable (Accepted c c₄ c₅) := by unfold Accepted Admissible; infer_instance

/-- The rule does not depend on the order of the first entries. -/
theorem Accepted.perm {c c' : List ℕ} {c₄ c₅ : ℕ} (h : Accepted c c₄ c₅) (perm : c'.Perm c) : Accepted c' c₄ c₅ := by
  refine ⟨fun x hx => h.1 x (((perm.cons _).cons _).mem_iff.1 hx), ?_⟩
  have depths := perm.map (max · 1)
  have deepest : (c'.map (max · 1)).foldr max 0 = (c.map (max · 1)).foldr max 0 :=
    depths.foldr_eq' (fun _ _ _ _ _ => by omega) 0
  have admissible := h.2
  simp only [Admissible] at admissible ⊢
  rwa [deepest, (perm.filter _).sum_eq, (depths.append_right _).count_eq, ((depths.append_right _).map _).sum_eq,
    perm.length_eq]

/-- The rank that counts for the fourth and the fifth block. -/
def lastKind (extra : ℕ) : RankKind := if extra = 0 then .deep else .coset

variable (levels : Fin 6 → Symbol → ℕ) (v : Fin 6 → Symbol)

/-- The class of the rank of the true symbol in block `g`. -/
noncomputable def classIn (kind : RankKind) (g : Fin 6) : ℕ := classOf (kind.rank (levels g) (v g))

/-- The blocks are listed by place, and exactly `3 - extra` of them are leading. -/
structure Leading (order : Fin 6 → Fin 6) (extra : ℕ) : Prop where
  le : extra ≤ 3
  injective : order.Injective
  place : ∀ i, place levels (order i) = i.val + 1
  leads : ∀ i : Fin 6, i + extra < 3 → RankKind.global.rank (levels (order i)) (v (order i)) = 1
  stops : ∀ i : Fin 6, i + extra = 3 → 0 < extra → RankKind.global.rank (levels (order i)) (v (order i)) ≠ 1

variable {levels v} {order : Fin 6 → Fin 6} {extra : ℕ}

theorem dropWhile_three {test : Fin 5 → Bool} (le : extra ≤ 3) (pass : ∀ i : Fin 5, i + extra < 3 → test i = true)
    (fail : ∀ i : Fin 5, i + extra = 3 → 0 < extra → test i = false) :
    [0, 1, 2].dropWhile test = [0, 1, 2].drop (3 - extra) := by
  interval_cases extra
  · simp [pass 0 (by decide), pass 1 (by decide), pass 2 (by decide)]
  · simp [pass 0 (by decide), pass 1 (by decide), fail 2 rfl]
  · simp [pass 0 (by decide), fail 1 rfl]
  · simp [fail 0 rfl]

theorem getD_eq_one {o : Option ℕ} : o.getD (2 ^ 17) = 1 ↔ o = some 1 := by cases o <;> simp

theorem eq_some_of_classOf_lt {o : Option ℕ} (h : classOf (o.getD (2 ^ 17)) < 32) : o = some (o.getD (2 ^ 17)) := by
  cases o with
  | none => exact absurd h (by decide +kernel)
  | some t => rfl

/-- The definition of a candidate, for five places that begin with the leading ones. -/
theorem Leading.isCandidate_of_places (h : Leading levels v order extra) (chosen : Fin 5 → Fin 6)
    (distinct : (List.ofFn chosen).Nodup) (increasing : chosen 0 < chosen 1 ∧ chosen 1 < chosen 2)
    (begins : ∀ i : Fin 5, i + extra < 3 → (chosen i).val = i)
    (accepted : Accepted (([0, 1, 2].drop (3 - extra)).map fun i => classIn levels v .global (order (chosen i)))
      (classIn levels v (lastKind extra) (order (chosen 3))) (classIn levels v (lastKind extra) (order (chosen 4)))) :
    IsCandidate levels v := by
  refine ⟨fun i => order (chosen i), h.injective.comp (List.nodup_ofFn.1 distinct), ?_, ?_, ?_⟩
  · rw [h.place, h.place]; omega
  · rw [h.place, h.place]; omega
  intro rest rank
  have hrest : rest = [0, 1, 2].drop (3 - extra) := by
    refine dropWhile_three h.le (fun i hi => decide_eq_true ?_) fun i hi some => decide_eq_false ?_
    · exact ⟨by rw [h.place, begins i hi], getD_eq_one.1 (h.leads _ (by rwa [begins i hi]))⟩
    · rw [h.place]
      exact fun ⟨same, first⟩ => h.stops (chosen i) (by omega) some (getD_eq_one.2 first)
  have empty : rest = [] ↔ extra = 0 := by have := h.le; simp [hrest]; omega
  let t (i) := (rank i (levels (order (chosen i))) (v (order (chosen i)))).getD (2 ^ 17)
  have classes (i) : classOf (t i) = classIn levels v (if i < 3 then .global else lastKind extra) (order (chosen i)) := by
    simp only [t, rank, empty, lastKind, classIn]
    split_ifs <;> rw [RankKind.rank]
  have inRest : ∀ extra ≤ 3, ∀ i : Fin 5, i ∈ [0, 1, 2].drop (3 - extra) ↔ i < 3 ∧ ¬ i + extra < 3 := by decide
  refine ⟨t, fun i => eq_some_of_classOf_lt ((classes i).trans_lt ?_), ?_⟩
  · split_ifs with early
    · by_cases leading : i + extra < 3
      · rw [classIn, h.leads _ (by rwa [begins i leading])]; decide +kernel
      · exact accepted.1 _ (.tail _ (.tail _ (List.mem_map.2 ⟨i, (inRest _ h.le i).2 ⟨early, leading⟩, rfl⟩)))
    · obtain rfl | rfl : i = 3 ∨ i = 4 := by omega
      exacts [accepted.1 _ (.head _), accepted.1 _ (.tail _ (.head _))]
  · rw [hrest, classes 3, classes 4, ite_eq_right (by decide), ite_eq_right (by decide),
      List.map_congr_left fun i hi => (classes i).trans (by rw [ite_eq_left ((inRest _ h.le i).1 hi).1])]
    exact accepted.2

/-- The other places may be offered in any order. -/
theorem Leading.isCandidate (h : Leading levels v order extra) {c : List (Fin 6)} {x y : Fin 6} (length : c.length = extra)
    (distinct : (x :: y :: c).Nodup) (later : ∀ i ∈ x :: y :: c, 3 ≤ i.val + extra)
    (accepted : Accepted (c.map fun i => classIn levels v .global (order i)) (classIn levels v (lastKind extra) (order x))
      (classIn levels v (lastKind extra) (order y))) : IsCandidate levels v := by
  obtain ⟨s, perm, sorted⟩ : ∃ s : List (Fin 6), s.Perm c ∧ s.Pairwise fun a b => decide (a ≤ b) = true :=
    ⟨_, c.mergeSort_perm _, c.pairwise_mergeSort (by decide) (by decide)⟩
  replace accepted := accepted.perm (perm.map _)
  replace distinct := ((perm.cons y).cons x).nodup_iff.2 distinct
  replace later (i) (hi : i ∈ x :: y :: s) := later i (((perm.cons y).cons x).mem_iff.1 hi)
  rw [← perm.length_eq] at length
  subst length
  obtain _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | _⟩⟩⟩ := s
  all_goals simp at distinct later sorted
  · exact h.isCandidate_of_places ![0, 1, 2, x, y] (by simp; omega) (by simp) (by simp [Fin.forall_fin_succ])
      (by simpa using accepted)
  · exact h.isCandidate_of_places ![0, 1, p, x, y] (by simp; omega) (by simp; omega) (by simp [Fin.forall_fin_succ])
      (by simpa using accepted)
  · exact h.isCandidate_of_places ![0, p, q, x, y] (by simp; omega) (by simp; omega) (by simp [Fin.forall_fin_succ])
      (by simpa using accepted)
  · exact h.isCandidate_of_places ![p, q, r, x, y] (by simp; omega) (by simp; omega) (by simp) (by simpa using accepted)
  · exact absurd h.le (by simp)

theorem exists_ge_of_sup_le {α : Type} [Fintype α] {f g : α → ℕ} (h : univ.sup f ≤ univ.sup g) (u : α) : ∃ u', f u ≤ g u' :=
  (exists_mem_eq_sup univ ⟨u, mem_univ u⟩ g).imp fun _ top => ((le_sup (mem_univ u)).trans h).trans_eq top.2

/-- The blocks can be listed by place. Then an earlier block has a symbol as high as any symbol of a later one. -/
theorem exists_leading (levels : Fin 6 → Symbol → ℕ) (v : Fin 6 → Symbol) : ∃ order extra, Leading levels v order extra ∧
    ∀ i j, i ≤ j → ∀ u, ∃ u', levels (order j) u ≤ levels (order i) u' := by
  obtain ⟨order, bijective, antitone, places⟩ := exists_order fun g => univ.sup (levels g)
  have firstFailure (ok : Fin 6 → Prop) : ∃ extra ≤ 3, (∀ i : Fin 6, i.val + extra < 3 → ok i) ∧
      ∀ i : Fin 6, i + extra = 3 → 0 < extra → ¬ ok i := by
    by_cases h0 : ¬ ok 0
    · exact ⟨3, by simp [Fin.forall_fin_succ, h0]⟩
    by_cases h1 : ¬ ok 1
    · exact ⟨2, by simp [Fin.forall_fin_succ, not_not.1 h0, h1]⟩
    by_cases h2 : ¬ ok 2
    · exact ⟨1, by simp [Fin.forall_fin_succ, not_not.1 h0, not_not.1 h1, h2]⟩
    · exact ⟨0, by simp [Fin.forall_fin_succ, not_not.1 h0, not_not.1 h1, not_not.1 h2]⟩
  obtain ⟨extra, le, leads, stops⟩ := firstFailure fun i => RankKind.global.rank (levels (order i)) (v (order i)) = 1
  refine ⟨order, extra, ⟨le, bijective.1, places, leads, stops⟩, fun i j le => ?_⟩
  have tops := antitone le
  rw [Function.comp_apply, Function.comp_apply] at tops
  exact exists_ge_of_sup_le tops

/-- The remaining blocks `e`, sorted by any key, are rejected whichever of the last two is ignored. -/
theorem not_candidate (no : ¬ IsCandidate levels v) (key : Fin 6 → ℕ) :
    ∃ extra ≤ 3, ∃ e : Fin (extra + 3) → Fin 6, e.Injective ∧ Antitone (key ∘ e) ∧
      (∀ last : Fin 3, last ≠ 0 → ¬ Accepted (List.ofFn fun i : Fin extra => classIn levels v .global (e (i.castAdd 3)))
        (classIn levels v (lastKind extra) (e (Fin.natAdd extra 0)))
        (classIn levels v (lastKind extra) (e (last.natAdd extra)))) ∧
      (0 < extra → ∃ j, ∃ u ≠ v (e j), ∀ i, levels (e i) (v (e i)) ≤ levels (e j) u) := by
  obtain ⟨order, extra, h, higher⟩ := exists_leading levels v
  have le := h.le
  obtain ⟨shift, hshift⟩ : ∃ shift : Fin (extra + 3) → Fin 6, ∀ i, (shift i).val + extra = i + 3 :=
    ⟨fun i => ⟨i + 3 - extra, by omega⟩, fun i => by dsimp only; omega⟩
  obtain ⟨sort, bijective, sorted, -⟩ := exists_order (key ∘ order ∘ shift)
  have injective : Function.Injective fun i => shift (sort i) := fun i j same =>
    bijective.1 (by have := hshift (sort i); have := hshift (sort j); dsimp only at same; omega)
  refine ⟨extra, le, fun i => order (shift (sort i)), h.injective.comp injective, sorted, fun last ne accepted => no ?_,
    fun some => ?_⟩
  · let offered := Fin.natAdd extra 0 :: last.natAdd extra :: List.ofFn (Fin.castAdd (n := extra) 3)
    have distinct : offered.Nodup := by
      simp only [offered, List.nodup_cons, List.mem_cons, List.mem_ofFn, List.nodup_ofFn, Fin.ext_iff, Fin.val_natAdd,
        Fin.val_castAdd, not_or, not_exists]
      exact ⟨⟨by omega, fun i => by omega⟩, fun i => by omega, fun i j same => Fin.ext (congrArg (·.val) same :)⟩
    refine h.isCandidate (c := (List.ofFn (Fin.castAdd 3)).map fun i => shift (sort i)) (by simp) (distinct.map injective)
      ((List.forall_mem_map (l := offered) (f := fun i => shift (sort i))).2 fun i _ => by rw [hshift]; omega) ?_
    rwa [List.map_ofFn, List.map_ofFn]
  · -- The first remaining block has the highest symbol of all, and its true symbol is not alone at the top.
    obtain ⟨j, hj⟩ := bijective.2 0
    obtain ⟨best, highest⟩ := Finite.exists_max fun i => levels (order (shift (sort i))) (v (order (shift (sort i))))
    obtain ⟨top, above⟩ := higher (shift 0) (shift (sort best))
      (by have := hshift 0; have := hshift (sort best); rw [Fin.val_zero] at *; omega) (v (order (shift (sort best))))
    refine ⟨j, ?_⟩
    simp only [hj]
    by_cases wrong : top = v (order (shift 0))
    · have rival := mt rank_eq_one (h.stops (shift 0) (by simp [hshift]) some)
      push Not at rival
      exact rival.imp fun u hu => ⟨hu.1, fun i => ((highest i).trans (wrong ▸ above)).trans hu.2⟩
    · exact ⟨top, wrong, fun i => (highest i).trans above⟩

end ConstantNoise.Failure
