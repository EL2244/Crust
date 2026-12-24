import ConstantNoise.Statements
import ConstantNoise.Failure.ChoiceCount
import ConstantNoise.Failure.OuterCode

/-!
# The list is short

Every candidate answers to one of the decoder's choices, and a choice determines its message. Three global ranks
give three symbols, these give the cosets of the others, two ranks within cosets give two more symbols, and five
symbols give the sixth.
-/

noncomputable section
namespace ConstantNoise
namespace Failure

section OneBlock
variable {levels : Symbol → ℕ} {S : Symbol → Prop} {limit t : ℕ} {u v : Symbol}

theorem card_subtype_lt {α : Type} [Finite α] {p q : α → Prop} (imp : ∀ a, p a → q a) {a : α} (hq : q a) (hp : ¬ p a) :
    Nat.card {a // p a} < Nat.card {a // q a} :=
  (Set.toFinite {a | q a}).card_lt_card (s := {a | p a}) ⟨imp, fun back => hp (back hq)⟩

theorem rankIn_eq_some (h : rankIn levels S limit v = some t) : S v ∧ t ≤ limit ∧
    t = Nat.card {u // S u ∧ (levels v < levels u ∨ levels u = levels v ∧ num v ≤ num u)} := by
  simp only [rankIn] at h
  split_ifs at h with finite
  exact ⟨finite.1, Option.some.inj h ▸ finite.2, (Option.some.inj h).symm⟩

theorem rankIn_bounds (h : rankIn levels S limit v = some t) (small : limit ≤ 2 ^ 16) : 1 ≤ t ∧ t ≤ 2 ^ 16 := by
  obtain ⟨mem, le, rfl⟩ := rankIn_eq_some h
  exact ⟨Nat.zero_lt_of_lt (card_subtype_lt (p := fun _ => False) (a := v) nofun ⟨mem, .inr ⟨rfl, le_rfl⟩⟩ id), le.trans small⟩

/-- No two symbols have the same finite rank. -/
theorem rankIn_injective (hu : rankIn levels S limit u = some t) (hv : rankIn levels S limit v = some t) : u = v := by
  have notAfter {u v} (hu : rankIn levels S limit u = some t) (hv : rankIn levels S limit v = some t) :
      levels u < levels v ∨ levels v = levels u ∧ num u ≤ num v := by_contra fun after =>
    (card_subtype_lt (a := v) (fun x hx => ⟨hx.1, by have := hx.2; omega⟩) ⟨(rankIn_eq_some hv).1, .inr ⟨rfl, le_rfl⟩⟩
      (p := fun x => S x ∧ (levels u < levels x ∨ levels x = levels u ∧ num u ≤ num x))
      (q := fun x => S x ∧ (levels v < levels x ∨ levels x = levels v ∧ num v ≤ num x))
      fun h => after h.2).ne ((rankIn_eq_some hu).2.2.symm.trans (rankIn_eq_some hv).2.2)
  exact Complexity.num_injective (by have := notAfter hu hv; have := notAfter hv hu; omega)

/-- The rank that counts for the block `i` of the five. -/
def rankAt (extra : ℕ) (i : Fin 5) : (Symbol → ℕ) → Symbol → Option ℕ :=
  if i < 3 then globalRank else if extra = 0 then deepRank else cosetRank

variable {extra : ℕ} {i : Fin 5}

theorem rankAt_bounds (h : rankAt extra i levels v = some t) : 1 ≤ t ∧ t ≤ 2 ^ 16 := by
  unfold rankAt at h
  split_ifs at h <;> exact rankIn_bounds h (by norm_num)

/-- A global rank determines its symbol, and so does one of the other ranks once the coset is known. -/
theorem rankAt_injective (hu : rankAt extra i levels u = some t) (hv : rankAt extra i levels v = some t)
    (known : i < 3 ∨ SameCoset v u) : u = v := by
  unfold rankAt at hu hv
  by_cases early : i < 3
  · rw [ite_eq_left early] at hu hv
    exact rankIn_injective hu hv
  have cosets : SameCoset u = SameCoset v :=
    funext fun x => propext (forall₂_congr fun j hj => by rw [known.resolve_left early j hj])
  rw [ite_eq_right early] at hu hv
  split_ifs at hu hv
  · rw [deepRank, cosets] at hu
    exact rankIn_injective hu hv
  · rw [cosetRank, cosets] at hu
    exact rankIn_injective hu hv

end OneBlock

variable {levels : Fin 6 → Symbol → ℕ} {v : Fin 6 → Symbol} {extra : ℕ} {g : Fin 5 → Fin 6} {t : Fin 5 → ℕ}

theorem place_spec (levels : Fin 6 → Symbol → ℕ) : (place levels).Injective ∧ ∀ g, place levels g ∈ [1, 2, 3, 4, 5, 6] := by
  obtain ⟨order, bijective, -, places⟩ := exists_order fun g => Finset.univ.sup (levels g)
  replace places (i) : place levels (order i) = i.val + 1 := places i
  simp only [Function.Injective]
  rw [bijective.2.forall₂, bijective.2.forall (p := fun g => place levels g ∈ _)]
  simp only [places]
  exact ⟨fun i j same => congrArg order (by omega), by decide⟩

/-- The definition of a candidate, with its number a = 3 - `extra` named. -/
structure Witness (levels : Fin 6 → Symbol → ℕ) (v : Fin 6 → Symbol) (extra : ℕ) (g : Fin 5 → Fin 6) (t : Fin 5 → ℕ) : Prop where
  le : extra ≤ 3
  distinct : g.Injective
  increasing : place levels (g 0) < place levels (g 1) ∧ place levels (g 1) < place levels (g 2)
  leads : ∀ i : Fin 5, i + extra < 3 → place levels (g i) = i.val + 1 ∧ t i = 1
  stops : ∀ i : Fin 5, i + extra = 3 → 0 < extra → ¬ (place levels (g i) = i.val + 1 ∧ t i = 1)
  ranks : ∀ i, rankAt extra i (levels (g i)) (v (g i)) = some (t i)
  admissible : Admissible (([0, 1, 2].drop (3 - extra)).map fun i => classOf (t i)) (classOf (t 3)) (classOf (t 4))

theorem exists_witness (h : IsCandidate levels v) : ∃ extra g t, Witness levels v extra g t := by
  obtain ⟨g, distinct, first, second, t, ranks, admissible⟩ := h
  obtain ⟨extra, le, pass, fail⟩ := (by decide +kernel : ∀ test : Fin 5 → Bool, ∃ extra ≤ 3,
    (∀ i : Fin 5, i.val + extra < 3 → test i = true) ∧ ∀ i : Fin 5, i + extra = 3 → 0 < extra → test i = false)
    fun i => place levels (g i) = i.val + 1 ∧ globalRank (levels (g i)) (v (g i)) = some 1
  have empty : ([0, 1, 2] : List (Fin 5)).drop (3 - extra) = [] ↔ extra = 0 := by simp; omega
  simp only [dropWhile_three le pass fail, empty] at ranks admissible
  have global (i : Fin 5) (early : i < 3) : globalRank (levels (g i)) (v (g i)) = some 1 ↔ t i = 1 := by
    rw [← Option.some_inj (a := t i), ← ranks i, ite_eq_left early]
  exact ⟨extra, g, t, le, distinct, ⟨first, second⟩,
    fun i hi => (of_decide_eq_true (pass i hi)).imp_right (global i (by omega)).1,
    fun i hi some leads => of_decide_eq_false (fail i hi some) (leads.imp_right (global i (by omega)).2), ranks, admissible⟩

/-- The last two blocks may be exchanged. -/
theorem Witness.sorted (h : Witness levels v extra g t) :
    ∃ g t, Witness levels v extra g t ∧ place levels (g 3) < place levels (g 4) := by
  rcases (((place_spec levels).1.comp h.distinct).ne (by decide : (3 : Fin 5) ≠ 4)).lt_or_gt with lt | gt
  · exact ⟨g, t, h, lt⟩
  obtain ⟨swap, injective, fixes, early, three, four⟩ : ∃ swap : Fin 5 → Fin 5, swap.Injective ∧ (∀ i < 3, swap i = i) ∧
      (∀ i, swap i < 3 ↔ i < 3) ∧ swap 3 = 4 ∧ swap 4 = 3 := ⟨![0, 1, 2, 4, 3], by decide⟩
  refine ⟨fun i => g (swap i), fun i => t (swap i), ⟨h.le, h.distinct.comp injective, ?_, fun i hi => ?_, fun i hi some => ?_,
    fun i => ?_, ?_⟩, by simp only [three, four]; exact gt⟩
  · rw [fixes 0 (by decide), fixes 1 (by decide), fixes 2 (by decide)]; exact h.increasing
  · rw [fixes i (by omega)]; exact h.leads i hi
  · rw [fixes i (by omega)]; exact h.stops i hi some
  · simpa only [rankAt, early] using h.ranks (swap i)
  have symmetric {c c₄ c₅} (h : Admissible c c₄ c₅) : Admissible c c₅ c₄ := by
    simp only [Admissible] at h ⊢
    rwa [Nat.add_comm c₅ c₄, max_comm c₅ c₄, ((List.Perm.swap _ _ _).append_left _).count_eq,
      (((List.Perm.swap _ _ _).append_left _).map _).sum_eq]
  rw [three, four, List.map_congr_left (g := fun i => classOf (t i)) fun i hi => by
    rw [fixes i ((by decide : ∀ i ∈ ([0, 1, 2] : List (Fin 5)), i < 3) i (List.mem_of_mem_drop hi))]]
  exact symmetric h.admissible

/-- The blocks whose ranks are part of a choice. -/
def ranked (extra : ℕ) : List (Fin 5) := 3 :: 4 :: [0, 1, 2].drop (3 - extra)

/-- The choice that a witness answers to. -/
def choiceOf (levels : Fin 6 → Symbol → ℕ) (extra : ℕ) (g : Fin 5 → Fin 6) (t : Fin 5 → ℕ) : Choice :=
  (extra, List.ofFn fun i => place levels (g i), (ranked extra).map t)

/-- The decoder goes through this choice. -/
theorem Witness.mem_choices (h : Witness levels v extra g t) (last : place levels (g 3) < place levels (g 4)) :
    choiceOf levels extra g t ∈ choices := by
  have le := h.le
  have inClass (i) := mem_ranksOf (rankAt_bounds (h.ranks i)).1 (rankAt_bounds (h.ranks i)).2
  have entries (p : Fin 5 → ℕ) (i : ℕ) (hi : i < 5) : entry (List.ofFn p) i = p ⟨i, hi⟩ := by
    rw [entry_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
  have places : (List.ofFn fun i => place levels (g i)) ∈ placeLists := by
    have picked := mem_picks (options := fun _ => [1, 2, 3, 4, 5, 6]) (fun _ => 0)
      (List.forall_mem_ofFn_iff.2 fun i => (place_spec levels).2 (g i))
    rw [show (List.ofFn fun i => place levels (g i)).map (fun _ => 0) = [0, 0, 0, 0, 0] by simp] at picked
    rw [placeLists, List.mem_filter, decide_eq_true_eq, entries _ 0 (by omega), entries _ 1 (by omega),
      entries _ 2 (by omega), entries _ 3 (by omega), entries _ 4 (by omega)]
    exact ⟨picked, h.increasing.1, h.increasing.2, last, List.nodup_ofFn.2 ((place_spec levels).1.comp h.distinct)⟩
  have classes : ((ranked extra).map t).map classOf ∈ admissibleTuples extra := by
    have length : (([0, 1, 2].drop (3 - extra)).map fun i => classOf (t i)).length = extra := by simp; omega
    have mem := mem_admissibleTuples ⟨(List.forall_mem_map (l := ranked extra) (f := fun i => classOf (t i))).2
      fun i _ => classOf_finite (rankAt_bounds (h.ranks i)).2, h.admissible⟩ (length.trans_le le)
    rw [length] at mem
    rwa [List.map_map]
  have ranks (may : Bool) (ok : (may || entry (((ranked extra).map t).map classOf) 2 != 0) = true) :
      (ranked extra).map t ∈ rankLists extra may :=
    List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨classes, ok⟩, mem_picks _ (List.forall_mem_map.2 fun i _ => inClass i)⟩
  simp only [choices, choiceOf, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨extra, by simp; omega, _, ⟨places, fun i hi => ?_⟩, _, ?_, rfl⟩
  · rw [entries _ i (by omega)]
    exact (h.leads _ (by dsimp only; omega)).1
  split_ifs with next
  · refine ranks false (bne_iff_ne.2 fun first => ?_)
    obtain ⟨some, placed⟩ := next
    have third : entry (((ranked extra).map t).map classOf) 2 = classOf (t ⟨3 - extra, by omega⟩) := by
      obtain rfl | rfl | rfl : extra = 1 ∨ extra = 2 ∨ extra = 3 := by omega
      all_goals rfl
    have rank := inClass ⟨3 - extra, by omega⟩
    rw [← third, first] at rank
    rw [entries _ _ (by omega)] at placed
    exact h.stops ⟨3 - extra, by omega⟩ (by dsimp only; omega) (by omega) ⟨by dsimp only; omega, List.mem_singleton.1 rank⟩
  · exact ranks true rfl

/-- A choice determines its message. -/
theorem Witness.unique {m m' : Message} {extra' : ℕ} {g' : Fin 5 → Fin 6} {t' : Fin 5 → ℕ}
    (h : Witness levels (symbols m) extra g t) (h' : Witness levels (symbols m') extra' g' t')
    (same : choiceOf levels extra g t = choiceOf levels extra' g' t') : m = m' := by
  simp only [choiceOf, Prod.mk.injEq] at same
  obtain ⟨rfl, places, ranks⟩ := same
  obtain rfl : g = g' := funext fun i => (place_spec levels).1 (congrFun (List.ofFn_injective places) i)
  obtain rfl : t = t' := funext fun i =>
    ((by decide : ∀ extra ≤ 3, ∀ i : Fin 5, i.val + extra < 3 ∨ i ∈ ranked extra) extra h.le i).elim
      (fun hi => (h.leads i hi).2.trans (h'.leads i hi).2.symm) (List.map_inj_left.1 ranks i)
  have three (i : Fin 3) := rankAt_injective (h.ranks (i.castAdd 2)) (h'.ranks _) (.inl i.2)
  exact eq_of_five h.distinct fun i => rankAt_injective (h.ranks i) (h'.ranks i)
    (.inr (sameCoset_of_three (h.distinct.comp (Fin.castAdd_injective 3 2)) three _))

theorem card_candidates_le (levels : Fin 6 → Symbol → ℕ) : Nat.card {m // IsCandidate levels (symbols m)} ≤ 737568 := by
  have witnesses (m : {m // IsCandidate levels (symbols m)}) :=
    (exists_witness m.2).imp fun _ ⟨_, _, h⟩ => h.sorted
  choose extra g t witness last using witnesses
  have length := length_choices
  have mem (m) := (witness m).mem_choices (last m)
  generalize choices = list at length mem
  refine (Nat.card_le_card_of_injective (fun m => (⟨_, List.mem_toFinset.2 (mem m)⟩ : {c // c ∈ list.toFinset}))
    fun m m' same => Subtype.ext ((witness m).unique (witness m') (congrArg Subtype.val same))).trans ?_
  rw [Nat.subtype_card _ fun _ => Iff.rfl, ← length]
  exact list.toFinset_card_le

end Failure

/-- **The list is short.** -/
theorem list_is_short : ListIsShort := fun _ _ => Failure.card_candidates_le _

end ConstantNoise
