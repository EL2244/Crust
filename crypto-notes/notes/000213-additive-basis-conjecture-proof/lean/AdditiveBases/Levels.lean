import Mathlib
/-!
# 4. Choosing the levels

The heart of the proof. Think of `E` as the pool, and of `I S T` as saying that the product over `T` is nonzero modulo the span
of `S`. The members of `E` are put on levels, subject to one rule: the product over level `j + 1` is nonzero modulo the levels
below `j`. They climb as high as the rule allows, under a ceiling so high that some level stays empty.
-/
namespace AdditiveBases
open Finset
variable {E : Type*} [DecidableEq E]

/-- The properties of nonzero products that the argument uses. They are those of linearly independent sets. -/
structure IsIndependence (I : Finset E → Finset E → Prop) : Prop where
  empty : ∀ S, I S ∅
  hereditary : ∀ {S T S' T'}, I S T → S' ⊆ S → T' ⊆ T → I S' T'
  union : ∀ {S T T'}, Disjoint T T' → I S T → I (S ∪ T) T' → I S (T ∪ T')

variable [Fintype E] {I : Finset E → Finset E → Prop} {lev : E → ℕ}

/-- The members on level `j`. The paper's T_j is `level lev (j + 1)`. -/
def level (lev : E → ℕ) (j : ℕ) : Finset E := {e | lev e = j}

/-- The members on the levels below `j`, the paper's S_j. -/
def below (lev : E → ℕ) (j : ℕ) : Finset E := {e | lev e < j}

omit [DecidableEq E] in
@[simp] theorem mem_level {e : E} {j : ℕ} : e ∈ level lev j ↔ lev e = j := by simp [level]

omit [DecidableEq E] in
@[simp] theorem mem_below {e : E} {j : ℕ} : e ∈ below lev j ↔ lev e < j := by simp [below]

omit [DecidableEq E] in
@[simp] theorem below_zero : below lev 0 = ∅ := by ext; simp

/-- The rule: the product over level `j + 1` is nonzero modulo the levels below `j`. -/
def Admissible (I : Finset E → Finset E → Prop) (lev : E → ℕ) : Prop :=
  ∀ j, I (below lev j) (level lev (j + 1))

/-- A member can climb to any product that will take it. Every other product at worst loses a factor, or is taken modulo
fewer members. -/
theorem Admissible.climb (hI : IsIndependence I) (rule : Admissible I lev) {e : E} {j : ℕ} (he : lev e ≤ j)
    (takes : I (below lev j) (insert e (level lev (j + 1)))) : Admissible I (Function.update lev e (j + 1)) := by
  intro i
  have fewer : below (Function.update lev e (j + 1)) i ⊆ below lev i := by
    intro x; simp only [mem_below, Function.update_apply]; grind
  by_cases hi : i = j
  · subst hi
    exact hI.hereditary takes fewer fun x => by simp only [mem_level, mem_insert, Function.update_apply]; grind
  · exact hI.hereditary (rule i) fewer fun x => by simp only [mem_level, Function.update_apply]; grind

/-- The members on the levels `j + 1, j + 3, j + 5, …`. -/
def everySecond (lev : E → ℕ) (j : ℕ) : Finset E := {e | j < lev e ∧ lev e % 2 ≠ j % 2}

omit [DecidableEq E] in
theorem mem_everySecond {e : E} {j : ℕ} : e ∈ everySecond lev j ↔ j < lev e ∧ lev e % 2 ≠ j % 2 := by
  simp [everySecond]

/-- Every second level combines into a single nonzero product. -/
theorem Admissible.combine (hI : IsIndependence I) (rule : Admissible I lev) (j : ℕ) :
    I (below lev j) (everySecond lev j) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ e, lev e ≤ j + m := ⟨univ.sup lev, fun e => le_add_left (le_sup (mem_univ e))⟩
  induction m generalizing j with
  | zero => exact hI.hereditary (hI.empty _) subset_rfl fun e he => absurd (hm e) (mem_everySecond.1 he).1.not_ge
  | succ m ih =>
    have higher := ih (j + 2) fun e => by have := hm e; omega
    have split : everySecond lev j = level lev (j + 1) ∪ everySecond lev (j + 2) := by
      ext e; simp only [mem_union, mem_level, mem_everySecond]; omega
    rw [split]
    refine hI.union (disjoint_left.2 fun e => ?_) (rule j) (hI.hereditary higher (fun e => ?_) subset_rfl)
    · simp only [mem_level, mem_everySecond]; omega
    · simp only [mem_union, mem_level, mem_below]; omega

/-- The levels have come to rest below the empty level `t`. -/
structure AtRest (I : Finset E → Finset E → Prop) (lev : E → ℕ) (t : ℕ) : Prop where
  /-- Level `t` is empty. -/
  gap : below lev (t + 1) = below lev t
  /-- (a) The rule holds. -/
  rule : Admissible I lev
  /-- (b) Nothing below the gap can climb. -/
  stuck : ∀ j < t, ∀ e ∈ below lev (j + 1), ¬ I (below lev j) (insert e (level lev (j + 1)))
  /-- (c) Everything above the gap fits into two nonzero products. -/
  above : ∃ R R', Disjoint R R' ∧ R ∪ R' = (below lev t)ᶜ ∧ I (below lev t) R ∧ I (below lev t) R'

/-- **Lemma 4.1.** The levels can be chosen so that they are at rest below some empty level. -/
theorem choose_levels (hI : IsIndependence I) : ∃ lev t, AtRest I lev t := by
  classical
  -- Among the admissible assignments with the ceiling |E|, take one whose sum of levels is largest.
  let allowed := range (Fintype.card E + 1)
  obtain ⟨lev, mem, highest⟩ := exists_max_image {lev ∈ Fintype.piFinset fun _ => allowed | Admissible I lev}
    (fun lev => ∑ e, lev e)
    ⟨0, mem_filter.2 ⟨by simp [allowed], fun j => hI.hereditary (hI.empty _) subset_rfl fun e => by simp⟩⟩
  simp only [mem_filter, Fintype.mem_piFinset] at mem highest
  obtain ⟨ceiling, rule⟩ := mem
  -- There are more levels than members, so some level `t` is empty.
  obtain ⟨t, ht, unused⟩ : ∃ t ∈ allowed, t ∉ univ.image lev :=
    exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (by simp [allowed]))
  have empty (e : E) : lev e ≠ t := fun h => unused (mem_image.2 ⟨e, mem_univ e, h⟩)
  have gap : below lev (t + 1) = below lev t := by
    ext e; have := empty e; simp only [mem_below]; omega
  refine ⟨lev, t, gap, rule, fun j hj e he takes => ?_, ?_⟩
  · -- A climb would raise the sum of levels.
    have he : lev e ≤ j := Nat.le_of_lt_succ (mem_below.1 he)
    refine (highest _ ⟨fun x => ?_, rule.climb hI he takes⟩).not_gt (sum_lt_sum (fun x _ => ?_) ⟨e, mem_univ e, ?_⟩)
    · have := ceiling x
      simp only [allowed, mem_range, Function.update_apply] at ht this ⊢
      split <;> omega
    · rw [Function.update_apply]
      split <;> [(subst x; omega); rfl]
    · rw [Function.update_self]; omega
  · -- The two products are the odd and the even levels above the gap.
    refine ⟨everySecond lev t, everySecond lev (t + 1), disjoint_left.2 fun e => ?_, ?_, rule.combine hI t,
      gap ▸ rule.combine hI (t + 1)⟩
    · simp only [mem_everySecond]; omega
    · ext e; have := empty e; simp only [mem_union, mem_everySecond, mem_compl, mem_below]; omega

omit [Fintype E] in
/-- If two sets together have `2d - 1` members, one of them has `d`. This is the source of the factor 2. -/
theorem exists_large_half {P : Finset E → Prop} {A : Finset E} {d : ℕ}
    (split : ∃ R R', Disjoint R R' ∧ R ∪ R' = A ∧ P R ∧ P R') (many : 2 * d - 1 ≤ #A) : ∃ R ⊆ A, d ≤ #R ∧ P R := by
  obtain ⟨R, R', -, rfl, hR, hR'⟩ := split
  have := card_union_le R R'
  by_cases large : d ≤ #R
  · exact ⟨R, subset_union_left, large, hR⟩
  · exact ⟨R', subset_union_right, by omega, hR'⟩

end AdditiveBases
