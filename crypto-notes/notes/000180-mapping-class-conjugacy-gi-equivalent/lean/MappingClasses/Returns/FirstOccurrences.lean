import MappingClasses.Words.Operations

/-!
# Where a compressed word does something new

Expand the rules of a straight-line program from the top, but expand each rule only where it is first used. This divides
the word into polynomially many blocks, as in the factorization of Lempel and Ziv. We compute a short list of places,
the *seams*, that contains the boundaries of these blocks. A factor that lies across no seam is inside a later use of
some rule, so it has occurred before.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace Word

variable {β : Type} [Coded β] (w : Word β)

/-- The word `x` occurs in `w` at the place `s`. -/
def HasFactorAt (x : Word β) (s : ℕ) : Prop := s ≤ w.length ∧ (w.drop s).take x.length = x

/-- The places in `S`, and those that lie the length of one rule further on. -/
def seamsAfter (S : List (Binary ℕ)) : List (Binary ℕ) :=
  S.flatMap fun s => s :: w.parts.map fun u => ⟨s.val + u.length⟩

open Classical in
/-- For each rule, keep the first of these places at which its word occurs. -/
def expandFirst (S : List (Binary ℕ)) : List (Binary ℕ) :=
  w.parts.filterMap fun x => (w.seamsAfter S).find? fun s =>
    w.HasFactorAt x s.val ∧ ∀ t ∈ w.seamsAfter S, w.HasFactorAt x t.val → s.val ≤ t.val

/-- The seams of a compressed word. -/
def seams : List (Binary ℕ) := w.seamsAfter (w.expandFirst^[w.parts.length] [⟨0⟩])

@[ptime] theorem ptime_seams {α : Type} {e : α → Tree} {w : α → Word β} (hw : PTime e w) :
    PTime e fun a => (w a).seams := by
  have rounds : PTime e fun a => (w a).expandFirst^[(w a).parts.length] [⟨0⟩] := by
    refine .iterate_of_invariant (.list (n := fun a => (w a).parts.length + 1) (by polytime)
      (.le_binary (btime_length hw))) (fun a n _ => ?_) (by polytime) (by polytime) (.const _)
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply']
      refine ⟨(List.length_filterMap_le ..).trans (Nat.le_succ _), fun s hs => ?_⟩
      obtain ⟨x, -, found⟩ := List.mem_filterMap.1 hs
      have := List.find?_some found
      simp only [decide_eq_true_eq] at this
      exact this.1.1
  unfold seams seamsAfter
  polytime

variable {w}

/-- **Every factor lies across a seam or has occurred before.** Here the factor runs from letter `i` to letter `j`. -/
theorem exists_seam_or_earlier {i j : ℕ} (lt : i < j) (inside : j < w.toList.length) :
    (∃ s ∈ w.seams, i < s.val ∧ s.val ≤ j) ∨ ∃ i' < i, ∀ k ≤ j - i, w.toList[i' + k]? = w.toList[i + k]? := by
  refine or_iff_not_imp_right.2 fun new => ?_
  let Covers (x : Word β) (s : ℕ) := x.toList <+: w.toList.drop s ∧ s ≤ i ∧ j < s + x.length
  have factor {x : Word β} {s} : (w.drop s).take x.length = x ↔ x.toList <+: w.toList.drop s := by
    rw [List.prefix_iff_eq_take, eq_comm]
    exact ⟨congrArg toList, congrArg mk⟩
  -- A use of a rule that covers the factor is a first use.
  have keep {S x s} (hx : x ∈ w.parts) (hs : s ∈ w.seamsAfter S) (h : Covers x s.val) : s ∈ w.expandFirst S := by
    obtain ⟨occurs, start, stop⟩ := h
    have letter {t k} (h : x.toList <+: w.toList.drop t) (hk : k < x.length) : w.toList[t + k]? = x.toList[k]? := by
      obtain ⟨rest, h⟩ := h
      rw [← List.getElem?_drop, ← h, List.getElem?_append_left hk]
    have first {t} (ht : w.HasFactorAt x t) : s.val ≤ t := by
      refine le_of_not_gt fun gt => new ⟨t + (i - s.val), by omega, fun k hk => ?_⟩
      rw [add_assoc, letter (factor.1 ht.2) (by omega), ← letter occurs (by omega), ← add_assoc,
        Nat.add_sub_of_le start]
    have here : w.HasFactorAt x s.val := ⟨start.trans (lt.trans inside).le, factor.2 occurs⟩
    refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
    generalize found : List.find? _ _ = o
    obtain _ | t := o
    · exact absurd (by simpa using ⟨here, fun t _ ht => first ht⟩) (List.find?_eq_none.1 found s hs)
    · have := List.find?_some found
      simp only [decide_eq_true_eq] at this
      exact congrArg (fun n => some (Binary.mk n)) ((this.2 s hs here).antisymm (first this.1))
  -- Follow ever shorter rules that cover the factor, until it lies across the seam of one.
  let rank (x : Word β) : ℕ := (w.parts.toFinset.filter fun y => y.length < x.length).card
  have rank_lt {x y : Word β} (hx : x ∈ w.parts) (h : x.length < y.length) : rank x < rank y :=
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ => h.trans')).2
      ⟨x, by simp only [Finset.mem_filter]; simpa [hx] using h⟩
  have descend (n : ℕ) : ∃ x ∈ w.parts, ∃ s ∈ w.expandFirst^[n] [⟨0⟩], Covers x s.val ∧
      ((∃ u ∈ w.parts, i < s.val + u.length ∧ s.val + u.length ≤ j) ∨ rank x + n < w.parts.length) := by
    induction n with
    | zero =>
      refine ⟨w, w.mem_parts_self, ⟨0⟩, by simp, ⟨by simp, Nat.zero_le _, by simpa [length]⟩, .inr ?_⟩
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) (List.toFinset_card_le _)
      exact Finset.filter_ssubset.2 ⟨w, List.mem_toFinset.2 w.mem_parts_self, Nat.lt_irrefl _⟩
    | succ n ih =>
      obtain ⟨x, hx, s, hs, covers, progress⟩ := ih
      have stay : s ∈ w.seamsAfter _ := List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩
      rw [Function.iterate_succ_apply']
      by_cases across : ∃ u ∈ w.parts, i < s.val + u.length ∧ s.val + u.length ≤ j
      · exact ⟨x, hx, s, keep hx stay covers, covers, .inl across⟩
      replace progress := progress.resolve_left across
      obtain ⟨⟨rest, occurs⟩, start, stop⟩ := covers
      obtain ⟨u, hu, v, hv, u₀, v₀, rfl⟩ := exists_append_of_mem_parts hx (show 2 ≤ x.length by omega)
      have total : (u ++ v).length = u.length + v.length := List.length_append
      have u₀ : 0 < u.length := List.length_pos_iff.2 u₀
      have v₀ : 0 < v.length := List.length_pos_iff.2 v₀
      by_cases left : j < s.val + u.length
      · have covers : Covers u s.val := ⟨⟨v.toList ++ rest, by simpa using occurs⟩, start, left⟩
        have := rank_lt (y := u ++ v) hu (by omega)
        exact ⟨u, hu, s, keep hu stay covers, covers, .inr (by omega)⟩
      · have covers : Covers v (s.val + u.length) := ⟨⟨rest, by simp [← List.drop_drop, ← occurs, length]⟩,
          le_of_not_gt fun h => across ⟨u, hu, h, by omega⟩, by omega⟩
        have := rank_lt (y := u ++ v) hv (by omega)
        exact ⟨v, hv, ⟨s.val + u.length⟩,
          keep hv (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hu)⟩) covers,
          covers, .inr (by omega)⟩
  obtain ⟨_, -, s, hs, -, found⟩ := descend w.parts.length
  obtain ⟨u, hu, across⟩ := found.resolve_right (by omega)
  exact ⟨⟨s.val + u.length⟩, List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hu)⟩, across⟩

end Word

end MappingClasses
