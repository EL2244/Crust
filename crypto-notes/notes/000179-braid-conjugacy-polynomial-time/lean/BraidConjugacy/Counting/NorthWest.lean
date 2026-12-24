import BraidConjugacy.Counting.Itinerary

/-!
# The frequencies of longer routes

The threads of a simple loop that run along a given word do not cross. They arrive in parallel bundles, one for each
side, and they leave in parallel bundles. So the widths of the bundles determine how many threads go from one given side
to another. This plays the part of the paper's flip formula (2.1), for one step along an itinerary. In the theory of
transport problems it is the north-west corner rule.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset

/-- If one of two sets contains the other, then their intersection is the smaller one. -/
theorem card_filter_and_of_nested {α : Type*} (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i ∈ S, ∀ j ∈ S, P i → Q j → Q i ∨ P j) : #{i ∈ S | P i ∧ Q i} = min #{i ∈ S | P i} #{i ∈ S | Q i} := by
  have le {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ i ∈ S, P i → Q i) :
      #{i ∈ S | P i} ≤ #{i ∈ S | Q i} := card_le_card (monotone_filter_right S h)
  refine le_antisymm (le_min (le fun _ _ => And.left) (le fun _ _ => And.right)) ?_
  by_cases all : ∀ i ∈ S, P i → Q i
  · exact (min_le_left ..).trans (le fun i hi p => ⟨p, all i hi p⟩)
  · exact (min_le_right ..).trans (le fun j hj q =>
      ⟨not_not.1 fun np => all fun i hi p => (h i hi j hj p q).resolve_right np, q⟩)

/-- The overlap of two intervals `P'` and `Q'` in a row of threads, where `P` and `Q` are the threads before them. -/
theorem card_overlap {α : Type*} (S : Finset α) (P P' Q Q' : α → Prop) [DecidablePred P] [DecidablePred P']
    [DecidablePred Q] [DecidablePred Q'] (hP : ∀ i, ¬(P i ∧ P' i)) (hQ : ∀ i, ¬(Q i ∧ Q' i))
    (h : ∀ i ∈ S, ∀ j ∈ S, ¬P j ∧ (P i ∨ P' i ∧ ¬P' j) → ¬Q i ∧ (Q j ∨ Q' j ∧ ¬Q' i) → False) :
    #{i ∈ S | P' i ∧ Q' i} =
      min (#{i ∈ S | P i} + #{i ∈ S | P' i}) (#{i ∈ S | Q i} + #{i ∈ S | Q' i}) -
        max #{i ∈ S | P i} #{i ∈ S | Q i} := by
  have h₁ := card_filter_and_of_nested S P Q fun i hi j hj => by have := h i hi j hj; clear h; grind
  have h₂ := card_filter_and_of_nested S (fun i => P i ∨ P' i) Q fun i hi j hj => by have := h i hi j hj; clear h; grind
  have h₃ := card_filter_and_of_nested S P (fun i => Q i ∨ Q' i) fun i hi j hj => by
    have := h i hi j hj; clear h; grind
  have h₄ := card_filter_and_of_nested S (fun i => P i ∨ P' i) (fun i => Q i ∨ Q' i) fun i hi j hj => by
    have := h i hi j hj; clear h; grind
  have sumP : #{i ∈ S | P i ∨ P' i} = #{i ∈ S | P i} + #{i ∈ S | P' i} := by
    simp only [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := hP i; clear * - this; grind
  have sumQ : #{i ∈ S | Q i ∨ Q' i} = #{i ∈ S | Q i} + #{i ∈ S | Q' i} := by
    simp only [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := hQ i; clear * - this; grind
  have corners : #{i ∈ S | P' i ∧ Q' i} + #{i ∈ S | (P i ∨ P' i) ∧ Q i} + #{i ∈ S | P i ∧ (Q i ∨ Q' i)} =
      #{i ∈ S | (P i ∨ P' i) ∧ (Q i ∨ Q' i)} + #{i ∈ S | P i ∧ Q i} := by
    simp only [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have p := hP i; have q := hQ i; clear * - p q; grind (splits := 20)
  omega

instance (p s t : ℕ) : Decidable (SideBefore p s t) := inferInstanceAs (Decidable (_ ∨ _))

/-- The frequency of an itinerary with a non-empty word `w`, from the frequencies `N` of those with one letter less. -/
def longerFrequency (n : ℕ) (N : ℕ → Word → ℕ → ℕ) (a : ℕ) (w : Word) (b : ℕ) : ℕ :=
  let first := w.headD (0, true)
  let last := w.getLastD (0, true)
  let arriving := ∑ a' ∈ sides n with SideBefore (side first) a' a, N a' w.dropLast (side last)
  let leaving := ∑ b' ∈ sides n with SideBefore (side (opposite last)) b b', N (side (opposite first)) w.tail b'
  min (arriving + N a w.dropLast (side last)) (leaving + N (side (opposite first)) w.tail b) - max arriving leaving

variable {x B B' : F} {l : Letter} {v w : Word} {b b' n : ℕ}

/-- Loops that begin with the same word are ordered by the sides by which they leave it. -/
theorem Follows.lt (h : Follows (v ++ [l]) b B) (h' : Follows (v ++ [l]) b' B')
    (order : SideBefore (side (opposite l)) b b') : B < B' := by
  obtain ⟨q, e, rfl⟩ := h
  obtain ⟨q', e', rfl⟩ := h'
  rw [lt_iff_wordBefore, e, e']
  clear e e'
  generalize (0 : ℕ) = p
  induction v generalizing p with
  | nil => exact WordBefore.cons_iff.2 ((WordBefore.iff ..).2 (.inl order))
  | cons _ v ih => exact WordBefore.cons_iff.2 (ih _)

/-- **For a simple loop, the frequencies of the itineraries of one length determine those of the next.** -/
theorem frequency_eq_longerFrequency (hx : IsLoop n x) (hw : w ≠ []) (a b : ℕ) :
    frequency x a w b = longerFrequency n (frequency x) a w b := by
  classical
  obtain ⟨first, v', hv'⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨v, last, hv⟩ : ∃ v last, w = v ++ [last] := ⟨_, _, (List.dropLast_concat_getLast hw).symm⟩
  -- Each of the frequencies counts some of the threads along `w`.
  set S := {p ∈ through x | w <+: p.2.toWord} with hS
  let exit (p : F × F) : ℕ := headSide (p.2.toWord.drop w.length)
  have mem {p : F × F} (h : p ∈ S) : IsLift x p.1 p.2 ∧ dir p.1 ≠ dir p.2 ∧ w <+: p.2.toWord := by
    simpa only [hS, mem_filter, mem_through, and_assoc] using h
  have arrive (a : ℕ) : frequency x a v (side last) = #{p ∈ S | dir p.1 = a} := by
    rw [filter_filter]
    exact liftCount_eq_card fun A B => by rw [follows_side, ← hv, and_comm (a := dir A = a)]
  have leave (b : ℕ) : frequency x (side (opposite first)) v' b = #{p ∈ S | exit p = b} := by
    rw [filter_filter, ← liftCount_follows_cons, ← hv']
    exact liftCount_eq_card fun A B => by rw [follows_iff]
  have both : frequency x a w b = #{p ∈ S | dir p.1 = a ∧ exit p = b} := by
    rw [filter_filter]
    exact liftCount_eq_card fun A B => by rw [follows_iff, and_left_comm (a := dir A = a)]
  have total (f : F × F → ℕ) (P : ℕ → Prop) [DecidablePred P] (hf : ∀ p ∈ S, f p ∈ sides n) :
      ∑ s ∈ sides n with P s, #{p ∈ S | f p = s} = #{p ∈ S | P (f p)} := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg card (filter_congr fun p hp => by simp [hf p hp])
  rw [both, longerFrequency, show w.headD (0, true) = first by simp [hv'], show w.tail = v' by simp [hv'],
    show w.getLastD (0, true) = last by simp [hv], show w.dropLast = v by simp [hv]]
  simp only [arrive, leave]
  rw [total (fun p => dir p.1) _ fun p h => dir_mem_sides ((mem h).1.mem_Fr (mem h).2.1 hx.mem),
    total exit _ fun p h => headSide_drop_mem_sides ((mem h).1.symm.mem_Fr (mem h).2.1.symm hx.mem) _]
  -- Two threads that arrived in one order and left in the other would cross.
  refine card_overlap S _ _ _ _ (fun _ => by unfold SideBefore; omega) (fun _ => by unfold SideBefore; omega)
    fun p hp q hq before after => ?_
  have along {p : F × F} (h : p ∈ S) : dir p.2 = side first ∧ Follows (v ++ [last]) (exit p) p.2 :=
    have := follows_iff.2 ⟨(mem h).2.2, rfl⟩
    ⟨(follows_cons.1 (hv' ▸ this : Follows (first :: v') (exit p) p.2)).1, hv ▸ this⟩
  refine Apart.not_cross_lifts hx.simple (mem hp).1.symm (mem hq).1.symm (cross_of_dir
    ((along hp).1.trans (along hq).1.symm) ((along hp).2.lt (along hq).2 ?_) ?_)
  · clear * - after; unfold SideBefore at *; omega
  · have ne := (mem hp).2.1
    rw [(along hp).1] at ne ⊢
    clear * - before ne; unfold SideBefore at before; simp only [cyc_def]; omega

end BraidConjugacy
