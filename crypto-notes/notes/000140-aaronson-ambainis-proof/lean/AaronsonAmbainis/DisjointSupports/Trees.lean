import AaronsonAmbainis.DisjointSupports.RunningTotals

/-!
# The three trees

The stages of `RunningTotals` are put together in the three ways of Theorem 9.1. The obstacles have at most `B` coordinates, and
the weights of a stage add up to at most `L`.
-/

noncomputable section
namespace AaronsonAmbainis.Obstacles
open Finset

variable {Ω : ProductSpace} {M : Obstacles Ω} {C : Subcube Ω} {L : ℝ} {A B : ℕ}

/-- The totals can be raised until the first of them reaches `1`. -/
theorem exists_first_to_reach {w c : Ω.Coord → ℝ} (nonneg : ∀ i, 0 ≤ w i) (pos : ∃ i, 0 < w i) (below : ∀ i, c i ≤ 1) :
    ∃ τ, 0 ≤ τ ∧ (∀ j, c j + τ * w j ≤ 1) ∧ ∃ i, 0 < w i ∧ c i + τ * w i = 1 := by
  obtain ⟨i, hi, first⟩ := exists_min_image (univ.filter fun i => 0 < w i) (fun i => (1 - c i) / w i)
    (pos.imp fun i hi => by simpa)
  simp only [mem_filter, mem_univ, true_and] at hi first
  refine ⟨(1 - c i) / w i, div_nonneg (sub_nonneg.2 (below i)) hi.le, fun j => ?_, i, hi, by field_simp; ring⟩
  obtain zero | hj := (nonneg j).eq_or_lt
  · simpa [← zero] using below j
  · linarith [(le_div_iff₀ hj).1 (first j hj)]

/-- Part (a). Each stage goes on just until one coordinate is due, so the totals never exceed `1`. -/
theorem exists_tree_small_steps (cover : ∀ C, ∃ w, M.CoveredBy w C ∧ ∑ i, w i ≤ L) (small : ∀ S, M.At C S → S.card ≤ B) :
    ∃ t, M.ClearedBy t C ∧ t.DepthAtMost (L * B) := by
  suffices ∀ (C : Subcube Ω) (c : Ω.Coord → ℝ) (R : ℝ), 0 ≤ R → (∀ i, 0 ≤ c i) → (∀ i, c i ≤ 1) → M.RoomAtMost C 1 c R →
      ∃ t, M.ClearedBy t C ∧ t.DepthAtMost (L * R + ∑ i ∈ C.free, c i) by
    simpa using this C 0 _ (by positivity) (by simp) (by simp) (room_start small zero_le_one)
  intro C
  induction size : C.free.card using Nat.strong_induction_on generalizing C with | _ n ih
  intro c R hR nonneg below room
  obtain ⟨w, hw, total⟩ := cover C
  by_cases unfinished : ∃ S, M.At C S
  · obtain ⟨S, hS⟩ := unfinished
    obtain ⟨-, -, -, j, -, hj⟩ := hw.exists_pos hS
    obtain ⟨τ, hτ, below', i, hi, reached⟩ := exists_first_to_reach hw.nonneg ⟨j, hj⟩ below
    have free : {i} ⊆ C.free := singleton_subset_iff.2 (hw.mem_free hi)
    have room' := hw.room_step room hτ below'
    choose next clears depth using fun answers : ∀ j : ({i} : Finset _), Ω.Value j =>
      ih _ (size ▸ card_lt_card (sdiff_ssubset free (singleton_nonempty i))) (C.withAnswers answers) rfl _ (R - τ)
        ((sum_nonneg fun j _ => sub_nonneg.2 (below' j)).trans (room' S hS))
        (fun j => add_nonneg (nonneg j) (mul_nonneg hτ (hw.nonneg j))) below'
        fun S hS => room' S (at_of_answers free hS)
    refine ⟨.read {i} next, clearedBy_read clears, fun x => ?_⟩
    have := hw.queries_step (c := c) total hτ free (by simp [reached]) (Finset.restrict {i} x)
    rw [QueryTree.queries, Nat.cast_add]
    linarith [depth (Finset.restrict {i} x) x]
  · have hL : 0 ≤ L := (sum_nonneg fun i _ => hw.nonneg i).trans total
    exact ⟨_, clearedBy_output unfinished, fun x => by
      simpa using add_nonneg (mul_nonneg hL hR) (sum_nonneg fun i _ => nonneg i)⟩

/-- Part (b). Each stage adds its weights in full and is one round. The totals stay below `2`. -/
theorem exists_tree_full_steps (cover : ∀ C, ∃ w, M.CoveredBy w C ∧ ∑ i, w i ≤ L) (small : ∀ S, M.At C S → S.card ≤ B)
    {r : ℕ} (hr : r + 1 = 2 * B) : ∃ t, M.ClearedBy t C ∧ t.DepthAtMost (L * r) ∧ ∀ x, t.rounds x ≤ r := by
  suffices ∀ (r : ℕ) (C : Subcube Ω) (c : Ω.Coord → ℝ), (∀ i, 0 ≤ c i) → (∀ i, c i < 2) → (∀ i ∈ C.free, c i < 1) →
      M.RoomAtMost C 2 c (r + 1) → ∃ t, M.ClearedBy t C ∧ t.DepthAtMost (L * r + ∑ i ∈ C.free, c i) ∧ ∀ x, t.rounds x ≤ r by
    have start : (r + 1 : ℝ) = B * 2 := by rw [mul_comm]; exact_mod_cast hr
    simpa using this r C 0 (by simp) (by simp) (by simp) (start ▸ room_start small zero_le_two)
  intro r
  induction r using Nat.strong_induction_on with | _ r ih
  intro C c nonneg below unread room
  obtain ⟨w, hw, total⟩ := cover C
  by_cases unfinished : ∃ S, M.At C S
  · have below' (i) : c i + 1 * w i < 2 := by
      by_cases hi : i ∈ C.free
      · linarith [unread i hi, hw.le_one i]
      · linarith [below i, hw.fixed i hi]
    have room' := hw.room_step room zero_le_one fun i => (below' i).le
    rw [add_sub_cancel_right] at room'
    -- Some room is left even after this stage, so there is a round to spend on it.
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
      obtain ⟨F, -, hF, i, hi, -⟩ := hw.exists_pos unfinished.choose_spec
      exact Nat.exists_eq_add_one.2
        (Nat.cast_pos.1 ((sum_pos (fun j _ => sub_pos.2 (below' j)) ⟨i, hi⟩).trans_le (room' F hF)))
    let Q := C.free.filter fun i => 1 ≤ c i + 1 * w i
    have free : Q ⊆ C.free := filter_subset _ _
    choose next clears depth rounds using fun answers : ∀ j : Q, Ω.Value j =>
      ih r r.lt_succ_self (C.withAnswers answers) _ (fun j => by linarith [nonneg j, hw.nonneg j]) below'
        (fun j hj => not_le.1 fun h => (mem_sdiff.1 hj).2 (mem_filter.2 ⟨(mem_sdiff.1 hj).1, h⟩))
        fun S hS => (room' S (at_of_answers free hS)).trans_eq (Nat.cast_succ r)
    refine ⟨.read Q next, clearedBy_read clears, fun x => ?_, fun x => ?_⟩
    · have := hw.queries_step total zero_le_one free (fun j hj => (mem_filter.1 hj).2) (Q.restrict x)
      rw [QueryTree.queries, Nat.cast_add, Nat.cast_succ]
      linarith [depth (Q.restrict x) x]
    · rw [QueryTree.rounds, add_comm]
      exact Nat.succ_le_succ (rounds _ x)
  · have hL : 0 ≤ L := (sum_nonneg fun i _ => hw.nonneg i).trans total
    exact ⟨_, clearedBy_output unfinished, fun x => by
      simpa using add_nonneg (mul_nonneg hL r.cast_nonneg) (sum_nonneg fun i _ => nonneg i), by simp⟩

/-- Part (c). The weights are `0` or `1`, so no totals are needed: every round reads a coordinate of every maximal obstacle. -/
theorem exists_tree_whole_weights (cover : ∀ C, ∃ Q : Finset _, M.CoveredBy (fun i => if i ∈ Q then 1 else 0) C ∧ Q.card ≤ A)
    (small : ∀ S, M.At C S → (S ∩ C.free).card ≤ B) :
    ∃ t, M.ClearedBy t C ∧ ∀ x, t.queries x ≤ A * B ∧ t.rounds x ≤ B := by
  induction B using Nat.strong_induction_on generalizing C with | _ B ih
  by_cases unfinished : ∃ S, M.At C S
  · obtain ⟨Q, hQ, size⟩ := cover C
    have free : Q ⊆ C.free := fun i hi => hQ.mem_free (by simp [hi])
    have smaller (S) (hS : M.At C S) : (S ∩ (C.free \ Q)).card < B := by
      obtain ⟨F, hSF, hF, i, hiF, pos⟩ := hQ.exists_pos hS
      have hiQ : i ∈ Q := by_contra fun h => by simp [h] at pos
      refine (card_lt_card ⟨inter_subset_inter hSF sdiff_subset, fun h => ?_⟩).trans_le (small F hF)
      simpa [hiQ] using h (mem_inter.2 ⟨hiF, free hiQ⟩)
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (smaller _ unfinished.choose_spec))
    choose next clears cost using fun answers : ∀ j : Q, Ω.Value j =>
      ih B B.lt_succ_self (C := C.withAnswers answers) fun S hS => Nat.le_of_lt_succ (smaller S (at_of_answers free hS))
    refine ⟨.read Q next, clearedBy_read clears, fun x => ?_⟩
    have := cost (Q.restrict x) x
    rw [QueryTree.queries, QueryTree.rounds, Nat.mul_succ]
    omega
  · exact ⟨_, clearedBy_output unfinished, by simp⟩

end AaronsonAmbainis.Obstacles
