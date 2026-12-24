import Foundations.Prob.Exceptional
import ManyRounds.Hint.Fresh.Lines
import ManyRounds.Hint.Fresh.OneQuestion
import ManyRounds.Hint.Views

/-! # Most masks of a negative question are fresh

The entry of a mask is a uniform function of its position (`Fresh.Target`), and all the selected plaintexts together use
only a small part of the target (`Fresh.Room`). So plaintexts from other positions seldom meet it. At its own position,
the references are on other lines because the answer is no, and the companions go out of its way. That leaves other
questions about the same line, and for almost every key these are far fewer than the positions (`Fresh.Lines`).

In all, fewer than 3λ masks of the question are spoiled (`Fresh.OneQuestion`). Each bit of its seed has 3λ groups. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

open Freshness

variable {D u R : ℕ} {C : Design D u} {L : Lists C R} {key : C.Key R}

/-- If each of the 3λ groups of a bit has a mask that is not fresh, then 3λ masks are spoiled. -/
theorem Freshness.many_spoiled {P : ∀ j : Fin R, L.Placement j} {pools : ∀ j : Fin R, L.Pools j} {j : Fin R}
    (h : ¬Lists.EnoughFresh P key pools j) : ∃ e : L.Question j, ¬e.Positive key ∧
      AtLeast (3 * seedLength R D u) fun c => Spoiled (P j) key (pools j) (taken P key pools j e.test) (e, c) := by
  simp only [Lists.EnoughFresh, not_forall, not_exists] at h
  obtain ⟨e, negative, k, h⟩ := h
  choose i stale using h
  refine ⟨e, negative, univ.image fun g => (k, g, i g), ?_, fun c hc => ?_⟩
  · rw [card_image_of_injective _ fun _ _ h => congrArg (·.2.1) h, card_univ, Fintype.card_fin]
  · obtain ⟨g, -, rfl⟩ := mem_image.1 hc
    by_contra intact
    exact stale g ⟨fun h => intact (.inl (mem_filter.2 ⟨mem_univ _, .inl h⟩)),
      fun σ other h => intact (.inr ⟨σ, other, h⟩),
      fun i lt σ h => intact (.inl (mem_filter.2 ⟨mem_univ _, .inr ⟨i, lt, σ, h⟩⟩))⟩

/-- Lemma 9.5. Whatever the pools are, random positions leave enough masks fresh. -/
theorem Lists.masks_are_fresh (large : Large R D u) (uncrowded : LinesAreUncrowded L key)
    (pools : ∀ j : Fin R, L.Pools j) : (unif (∀ j : Fin R, L.Placement j)).pr
      (fun P => ∃ j, (P j).Served key (pools j) ∧ ¬Lists.EnoughFresh P key pools j) ≤ 1 / seedLength R D u := by
  have one (j : Fin R) (e : L.Question j) : (unif (∀ j : Fin R, L.Placement j)).pr (fun P => ¬e.Positive key ∧
      (P j).Served key (pools j) ∧ AtLeast (3 * seedLength R D u) fun c =>
        Spoiled (P j) key (pools j) (taken P key pools j e.test) (e, c)) ≤ 3 / 2 ^ seedLength R D u := by
    by_cases negative : e.Positive key
    · simp only [negative, not_true_eq_false, false_and, Law.pr, ite_false, Law.ex_const]
      positivity
    -- Fix the positions of the other stages.
    refine (isPart_update j).pr_le fun P => le_trans (Law.pr_mono _ fun Q h => ?_)
      (pr_many_spoiled large (pools j) negative (uncrowded j j.2 _ _) (card_taken large P key pools j e.test))
    have same : taken (update P j Q) key pools j e.test = taken P key pools j e.test :=
      filter_congr fun _ _ => or_congr_right (exists_congr fun i => and_congr_right fun lt => by
        rw [update_of_ne (Fin.ne_of_lt lt)])
    simpa only [same, update_self] using h.2
  refine (Law.pr_exists_le_card_mul_const _ (p := (4 ^ u : ℕ) * (3 / 2 ^ seedLength R D u)) fun j => ?_).trans ?_
  · refine le_trans (Law.pr_mono _ fun P h => ?_) ((Law.pr_exists_le_card_mul_const _ (one j)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (L.card_question large j.2)) (by positivity)))
    exact (many_spoiled h.2).imp fun _ many => ⟨many.1, h.1, many.2⟩
  · have := dimensions_le large
    have few : R * 3 ≤ seedLength R D u ^ 4 :=
      Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (n := 3) (by decide) _)) (by omega)
    refine le_trans (le_of_eq ?_) (union_le large (Nat.mul_le_mul_right (4 ^ u) few))
    simp only [Fintype.card_fin, div_eq_mul_inv]
    push_cast
    ring

/-- So some fixed positions work for almost all keys and pools. -/
theorem Lists.exists_placement (large : Large R D u) (L : Lists C R) : ∃ P : ∀ j : Fin R, L.Placement j,
    (unif L.Outcome).pr (fun ω => ∃ j, (P j).Served ω.key (ω.pools j) ∧ ¬Lists.EnoughFresh P ω.key ω.pools j) ≤
      2 / seedLength R D u := by
  let fails (P : ∀ j : Fin R, L.Placement j) (ω : L.Outcome) : Prop :=
    ∃ j, (P j).Served ω.key (ω.pools j) ∧ ¬Lists.EnoughFresh P ω.key ω.pools j
  have crowded : (unif L.Outcome).pr (fun ω => ¬LinesAreUncrowded L ω.key) ≤ 1 / seedLength R D u := by
    have := pr_crowded large L
    rwa [← law_fst_of_bijective (Lists.Outcome.equiv L).bijective, pr_law] at this
  refine ((unif _).exists_le_ex fun P => (unif L.Outcome).pr (fails P)).imp fun P h => h.trans ?_
  calc _ = (unif L.Outcome).ex fun ω => (unif _).pr (fails · ω) := Law.ex_comm ..
    _ ≤ 1 / seedLength R D u + (unif L.Outcome).pr fun ω => ¬LinesAreUncrowded L ω.key :=
      Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun ω h =>
        Lists.masks_are_fresh large (not_not.1 h) ω.pools
    _ ≤ _ := by rw [← mul_one_div 2]; linarith

end ManyRounds
