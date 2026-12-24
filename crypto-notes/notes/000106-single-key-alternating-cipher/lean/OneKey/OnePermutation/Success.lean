import OneKey.OnePermutation.Merge

/-!
# Conditioning on one more computation path

The probability of computing all the remaining cipher queries is a sum over the completions of one of them. We keep only the
admissible ones, and the path lemma gives their total weight.
-/

noncomputable section
namespace OneKey.OnePermutation.State
open Equiv Finset

variable {r A : ℕ} {X V L : Type} [Fintype X] [DecidableEq X] [DecidableEq L] {c : Rounds r X V} {E : Finset (X × X)}

/-- The probability that `P` contains the known entries and computes the queries that remain, divided by the probability that
an ideal cipher answers those queries in the same way. -/
def success (S : State c E L A) : ℝ :=
  (Fintype.card X - #(E \ S.todo)).descFactorial #S.todo *
    (unif (Perm X)).pr fun P => Contains P S.known ∧ Contains (run c.link P r) S.todo

/-- Suppose that after each admissible completion `l` the ratio is at least `keep - lose l`. Then before it, the ratio is
at least `keep`, less the bias of the query and the average loss. -/
theorem le_success (S : State c E L A) {e : X × X} (he : e ∈ S.todo) {keep : ℝ} (nonneg : 0 ≤ keep) (le_one : keep ≤ 1)
    (lose : List (X × X) → ℝ) (revisit : ∀ l, ¬(S.visited e l).Nodup → 1 ≤ lose l)
    (after : ∀ l (h : S.Completion e l) (apart : (S.visited e l).Nodup),
      (keep - lose l) * (unif (Perm X)).pr (Contains · (h.next apart).known) ≤ (h.next apart).success) :
    (keep - joinCost S.spare r e.1 e.2 - (Fintype.card X - #(E \ S.todo) : ℕ) * routeSum c.link S.known e.1 r e.2 lose) *
      (unif (Perm X)).pr (Contains · S.known) ≤ S.success := by
  have hp := (unif (Perm X)).pr_nonneg (Contains · S.known)
  have lt : #S.known < Fintype.card X := by
    have := S.room
    have := Fintype.card_pos_iff.2 ⟨e.1⟩
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = (Fintype.card X - #(E \ S.todo.erase e)).descFactorial #(S.todo.erase e) := ⟨_, rfl⟩
  have peel : S.success = (Fintype.card X - #(E \ S.todo) : ℕ) * (d * (unif (Perm X)).pr fun P =>
      Contains P S.known ∧ run c.link P r e.1 = e.2 ∧ Contains (run c.link P r) (S.todo.erase e)) := by
    rw [success, ← mul_assoc, ← Nat.cast_mul]
    refine congrArg₂ _ (congrArg _ ?_) (Law.pr_congr _ fun P => and_congr_right fun _ => ?_)
    · rw [hd, sdiff_erase (S.todo_subset he), card_insert_of_notMem (by simp [he]), ← card_erase_add_one he, ← Nat.sub_sub]
      cases Fintype.card X - #(E \ S.todo) with
      | zero => simp
      | succ m => exact Nat.succ_descFactorial_succ _ _
    · rw [and_comm, ← contains_insert, insert_erase he]
  have each (l : List (X × X)) (route : Route c.link S.known e.1 r e.2 l) :
      keep * (unif (Perm X)).pr (Contains · S.known) + -(unif (Perm X)).pr (Contains · S.known) * lose l ≤
        0 + d * ((Fintype.card X - #S.known : ℝ) ^ l.length *
          (unif (Perm X)).pr fun P => Contains P (S.known ∪ l.toFinset) ∧ Contains (run c.link P r) (S.todo.erase e)) := by
    have weight : 0 ≤ (Fintype.card X - #S.known : ℝ) ^ l.length := pow_nonneg (sub_nonneg.2 (Nat.cast_le.2 lt.le)) _
    obtain lost | kept := le_or_gt keep (lose l)
    · exact le_add_of_le_of_nonneg (by linarith [mul_le_mul_of_nonneg_right lost hp])
        (mul_nonneg d.cast_nonneg (mul_nonneg weight (Law.pr_nonneg _ _)))
    have apart : (S.visited e l).Nodup := not_not.1 fun again => by linarith [revisit l again]
    have h : S.Completion e l := ⟨he, route⟩
    have likely := mul_le_mul_of_nonneg_left (pr_contains_le_mul lt (h.isPartialPerm apart)) (sub_nonneg.2 kept.le)
    have rest := mul_le_mul_of_nonneg_left (after l h apart) weight
    simp only [success, Completion.next, ← hd] at rest
    linarith
  have total := routeSum_mono S.partialPerm each
  rw [routeSum_affine, routeSum_affine, zero_mul, zero_add] at total
  have total := mul_le_mul_of_nonneg_left (total.trans (mul_le_mul_of_nonneg_left (routeSum_le_pr lt _) d.cast_nonneg))
    (Fintype.card X - #(E \ S.todo)).cast_nonneg
  have path := path_lemma S.deleted (notMem_taken he).1 (notMem_taken he).2
  rw [← Nat.cast_sub (S.queries.mono sdiff_subset).card_le] at path
  have cost := joinCost_nonneg S.spare r e.1 e.2
  rw [peel]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left path nonneg) hp,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left cost le_one) hp]

end OneKey.OnePermutation.State
