import AdviceCollisions.ClassicalBounds.OneRun
import AdviceCollisions.Statements

/-!
# The classical bound for long messages (Coretti, Dodis, Guo and Steinberger)

The earlier runs have seen about `S T` edges. A run can win only if one of its `T` new edges leads to one of these, or back to the
salt, or to the head of another new edge. So the old edges are worth at most a table of `S T` targets, as in Section 3.1.
-/

noncomputable section
namespace AdviceCollisions
open Finset

namespace ClassicalBounds
variable {V Block : Type} {G old new : Finset (Edge V Block)} {salt v w : V} {message message' : List Block} {B : ℕ}

theorem isWalk_append_singleton {m : Block} : IsWalk G v (message ++ [m]) w ↔ ∃ u, IsWalk G v message u ∧ ((u, m), w) ∈ G := by
  induction message generalizing v with
  | nil => simp [IsWalk]
  | cons m' rest ih => simp only [List.cons_append, IsWalk, ih]; grind

/-- If no edge leads to the salt and no two edges have the same head, then a walk can be traced back from its end. -/
theorem IsWalk.unique (away : ∀ e ∈ G, e.2 ≠ salt) (apart : ∀ e ∈ G, ∀ e' ∈ G, e.2 = e'.2 → e = e') (h : IsWalk G salt message w)
    (h' : IsWalk G salt message' w) : message = message' := by
  induction message using List.reverseRecOn generalizing message' w <;> cases message' using List.reverseRecOn <;>
    simp only [isWalk_append_singleton, IsWalk] at h h' <;> grind

variable [DecidableEq V] [DecidableEq Block]

/-- A walk that never reaches an old edge consists of new ones. -/
theorem IsWalk.of_union (avoids : ∀ e ∈ new, e.2 ∉ tails old) (fresh : v ∉ tails old) (h : IsWalk (old ∪ new) v message w) :
    IsWalk new v message w := by
  induction message generalizing v with
  | nil => exact h
  | cons m rest ih =>
    obtain ⟨u, edge, later⟩ := h
    have is_new := (mem_union.1 edge).resolve_left fun is_old => fresh (mem_image.2 ⟨_, is_old, rfl⟩)
    exact ⟨u, is_new, ih (avoids _ is_new) later⟩

/-- **The ways to win with long messages.** -/
theorem HasCollision.hit_or_repeat (fresh : salt ∉ tails old) (h : HasCollision B salt (old ∪ new)) :
    (∃ e ∈ new, e.2 ∈ insert salt (tails old)) ∨ ∃ e ∈ new, ∃ e' ∈ new, e ≠ e' ∧ e.2 = e'.2 := by
  obtain ⟨m, m', w, different, -, -, left, right⟩ := h
  by_contra! neither
  have avoids (e) (mem : e ∈ new) := mt mem_insert_of_mem (neither.1 e mem)
  exact different (IsWalk.unique (fun e mem eq => neither.1 e mem (mem_insert.2 (.inl eq)))
    (fun e mem e' mem' => not_imp_not.1 (neither.2 e mem e' mem')) (left.of_union avoids fresh) (right.of_union avoids fresh))

theorem success_le_of_long [Fintype V] [Nonempty V] [Fintype Block] {S T t : ℕ} (A : ClassicalAdversary V Block S T)
    (ht : T + 2 * B ≤ t) : A.success B ≤ 8 * ((3 * (S + 1) * t ^ 2 : ℕ) / Fintype.card V) := by
  have square := Nat.mul_le_mul_left (S + 1) (Nat.le_self_pow two_ne_zero t)
  have scale {a b : ℕ} (le : a ≤ b) : (a / Fintype.card V : ℝ) ≤ b / Fintype.card V :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 le) (Nat.cast_nonneg _)
  refine success_le_of_old_edges A S.le_succ S.succ_ne_zero ht (Exceptional := fun _ => False) ?_ (fun _ _ _ => ?_)
    fun old small _ salt fresh => ?_
  · exact le_of_eq_of_le (by simp) (scale (a := (S + 1) * t) (by linarith [Nat.zero_le ((S + 1) * t ^ 2)]))
  · exact (Law.pr_eq_zero _ fun _ => id).trans_le (by positivity)
  have hit := hardToFind_answer (X := V × Block) t
    ((card_insert_le salt (tails old)).trans (Nat.succ_le_succ (card_image_le.trans small)))
  have repeats := hardToFind_related (X := V × Block) t (fun _ _ => Eq.symm) (p := 1 / Fintype.card V)
    (Law.ex_le_const _ fun u : V => ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq u)).le)
  refine (hit.or repeats).mono (fun _ _ collision => collision.hit_or_repeat fresh) ?_
  exact le_of_eq_of_le (by push_cast; ring) (scale (a := (S + 1) * t ^ 2 + t + t ^ 2)
    (by linarith [Nat.le_self_pow two_ne_zero t, Nat.zero_le (S * t ^ 2)]))

end ClassicalBounds

theorem classical_bound : ClassicalBound := by
  refine ⟨216, fun N M S T _ A => (ClassicalBounds.success_le_of_long A le_rfl).trans_eq ?_⟩
  rw [ZMod.card]
  push_cast
  ring

end AdviceCollisions
