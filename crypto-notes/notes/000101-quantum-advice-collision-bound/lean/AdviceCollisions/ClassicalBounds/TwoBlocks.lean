import AdviceCollisions.ClassicalBounds.OldEdges
import AdviceCollisions.Statements
import Shared.LinearAlgebra.Logb

/-!
# The classical bound for two blocks (Akshima, Cash, Drucker and Wee)

The earlier runs have seen about `S T` edges, but with two blocks it is not enough to reach one of these. A run must either reach
one of about `S + T` targets, or find two new edges whose heads meet. Each has probability about `(S + T) T / N`. Here
"about" hides a logarithm.
-/

noncomputable section
namespace AdviceCollisions
open Finset

namespace ClassicalBounds
variable {V Block : Type} [Fintype V] [DecidableEq V] [Fintype Block] [DecidableEq Block] {old new : Finset (Edge V Block)}
  {salt : V} {S T k t j L : ℕ}

/-- **The ways to win with two blocks.** The first edge of each walk is new, and we go through the cases for the second edges. -/
theorem HasCollision.hit_or_meet (fresh : salt ∉ tails old) (h : HasCollision 2 salt (old ∪ new)) :
    (∃ e ∈ new, e.2 ∈ insert salt (targets old)) ∨ ∃ e ∈ new, ∃ e' ∈ new, e ≠ e' ∧ Meet old e.2 e'.2 := by
  by_contra! neither
  have first_new (m v) : ((salt, m), v) ∉ old := fun mem => fresh (mem_image.2 ⟨_, mem, rfl⟩)
  have misses (x v) (mem : (x, v) ∈ new) : v ≠ salt ∧ ∀ m w, ((v, m), w) ∈ old → w ≠ v ∧ ∀ m', m' ≠ m → ((v, m'), w) ∉ old := by
    simpa [targets] using neither.1 _ mem
  have apart (x x' v v' w) (mem : (x, v) ∈ new) (mem' : (x', v') ∈ new) (left : v ∈ behind old w) (right : v' ∈ behind old w) :
      x = x' ∧ v = v' := Prod.mk.inj (not_imp_not.1 (neither.2 _ mem _ mem') ⟨w, left, right⟩)
  have stay (v) : v ∈ behind old v := mem_insert_self _ _
  have step (v m w) (mem : ((v, m), w) ∈ old) : v ∈ behind old w :=
    mem_insert_of_mem (mem_image.2 ⟨_, mem_filter.2 ⟨mem, rfl⟩, rfl⟩)
  have short {message : List Block} (length : 1 ≤ message.length ∧ message.length ≤ 2) :
      (∃ a, message = [a]) ∨ ∃ a b, message = [a, b] := by
    rcases message with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at length ⊢
  obtain ⟨m, m', w, different, first, second, left, right⟩ := h
  clear neither fresh
  obtain ⟨a, rfl⟩ | ⟨a, b, rfl⟩ := short first <;> obtain ⟨a', rfl⟩ | ⟨a', b', rfl⟩ := short second <;>
    simp only [IsWalk, mem_union, first_new, false_or, exists_eq_right] at left right <;> clear short first second <;> grind

variable [Nonempty V]

/-- One run, against `k t` old edges that have few targets and few claws. -/
theorem hardToFind_two_blocks (fresh : salt ∉ tails old) (targets_lt : #(targets old) < 2 * k)
    (claws_le : claws old ≤ L * (k * t) + k ^ 2) (t_le : t ≤ k) (tL_le : t * L ≤ k) (few : k * t ≤ Fintype.card V) :
    HardToFind t (fun new => HasCollision 2 salt (old ∪ new)) (10 * (k * t / Fintype.card V)) := by
  have hit := hardToFind_answer (X := V × Block) t ((card_insert_le salt (targets old)).trans targets_lt)
  have meet := hardToFind_related (X := V × Block) t (Related := Meet old) (fun _ _ => Exists.imp fun _ => And.symm)
    (pr_meet_le old claws_le)
  refine (hit.or meet).mono (fun _ _ collision => collision.hit_or_meet fresh) ?_
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  generalize Fintype.card V = N at few pos
  have count : 2 * k * t * N + t ^ 2 * (N + 3 * (L * (k * t) + k ^ 2)) ≤ 10 * (k * t) * N := by
    linarith [Nat.mul_le_mul_right (t * N) t_le, Nat.mul_le_mul_right (k * t ^ 2) tL_le, Nat.mul_le_mul_right (k * t) few,
      Nat.zero_le (k * t * N)]
  calc _ = (2 * k * t * N + t ^ 2 * (N + 3 * (L * (k * t) + k ^ 2)) : ℝ) / N ^ 2 := by push_cast; field_simp
    _ ≤ 10 * (k * t) * N / N ^ 2 := div_le_div_of_nonneg_right (by exact_mod_cast count) (sq_nonneg _)
    _ = _ := by field_simp

/-- The bound from `j L` runs of `t` queries, where `j` is about `S + T` and `L` is about `lg N`. -/
theorem success_le_of_two_blocks (A : ClassicalAdversary V Block S T) (ht : T + 4 ≤ t) (S_le : S ≤ j) (t_le : t ≤ j)
    (L_pos : 0 < L) (hL : Fintype.card V ≤ 2 ^ L) : A.success 2 ≤ 8 * (10 * ((j * L : ℕ) * t / Fintype.card V)) := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rcases le_total (Fintype.card V) (j * L * t) with many | few
  · have trivial : (1 : ℝ) ≤ (j * L : ℕ) * t / Fintype.card V := (one_le_div pos).2 (by exact_mod_cast many)
    exact Law.ex_le_const _ fun _ => (Law.pr_le_one _ _).trans (by linarith)
  have j_le : j ≤ j * L := Nat.le_mul_of_pos_right j L_pos
  have runs_pos : j * L ≠ 0 := by omega
  have between {d : ℕ} (le : d ≤ j * L) :
      0 ≤ 3 * t * (d / Fintype.card V : ℝ) ∧ t * (d / Fintype.card V : ℝ) ≤ (j * L : ℕ) * t / Fintype.card V :=
    ⟨mul_nonneg (by positivity) (div_nonneg d.cast_nonneg pos.le), by rw [← mul_div_assoc, mul_comm]; gcongr⟩
  obtain ⟨⟨first_nonneg, first_le⟩, second_nonneg, second_le⟩ := And.intro (between (t_le.trans j_le)) (between j_le)
  have rare := (few_targets (V := V) (Block := Block) (t := t) (j * L) (by omega)).or
    (few_claws t (j_le.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans few)) hL)
  refine success_le_of_old_edges A (S_le.trans j_le) runs_pos ht (by linarith) (rare.mono (fun _ _ => id) ?_)
    fun old _ typical salt fresh => ?_
  · exact (pow_add_pow_le first_nonneg (by linarith) runs_pos).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · exact hardToFind_two_blocks fresh (not_le.1 (not_or.1 typical).1) (not_lt.1 (not_or.1 typical).2) (t_le.trans j_le)
      (Nat.mul_le_mul_right L t_le) few

end ClassicalBounds

theorem classical_two_block_bound : ClassicalTwoBlockBound := by
  refine ⟨4000, fun N M S T _ hN hT A => ?_⟩
  have le_pow := Nat.le_pow_clog one_lt_two N
  have four_le : 4 ≤ Nat.clog 2 N := (Nat.pow_le_pow_iff_right one_lt_two).1 (hN.trans le_pow)
  have rounded : Nat.clog 2 N ≤ 2 * Real.logb 2 N := by
    rify at four_le
    linarith [Real.clog_two_lt_logb_add_one N]
  calc _ ≤ _ := ClassicalBounds.success_le_of_two_blocks A (t := 5 * T) (j := 5 * (S + T)) (L := Nat.clog 2 N)
        (by omega) (by omega) (by omega) (by omega) (by rwa [ZMod.card])
    _ = 2000 * Nat.clog 2 N * ((S + T) * T / N) := by rw [ZMod.card]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end AdviceCollisions
