import ShortCollisions.Attack.NearlyUniform
import Shared.Probability.Triangular
import Shared.LinearAlgebra.Estimates

/-!
# Collisions in a part of a permutation's output

The attack on the sponge must store, at the end of each chain, two inputs whose outputs have the same outer part. The chains depend
only on the inner parts. Given all of those, a vertex has such a collision with probability at least one half, unless all its edges
have the same head.
-/

noncomputable section
namespace ShortCollisions.Attack
open Fintype Equiv
open Function (Injective)

/-- The birthday bound, from below, for a part of the output. -/
theorem le_pr_parts_collide {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {part : X → Y} (even : law part = unif Y)
    (proper : 4 * card Y ≤ card X) {w : ℕ} {x : Fin w → X} (distinct : Injective x) (few : (w.choose 2 : ℝ) ≤ card Y) :
    w.choose 2 / card Y / 4 ≤ (unif (Perm X)).pr fun π => ¬Injective fun i => part (π (x i)) := by
  have pos : (0 : ℝ) < card Y := Nat.cast_pos.2 card_pos
  have independent := (close_perm_comp distinct).pr_le fun y => Injective fun i => part (y i)
  rw [pr_unif_comp (law_pi_unif fun _ : Fin w => even) Injective, law, Law.pr_map, card_fin] at independent
  have birthday := pr_unif_injective_le_exp (ι := Fin w) (α := Y)
  rw [card_fin] at birthday
  have switch : (w.choose 2 / card X : ℝ) ≤ w.choose 2 / (4 * card Y) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by exact_mod_cast proper)
  rw [mul_comm, ← div_div] at switch
  rw [Law.pr_not]
  linarith [Real.exp_neg_le_one_sub_half (div_nonneg (w.choose 2).cast_nonneg pos.le) ((div_le_one pos).2 few)]

variable {V G : Type} [Fintype V] [Fintype G]

/-- A permutation without a collision at `v` can be given one, by copying the outer part of the output at `x'` to that at `x`. This
can be undone, because the old outer part is the only one that is now missing. -/
theorem count_no_collision_le [DecidableEq V] [DecidableEq G] {H : V × G → V} {v : V} {x x' : G} (differ : H (v, x') ≠ H (v, x)) :
    (count fun π : Perm (G × V) => innerPart π = H ∧ Injective fun y => (π (y, v)).1) ≤
      count fun π : Perm (G × V) => innerPart π = H ∧ ¬Injective fun y => (π (y, v)).1 := by
  let copy (π : Perm (G × V)) : Perm (G × V) := swap (π (x, v)) ((π (x', v)).1, (π (x, v)).2) * π
  have ne : x' ≠ x := fun same => differ (by rw [same])
  have inner (π) : innerPart (copy π) = innerPart π := funext fun p => by
    simp only [innerPart, copy, Perm.mul_apply, swap_apply_def]
    split_ifs with h h <;> first | rfl | rw [h]
  have others {π : Perm (G × V)} (h : innerPart π = H ∧ Injective fun y => (π (y, v)).1) {y} (ne : y ≠ x) : copy π (y, v) = π (y, v) :=
    swap_apply_of_ne_of_ne (fun same => ne (h.2 (congrArg Prod.fst same))) fun same => by
      obtain rfl : y = x' := h.2 (Prod.ext_iff.1 same).1
      exact differ (h.1 ▸ (Prod.ext_iff.1 same).2)
  refine count_le_of_inj copy (fun π h => ⟨(inner π).trans h.1, fun inj => ne (inj ?_)⟩) fun π π' h h' same => ?_
  · simp only [others h ne]
    simp [copy]
  have agree {y} (ne : y ≠ x) : π (y, v) = π' (y, v) := by rw [← others h ne, same, others h' ne]
  have missing : π (x, v) = π' (x, v) := by
    obtain ⟨y, found⟩ := Finite.injective_iff_surjective.1 h'.2 (π (x, v)).1
    obtain rfl : y = x := not_not.1 fun ne => ne (h.2 ((congrArg Prod.fst (agree ne)).trans found))
    exact Prod.ext found.symm (congrFun (h.1.trans h'.1.symm) (v, y))
  simp only [copy, missing, agree ne] at same
  exact mul_left_cancel same

/-- A vertex that is chosen by the inner parts has a collision half of the time. -/
theorem le_pr_collision (Chosen : (V × G → V) → V → Prop) :
    ((law innerPart).pr fun H => ∃ v, Chosen H v ∧ ∃ x x', H (v, x') ≠ H (v, x)) ≤
      2 * (unif (Perm (G × V))).pr fun π => ∃ v, Chosen (innerPart π) v ∧ ¬Injective fun y => (π (y, v)).1 := by
  classical
  refine pr_le_of_fibres (fun H => H) innerPart zero_le_two fun H _ ⟨v, chosen, x, x', differ⟩ => ?_
  rw [law, Law.pr_map, pr_unif_eq_count, pr_unif_eq_count, ← mul_div_assoc, two_mul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have collides := count_mono (p := fun π : Perm (G × V) => innerPart π = H ∧ ¬Injective fun y => (π (y, v)).1)
    (q := fun π => innerPart π = H ∧ ∃ v, Chosen (innerPart π) v ∧ ¬Injective fun y => (π (y, v)).1)
    fun π h => ⟨h.1, v, h.1.symm ▸ chosen, h.2⟩
  exact (count_le_add fun π h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)).trans
    (add_le_add ((count_no_collision_le differ).trans collides) collides)

/-- It is very unlikely that all the edges from some vertex have the same head. -/
theorem NearlyUniform.pr_one_head_le {μ : Law (V × G → V)} (near : NearlyUniform μ) (blocks : 4 ≤ card G) (large : 16 ≤ card V) :
    (μ.pr fun H => ∃ e : V × V, ∀ x, H (e.1, x) = e.2) ≤ 1 / card V := by
  classical
  obtain ⟨four⟩ : Nonempty (Fin 4 ↪ G) := Function.Embedding.nonempty_of_card_le (by simpa using blocks)
  refine (μ.pr_exists_le_card_mul_const (p := (2 / card V) ^ 4) fun e => ?_).trans ?_
  · have size : (Finset.univ.image fun i => (e.1, four i)).card = 4 := by
      rw [Finset.card_image_of_injective _ fun _ _ same => four.injective (Prod.mk.inj same).2, Finset.card_univ, card_fin]
    have bound := near.pr_agree_le (fun _ => e.2) (size.le.trans (by omega))
    rw [size] at bound
    exact (μ.pr_mono fun H same => Finset.forall_mem_image.2 fun i _ => same (four i)).trans bound
  · have large : (16 : ℝ) ≤ card V := by exact_mod_cast large
    rw [card_prod, Nat.cast_mul]
    generalize (card V : ℝ) = n at large
    have pos : 0 < n := by linarith
    calc n * n * (2 / n) ^ 4 = 16 / n / n := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one pos).2 large) pos.le

end ShortCollisions.Attack
