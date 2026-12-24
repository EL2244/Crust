import OneKey.OnePermutation.Merge

/-!
# Most completions are harmless

The choices of a completion are nearly uniform, and most values lie in small trees of weight 0. So a completion rarely
visits a tree twice, and on average it adds little load.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset

variable {r A : ℕ} {X V L : Type} [Fintype X] [Nonempty X]

theorem length_of_mem_draw {m : ℕ} {us : List X} (h : us ∈ (draw X m).support) : us.length = m := by
  induction m generalizing us with
  | zero => simpa [draw] using h
  | succ m ih =>
    obtain ⟨u, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨us, rest, rfl⟩ := Law.mem_support_map.1 h
    rw [List.length_cons, ih rest]

theorem pr_draw_succ (m : ℕ) (F : List X → Prop) :
    (draw X (m + 1)).pr F = (draw X m).ex fun us => (unif X).pr fun u => F (u :: us) :=
  Law.pr_prod' (unif X) (draw X m) fun p => F (p.1 :: p.2)

namespace State

variable [DecidableEq X] [DecidableEq L] {c : Rounds r X V} {E : Finset (X × X)}

/-- We charge a completion for the load that it adds, and give it up altogether if it is not admissible. -/
def penalty (S : State c E L A) (base price : ℝ) (x : X) (us : List X) : ℝ :=
  price * S.growth base us + if ¬((x :: us).map S.treeOf).Nodup then 1 else 0

variable {S : State c E L A} {base price Y : ℝ}

theorem ex_growth_le (one : 1 ≤ base) (hY : ∑ u, (S.load base u - 1) ≤ Y) (sparse : Y ≤ Fintype.card X) (m : ℕ) :
    (draw X m).ex (S.growth base) ≤ (2 ^ m - 1) * (Y / Fintype.card X) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have mean : ((unif X).ex fun u => S.load base u - 1) ≤ Y / Fintype.card X := by
    rw [ex_unif]
    gcongr
  induction m with
  | zero => simp [draw, growth]
  | succ m ih =>
    have cons (u : X) (us : List X) :
        S.growth base (u :: us) = (S.load base u - 1) * (1 + S.growth base us) + S.growth base us := by
      simp only [growth, load, List.map_cons, List.sum_cons, pow_add]
      ring
    simp only [draw, Law.ex_bind, Law.ex_map, cons, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const]
    have := mul_le_of_le_one_left ((draw X m).ex_nonneg _ (S.growth_nonneg one)) (mean.trans ((div_le_one hN).2 sparse))
    rw [pow_succ]
    linarith

theorem Light.pr_revisit_le (light : S.Light) (x : X) (m : ℕ) :
    ((draw X m).pr fun us => ¬((x :: us).map S.treeOf).Nodup) ≤ m ^ 2 * (sizeBound r A / Fintype.card X) := by
  have nonneg : (0 : ℝ) ≤ sizeBound r A / Fintype.card X := by positivity
  induction m with
  | zero => simp [draw, Law.pr_pure]
  | succ m ih =>
    have hit (us : List X) (hus : us ∈ (draw X m).support) :
        ((unif X).pr fun u => ¬((x :: u :: us).map S.treeOf).Nodup) ≤
          (if ¬((x :: us).map S.treeOf).Nodup then 1 else 0) + (m + 1) * (sizeBound r A / Fintype.card X) := by
      by_cases apart : ((x :: us).map S.treeOf).Nodup
      · rw [ite_eq_right (not_not.2 apart), zero_add]
        calc _ ≤ (unif X).pr fun u => ∃ T ∈ ((x :: us).map S.treeOf).toFinset, S.treeOf u = T :=
              Law.pr_mono _ fun u again => ⟨_, List.mem_toFinset.2 (not_not.1 fun fresh =>
                again ((List.Perm.swap _ _ _).nodup_iff.2 (List.nodup_cons.2 ⟨fresh, apart⟩))), rfl⟩
          _ ≤ #((x :: us).map S.treeOf).toFinset * (sizeBound r A / Fintype.card X) :=
              Law.pr_exists_mem_le_card_mul _ _ fun T _ => by
                rw [pr_unif]
                exact div_le_div_of_nonneg_right (Nat.cast_le.2 (light.card_le T)) (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
                have := List.toFinset_card_le ((x :: us).map S.treeOf)
                rw [List.length_map, List.length_cons, length_of_mem_draw hus] at this
                exact_mod_cast this) nonneg
      · rw [ite_eq_left apart]
        exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [pr_draw_succ]
    refine (Law.ex_mono_support _ hit).trans ?_
    rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, Nat.cast_succ]
    linarith [mul_nonneg m.cast_nonneg nonneg]

theorem Light.routeSum_penalty_le (light : S.Light) (one : 1 ≤ base) (hY : ∑ u, (S.load base u - 1) ≤ Y)
    (sparse : Y ≤ Fintype.card X) (hprice : 0 ≤ price) {e : X × X} (he : e ∈ S.todo) :
    (routeSum c.link S.known e.1 r e.2 fun l => S.penalty base price e.1 (choices l)) ≤
      2 * r * 2 ^ r * (price * 2 ^ r * Y + r ^ 2 * sizeBound r A) / Fintype.card X ^ 2 := by
  have nonneg : 0 ≤ Y := (sum_nonneg fun u _ => sub_nonneg.2 (one_le_pow₀ one)).trans hY
  have penalty_nonneg (us : List X) : 0 ≤ S.penalty base price e.1 us :=
    add_nonneg (mul_nonneg hprice (S.growth_nonneg one us)) (by split_ifs <;> norm_num)
  have each (m : ℕ) (hm : m ∈ range r) : 2 ^ m * (draw X m).ex (S.penalty base price e.1) ≤
      2 ^ r * (price * (2 ^ r * (Y / Fintype.card X)) + r ^ 2 * (sizeBound r A / Fintype.card X)) := by
    have le := (mem_range.1 hm).le
    have pow_le : (2 : ℝ) ^ m ≤ 2 ^ r := pow_le_pow_right₀ one_le_two le
    refine mul_le_mul pow_le ?_ (Law.ex_nonneg _ _ penalty_nonneg) (by positivity)
    unfold penalty
    rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left ((ex_growth_le one hY sparse m).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hprice) ((light.pr_revisit_le e.1 m).trans (by gcongr))
  calc _ ≤ routeSum c.link S.known e.1 r e.2 fun l => if l = [] then 0 else S.penalty base price e.1 (choices l) :=
        routeSum_mono S.partialPerm fun l route => (ite_eq_right (Completion.ne_nil ⟨he, route⟩)).ge
    _ ≤ _ := routeSum_choices_le S.partialPerm (by have := S.room; omega) penalty_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum each) (by positivity)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

end State
end OneKey.OnePermutation
