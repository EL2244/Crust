import FunctionInversion.Trees

/-!
# Collisions in a random function

The first theorem here, `plant_eq_collide`, is **the step of the proof that fails for permutations**. The rest of the
file shows that two decision trees rarely have more than one collision between them.
-/

noncomputable section
namespace FunctionInversion
open Finset Function

variable {U Y : Type} [DecidableEq U] [DecidableEq Y]

/-- **Equation (7.3).** Planting one uniform value at two points is the same as conditioning on a collision between
them. In a permutation, the right side would be 0. -/
theorem plant_eq_collide [Finite U] [Fintype Y] [Nonempty Y] {x x' : U} (ne : x ≠ x') (φ : (U → Y) → ℝ) :
    𝐄 g : U → Y, 𝐄 y : Y, φ (update (update g x y) x' y) = Fintype.card Y * 𝐄 g : U → Y, 𝟙[g x = g x'] * φ g :=
  calc 𝐄 g : U → Y, 𝐄 y : Y, φ (update (update g x y) x' y)
      = 𝐄 g : U → Y, φ (update g x' (g x)) := by
        simpa only [update_self] using ex_update x fun g => φ (update g x' (g x))
    _ = 𝐄 g : U → Y, ∑ y, 𝟙[g x = y] * φ (update g x' y) := by simp [ind_eq_ite]
    _ = Fintype.card Y * 𝐄 g : U → Y, 𝟙[g x = g x'] * φ g := by
        rw [← ex_update x' fun g => 𝟙[g x = g x'] * φ g]
        simp only [sum_eq_card_mul_ex_unif, Law.ex_const_mul, update_self, update_of_ne ne]

/-! ## Repeated values along one tree -/

/-- On `S`, the function `g` has at least `j` fewer values than points. -/
def Repeats (j : ℕ) (S : Finset U) (g : U → Y) : Prop := #(S.image g) + j ≤ #S

section
variable [Finite U] [Fintype Y] [Nonempty Y] (T : Tree U Y)

/-- Step `i` repeats a value with probability at most `i / |Y|`. -/
theorem Tree.pr_repeats_succ (i j : ℕ) :
    Pr[g : U → Y | Repeats (j + 1) (T.first (i + 1) g) g] ≤ Pr[g : U → Y | Repeats (j + 1) (T.first i g) g] +
      Pr[g : U → Y | Repeats j (T.first i g) g] * (i / Fintype.card Y) := by
  simp only [← ex_ind]
  rw [← (T.adaptive i).ex_piecewise, ← Law.ex_mul_const, ← Law.ex_add]
  refine Law.ex_mono _ fun f => ?_
  simp only [(T.next_determined i).on_piecewise (Subset.refl _)]
  have old (g : U → Y) : (T.first i f).image ((T.first i f).piecewise f g) = (T.first i f).image f :=
    image_congr fun _ => piecewise_eq_of_mem _ _ _
  by_cases dummy : T.first (i + 1) f = T.first i f
  · simp only [dummy, Repeats, old, Law.ex_const]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x, hx⟩ := (T.first_succ i f).resolve_left dummy
  have fresh : x ∉ T.first i f := fun h => dummy (hx.trans (insert_eq_of_mem h))
  calc 𝐄 g : U → Y, 𝟙[Repeats (j + 1) (T.first (i + 1) f) ((T.first i f).piecewise f g)]
      ≤ 𝐄 g : U → Y,
          (𝟙[Repeats (j + 1) (T.first i f) f] + 𝟙[Repeats j (T.first i f) f ∧ g x ∈ (T.first i f).image f]) := by
        refine Law.ex_mono _ fun g => ind_le_add ?_
        simp only [Repeats, hx, image_insert, old, piecewise_eq_of_notMem _ _ _ fresh, card_insert_of_notMem fresh]
        by_cases seen : g x ∈ (T.first i f).image f
        · rw [insert_eq_of_mem seen]; exact fun h => .inr ⟨by omega, seen⟩
        · rw [card_insert_of_notMem seen]; exact fun h => .inl (by omega)
    _ = 𝟙[Repeats (j + 1) (T.first i f) f] +
          𝟙[Repeats j (T.first i f) f] * (#((T.first i f).image f) / Fintype.card Y) := by
        simp only [ind_and, Law.ex_add, Law.ex_const, Law.ex_const_mul]
        rw [ex_ind, unif_fun, Law.pr_pi_apply (fun _ => unif Y) x (· ∈ (T.first i f).image f), pr_unif_mem]
    _ ≤ _ := by
        have := (card_image_le (f := f)).trans (T.card_first i f)
        gcongr

/-- The birthday bound for `j` repetitions among `i` adaptive queries. -/
theorem Tree.pr_repeats : ∀ i j : ℕ, Pr[g : U → Y | Repeats j (T.first i g) g] ≤ ((i : ℝ) ^ 2 / Fintype.card Y) ^ j
  | _, 0 => (Law.pr_le_one _ _).trans_eq (pow_zero _).symm
  | 0, j + 1 => by simp [Repeats]
  | i + 1, j + 1 => by
    have more := Tree.pr_repeats i (j + 1)
    have fewer := Tree.pr_repeats i j
    refine (T.pr_repeats_succ i j).trans ?_
    generalize Fintype.card Y = n at more fewer ⊢
    calc _ ≤ ((i : ℝ) ^ 2 / n) ^ (j + 1) + ((i : ℝ) ^ 2 / n) ^ j * (i / n) :=
          add_le_add more (mul_le_mul_of_nonneg_right fewer (by positivity))
      _ = ((i : ℝ) ^ 2 / n) ^ j * (i * (i + 1) / n) := by ring
      _ ≤ (((i : ℝ) + 1) ^ 2 / n) ^ j * ((i + 1) * (i + 1) / n) := by gcongr <;> linarith only
      _ = _ := by push_cast; ring

end

/-! ## Collisions between two trees -/

/-- Run `T` for `d` steps, and then run `T'`. -/
def Tree.append (T : Tree U Y) (d : ℕ) (T' : Tree U Y) : Tree U Y where
  first i g := T.first (min i d) g ∪ T'.first (i - d) g
  first_zero g := by simp
  first_succ i g := by
    rcases lt_or_ge i d with early | late
    · simpa only [min_eq_left early.le, min_eq_left (Nat.add_one_le_of_lt early), Nat.sub_eq_zero_of_le early.le,
        Nat.sub_eq_zero_of_le (Nat.add_one_le_of_lt early), Tree.first_zero, union_empty] using T.first_succ i g
    · rw [min_eq_right late, min_eq_right (Nat.le_add_right_of_le late), Nat.sub_add_comm late]
      obtain e | ⟨x, e⟩ := T'.first_succ (i - d) g <;> rw [e]
      exacts [.inl rfl, .inr ⟨x, union_insert ..⟩]
  next_determined i f g agree := by
    have left := fun x hx => agree x (mem_union_left _ hx)
    dsimp only
    rcases lt_or_ge i d with early | late
    · rw [min_eq_left early.le] at left
      simp only [min_eq_left (Nat.add_one_le_of_lt early), Nat.sub_eq_zero_of_le (Nat.add_one_le_of_lt early),
        Tree.first_zero, T.next_determined i f g left]
    · rw [min_eq_right late] at left
      rw [min_eq_right (Nat.le_add_right_of_le late), Nat.sub_add_comm late, T.adaptive d f g left,
        T'.next_determined _ f g fun x hx => agree x (mem_union_right _ hx)]

/-- A *collision* of `A` and `B` is a pair of points with equal values, one of them only in `A` and the other only in
`B`. -/
def collisions (A B : Finset U) (g : U → Y) : Finset (U × U) := ((A \ B) ×ˢ (B \ A)).filter fun p => g p.1 = g p.2

theorem card_collisions (A B : Finset U) (g : U → Y) : #(collisions A B g) ≤ #A * #B :=
  (card_le_card ((filter_subset _ _).trans (product_subset_product sdiff_subset sdiff_subset))).trans_eq
    (card_product A B)

/-- Two collisions cost two values, even if they share a point. -/
theorem repeats_of_collisions {A B : Finset U} {g : U → Y} (h : 1 < #(collisions A B g)) : Repeats 2 (A ∪ B) g := by
  -- It is enough to find two points that can be removed without losing a value.
  have spare (D : Finset U) (two : #D = 2) (sub : D ⊆ A ∪ B) (twin : ∀ x ∈ D, ∃ x' ∈ (A ∪ B) \ D, g x' = g x) :
      Repeats 2 (A ∪ B) g := by
    have values : (A ∪ B).image g ⊆ ((A ∪ B) \ D).image g := image_subset_iff.2 fun x hx =>
      mem_image.2 (if hD : x ∈ D then twin x hD else ⟨x, mem_sdiff.2 ⟨hx, hD⟩, rfl⟩)
    rw [Repeats, ← card_sdiff_add_card_eq_card sub, two]
    exact Nat.add_le_add_right ((card_le_card values).trans card_image_le) 2
  obtain ⟨⟨x, x'⟩, hx, ⟨z, z'⟩, hz, ne⟩ := one_lt_card.1 h
  simp only [collisions, mem_filter, mem_product, mem_sdiff] at hx hz
  simp only [subset_iff, mem_sdiff, mem_union] at spare
  by_cases same : x = z
  · refine spare {x', z'} (card_pair (by grind)) ?_ ?_ <;> simp only [mem_insert, mem_singleton] <;> grind
  · refine spare {x, z} (card_pair same) ?_ ?_ <;> simp only [mem_insert, mem_singleton] <;> grind

/-- Two trees of depth `d` have two collisions with probability at most `(2 d) ^ 4 / |Y| ^ 2`. -/
theorem Tree.pr_two_collisions [Finite U] [Fintype Y] [Nonempty Y] (T T' : Tree U Y) (d : ℕ) :
    Pr[g : U → Y | 1 < #(collisions (T.first d g) (T'.first d g) g)] ≤ ((2 * d : ℝ) ^ 2 / Fintype.card Y) ^ 2 := by
  refine le_trans (Law.pr_mono _ fun g h => ?_) (((T.append d T').pr_repeats (d + d) 2).trans_eq (by push_cast; ring))
  simpa [Tree.append] using repeats_of_collisions h

end FunctionInversion
