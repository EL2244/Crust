import WalkingOut.Oracle.Construction.Walk

/-!
# The forest of one length is sparse (Section 10.3)

It has at most `2^w` nodes, and their labels have `4w` bits.
-/

noncomputable section
namespace WalkingOut.Oracle.Shape
open Complexity Cryptography Finset Forest
open scoped Classical
variable (P : Shape) (x : P.forest.Config) (S : Finset P.forest.Label)

/-! ## Counting nodes -/

/-- The cells that lead from the labels `S`. -/
def cellsOf : Finset P.forest.Cell := {c | P.forest.parent c ∈ S}

/-- A label has one cell for each of the `2^(κ + 1)` letters. -/
theorem card_cellsOf_le : #(P.cellsOf S) ≤ #S * 2 ^ (P.κ + 1) :=
  calc #(P.cellsOf S) ≤ #(S ×ˢ (univ : Finset (Bool × Str P.κ))) :=
        card_le_card_of_injOn (fun c => (P.forest.parent c, c.2.2)) (fun c mem => by simpa [cellsOf] using mem)
          fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ same => by simpa [and_assoc] using same
    _ = #S * 2 ^ (P.κ + 1) := by simp [pow_succ']

/-- The roots and the labels `S`. -/
def starts : Finset P.forest.Label := univ.image (Prod.map id .inl) ∪ S

theorem card_starts_le : #(P.starts S) ≤ (#S + 1) * 2 ^ (P.T + (P.R + 1)) :=
  calc #(P.starts S) ≤ (P.T + 1) * (P.R + 2) + #S :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
    _ ≤ 2 ^ P.T * 2 ^ (P.R + 1) + #S * 2 ^ (P.T + (P.R + 1)) :=
        add_le_add (Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (by positivity))
    _ = (#S + 1) * 2 ^ (P.T + (P.R + 1)) := by ring

/-- The labels with a clock below `j` that can be reached from them. -/
def reachedBefore (j : ℕ) : Finset P.forest.Label := {h | Reach S x h ∧ P.forest.clock h < j}

theorem reachedBefore_succ_subset (j : ℕ) :
    P.reachedBefore x S (j + 1) ⊆ P.starts S ∪ (P.cellsOf (P.reachedBefore x S j)).image (child x) := by
  intro h mem
  obtain ⟨path, early⟩ := (mem_filter_univ h).1 mem
  obtain ⟨_, c, root, -⟩ | given | ⟨c, rfl, above⟩ := path.inv
  · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(h.1, c), mem_univ _, Prod.ext rfl root.symm⟩))
  · exact mem_union_left _ (mem_union_right _ given)
  · have parent : P.forest.parent c ∈ P.reachedBefore x S j :=
      (mem_filter_univ _).2 ⟨above, Nat.lt_of_succ_lt_succ early⟩
    exact mem_union_right _ (mem_image_of_mem _ ((mem_filter_univ c).2 parent))

/-- Each tick of the clock multiplies their number by at most `2^(κ + 2)`. -/
theorem card_reachedBefore_le (j : ℕ) : #(P.reachedBefore x S j) ≤ #(P.starts S) * 2 ^ ((P.κ + 2) * j) := by
  induction j with
  | zero => simp [reachedBefore]
  | succ j ih =>
    calc #(P.reachedBefore x S (j + 1)) ≤ #(P.starts S) + #(P.starts S) * 2 ^ ((P.κ + 2) * j) * 2 ^ (P.κ + 1) := by
          grw [reachedBefore_succ_subset, card_union_le, card_image_le, card_cellsOf_le, ih]
      _ ≤ #(P.starts S) * (2 ^ ((P.κ + 2) * j) * 2 ^ (P.κ + 1)) + #(P.starts S) * 2 ^ ((P.κ + 2) * j) * 2 ^ (P.κ + 1) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = #(P.starts S) * 2 ^ ((P.κ + 2) * (j + 1)) := by ring

/-- **There are at most `2^w` nodes,** and as many again for each further starting point. -/
theorem card_reachable_le : #{c | Reach S x (P.forest.parent c)} ≤ (#S + 1) * 2 ^ P.w :=
  calc #{c | Reach S x (P.forest.parent c)} ≤ #(P.cellsOf (P.reachedBefore x S P.T)) :=
        card_le_card fun c mem => by simpa [cellsOf, reachedBefore] using mem
    _ ≤ (#S + 1) * 2 ^ (P.T + (P.R + 1)) * 2 ^ ((P.κ + 2) * P.T) * 2 ^ (P.κ + 1) := by
        grw [card_cellsOf_le, card_reachedBefore_le, card_starts_le]
    _ ≤ (#S + 1) * 2 ^ P.w := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by linarith [P.wide, P.κ.zero_le]))

/-! ## Labels are long -/

/-- A child has a given label with probability at most `2^(-s)`. -/
theorem pr_child_le (c : P.forest.Cell) (h : P.forest.Label) :
    ((unif (P.forest.Value c)).pr fun v => P.forest.childOf c v = h) ≤ 1 / 2 ^ P.s := by
  have string : ((unif (Str P.s × Str P.α)).pr fun v => v.1 = h.2.getRight?.getD 0) = 1 / 2 ^ P.s :=
    (pr_unif_fst (· = h.2.getRight?.getD 0)).trans (by simp [pr_unif_eq])
  exact (Law.pr_mono _ (by rintro v rfl; rfl)).trans_eq string

/-- The forest is sparse. -/
def sparse (B : ℕ) : P.forest.Sparse B ((B + 1) / 2 ^ P.w) where
  weight _ := 1 / 2 ^ (2 * P.w)
  weight_nonneg _ := by positivity
  pr_hit c h := (P.pr_child_le c h).trans (one_div_pow_le_one_div_pow_of_le one_le_two (by rw [s_eq]; omega))
  pr_collide c _ _ := (P.pr_child_le c _).trans_eq (by rw [s_eq]; ring)
  total x S few := by
    have nodes : (#{c | Reach S x (P.forest.parent c)} : ℝ) ≤ (B + 1) * 2 ^ P.w :=
      mod_cast (P.card_reachable_le x S).trans (by gcongr)
    calc _ = #{c | Reach S x (P.forest.parent c)} * (1 / 2 ^ (2 * P.w) : ℝ) := by simp
      _ ≤ (B + 1) * 2 ^ P.w * (1 / 2 ^ (2 * P.w)) := by gcongr
      _ = (B + 1) / 2 ^ P.w := by rw [pow_mul']; field_simp

end WalkingOut.Oracle.Shape
