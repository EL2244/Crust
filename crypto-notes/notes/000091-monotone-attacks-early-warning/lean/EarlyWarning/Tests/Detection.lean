import EarlyWarning.Tests.Convexity

/-!
# Families of a monotone attack live on (Theorem 6.5, for a fixed `ρ`)

Extend a tree to the complete tree, in which every node has children, solved or not. If a node of the last generation lies in
`S(ρ)`, then the tree is marked. The probability of this is smallest for the attack that survives each error independently.
-/

noncomputable section
namespace EarlyWarning.Tests

variable {Ω Setup Input Output : Type} [Finite Ω] [Nonempty Ω] {S : Set (List Ω)}

open scoped Classical in
/-- The probability that the complete subtree of `x` has a node of `S` in the last generation. -/
def reaches (S : Set (List Ω)) : List Generation → (x : List Ω) → ℝ
  | [], x => if x ∈ S then 1 else 0
  | gen :: later, x => 1 - (1 - (child gen x).ex (reaches S later)) ^ gen.branching

theorem reaches_mem_Icc (S : Set (List Ω)) (generations : List Generation) (x : List Ω) :
    0 ≤ reaches S generations x ∧ reaches S generations x ≤ 1 := by
  induction generations generalizing x with
  | nil => rw [reaches]; split_ifs <;> norm_num
  | cons gen later ih =>
    have miss := sub_nonneg.2 ((child gen x).ex_le_const fun y => (ih y).2)
    exact ⟨sub_nonneg.2 (pow_le_one₀ miss (sub_le_self 1 ((child gen x).ex_nonneg _ fun y => (ih y).1))),
      sub_le_self 1 (pow_nonneg miss _)⟩

/-- If a node lies in `S`, then so do its ancestors. -/
theorem reaches_eq_zero (closed : DownwardClosed S) (generations : List Generation) {x : List Ω} (hx : x ∉ S) :
    reaches S generations x = 0 := by
  induction generations generalizing x with
  | nil => exact ite_eq_right hx
  | cons gen later ih => simp [reaches, child, ih (mt closed.mem_of_append hx)]

/-- **Step 1.** Let `x` be completed to a list of `t` errors in `S` with probability `2 ^ (-σ)`. Then its subtree reaches the
last generation with probability at least `Γ_ℓ(σ / (t - v_ℓ))`. -/
theorem survival_le_reaches (closed : DownwardClosed S) {v m : ℕ} {generations : List Generation} (h : Admissible v generations)
    {x : List Ω} (length : x.length = v) (total : v + m = t) (pos : 0 < density (completions S x) m) :
    survival (rate (completions S x) m) v generations ≤ reaches S generations x := by
  induction h generalizing x m with
  | nil => rw [survival, reaches, ite_eq_left (closed.mem_of_density_pos pos)]
  | @cons v gen later le admissible ih =>
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le le
    have short := admissible.lt
    obtain ⟨m, rfl⟩ : ∃ m', m = b + m' := ⟨m - b, by omega⟩
    have convex := decaysGently_survival admissible
    rw [show (t : ℝ) - gen.errors = m by rw [← total, hb]; push_cast; ring] at convex
    have one_child := convex.le_ex_next_errors (G := fun z => reaches S later (x ++ z)) (by omega)
      (closed.reorderable.completions x) pos (fun _ => (reaches_mem_Icc ..).1) fun z hz => by
        rw [← show completions S (x ++ z) = completions (completions S x) z from Language.leftQuotient_append S x z]
        exact ih (by rw [List.length_append, length, hz, hb]) (by omega)
    have miss := sub_nonneg.2 ((child gen x).ex_le_const fun y => (reaches_mem_Icc S later y).2)
    refine sub_le_sub_left (pow_le_pow_left₀ miss (sub_le_sub_left ?_ 1) _) 1
    rwa [child, show gen.errors - x.length = b by omega, show (gen.errors : ℝ) - v = b by rw [hb]; push_cast; ring]

/-- A tree stays unmarked only if none of its present parents has a descendant in `S` in the last generation. -/
theorem unmarked_le {P : Problem Ω Setup Input Output} {A : Input → Output} {ρ : Setup} (closed : DownwardClosed S)
    (solves : ∀ x ∈ S, P.Solves A ρ x) {generations : List Generation} (last : generations.getLast?.map (·.threshold) = some 0)
    (parents : List (List Ω)) :
    1 - warns (P.grow ρ generations parents) A ≤ (parents.map fun x => 1 - reaches S generations x).prod := by
  induction generations generalizing parents with
  | nil => cases last
  | cons gen later ih =>
    have independent : (parents.map fun x => 1 - reaches S (gen :: later) x).prod =
        (gen.children parents).ex fun nodes => (nodes.map fun y => 1 - reaches S later y).prod := by
      simp only [ex_children_prod, reaches, sub_sub_cancel, Law.ex_sub, Law.ex_const]
    have only_solved (nodes : List (List Ω)) : (nodes.map fun y => 1 - reaches S later y).prod =
        ((solvedAmong P A ρ nodes).map fun y => 1 - reaches S later y).prod := by
      induction nodes with
      | nil => rfl
      | cons y nodes ih =>
        by_cases h : P.Solves A ρ y
        · simp [solvedAmong, h, ih]
        · simp [solvedAmong, h, ih, reaches_eq_zero closed later (mt (solves y) h)]
    rw [independent, warns_grow, sub_le_iff_le_add, ← Law.ex_add]
    refine Law.const_le_ex _ fun nodes => ?_
    rw [only_solved]
    generalize solvedAmong P A ρ nodes = solved
    split_ifs with marked
    · exact le_add_of_nonneg_left
        (List.prod_nonneg (List.forall_mem_map.2 fun y _ => sub_nonneg.2 (reaches_mem_Icc S later y).2))
    cases later with
    | nil =>
      have zero : gen.threshold = 0 := Option.some.inj last
      obtain rfl : solved = [] := by simpa [zero] using marked
      simp
    | cons => exact sub_le_iff_le_add.1 (ih (by rwa [List.getLast?_cons_cons] at last) solved)

end EarlyWarning.Tests
