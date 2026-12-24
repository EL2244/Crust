import Bisection.Rule.Branch

/-! # The min-sum rule is a local rule

The rule is two maps in a row, from the Gaussians to the labels and from the labels to the colors. Each is measurable,
commutes with the automorphisms of the tree and has a bounded radius. The letters on the edges play no part, since every
formula is symmetric in the arcs that enter a vertex. -/

namespace Bisection

/-! ## Measurability -/

@[fun_prop] theorem measurable_field (n : ℕ) (u : Vertex) (i : Fin 3) : Measurable fun Z => field Z n u i := by
  induction n generalizing u i with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_const.mul (measurable_pi_apply _)).add (measurable_const.mul ((ih _ _).add (ih _ _)))

@[fun_prop] theorem measurable_labelOf : Measurable labelOf :=
  .ite measurableSet_Iic measurable_const <| .ite measurableSet_Iic measurable_const <|
    .ite measurableSet_Iic measurable_const measurable_const

@[fun_prop] theorem measurable_labels (n : ℕ) : Measurable fun Z => labelsOf (field Z n) Z :=
  Measurable.of_eval fun _ => measurable_labelOf.fun_comp <|
    (Finset.measurable_fun_sum _ fun _ _ => measurable_field ..).add (measurable_const.mul (measurable_pi_apply _))

@[fun_prop] theorem measurable_message (k : ℕ) (u : Vertex) (i : Fin 3) : Measurable fun ℓ => message ℓ k u i := by
  induction k generalizing u i with
  | zero => exact measurable_const
  | succ k ih =>
    exact (Measurable.of_discrete (f := fun p : Label × ℤ × ℤ => Ψ p.1 p.2.1 p.2.2)).fun_comp
      ((measurable_pi_apply u).prodMk ((ih _ _).prodMk (ih _ _)))

@[fun_prop] theorem measurable_coloring (k : ℕ) : Measurable fun ℓ => coloring ℓ k :=
  Measurable.of_eval fun v =>
    (Measurable.of_discrete (f := fun p : Label × (Fin 3 → ℤ) => colorOf p.1 (p.2 0) (p.2 1) (p.2 2))).fun_comp
      ((measurable_pi_apply v).prodMk (Measurable.of_eval fun i => measurable_message k (v.step i) i))

/-! ## Symmetry -/

theorem Ψ_comm (l : Label) (a b : ℤ) : Ψ l a b = Ψ l b a := by
  cases l <;> simp only [Ψ, add_assoc, add_comm (max a 0), add_comm (max (-a) 0)]

theorem colorOf_comm (l : Label) (a b c : ℤ) : colorOf l a b c = colorOf l b a c := by
  cases l <;> simp only [colorOf, Ψ_comm _ b a, (List.Perm.swap (b + _) (a + _) _).countP_eq]

theorem colorOf_rotate (l : Label) (a b c : ℤ) : colorOf l a b c = colorOf l b c a := by
  have rotate (x y z : ℤ) : [x, y, z].Perm [y, z, x] := List.perm_append_comm (l₁ := [x])
  cases l <;> simp only [colorOf, Ψ_comm _ _ a, (rotate (a + _) _ _).countP_eq]

/-- The color of a vertex, with any one of its three edges put last. -/
theorem coloring_eq (ℓ : Vertex → Label) (k : ℕ) (v : Vertex) (i : Fin 3) :
    coloring ℓ k v = colorOf (ℓ v) (message ℓ k (v.step (i + 1)) (i + 1)) (message ℓ k (v.step (i + 2)) (i + 2))
      (message ℓ k (v.step i) i) :=
  match i with
  | 0 => colorOf_rotate ..
  | 1 => (colorOf_rotate ..).symm
  | 2 => rfl

/-- A permutation of the letters either keeps or exchanges the two letters that follow `i`. -/
theorem perm_other_letters (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    p (i + 1) = p i + 1 ∧ p (i + 2) = p i + 2 ∨ p (i + 1) = p i + 2 ∧ p (i + 2) = p i + 1 := by
  have distinct : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → b = a + 1 ∧ c = a + 2 ∨ b = a + 2 ∧ c = a + 1 := by decide
  apply distinct <;> apply p.injective.ne <;> omega

section
variable (γ : tree ≃g tree)

theorem field_map (Z : Site → ℝ) (n : ℕ) (u : Vertex) (i : Fin 3) :
    field (Z ∘ Site.map γ) n u i = field Z n (γ u) (turn γ u i) := by
  induction n generalizing u i with
  | zero => rfl
  | succ n ih =>
    simp only [field, ih, Function.comp_apply, Site.map_out, turn_step, map_step]
    obtain ⟨first, second⟩ | ⟨first, second⟩ := perm_other_letters (turn γ u) i
    · rw [first, second]
    · rw [first, second, add_comm (field ..)]

/-- The labels commute with automorphisms. -/
theorem labels_map (Z : Site → ℝ) (n : ℕ) :
    labelsOf (field (Z ∘ Site.map γ) n) (Z ∘ Site.map γ) = labelsOf (field Z n) Z ∘ γ := by
  funext v
  simp only [labelsOf, field_map, turn_step, map_step, Function.comp_apply, Site.map_vertex]
  rw [Equiv.sum_comp (turn γ v) fun i => field Z n ((γ v).step i) i]

theorem message_map (ℓ : Vertex → Label) (k : ℕ) (u : Vertex) (i : Fin 3) :
    message (ℓ ∘ γ) k u i = message ℓ k (γ u) (turn γ u i) := by
  induction k generalizing u i with
  | zero => rfl
  | succ k ih =>
    simp only [message, ih, Function.comp_apply, turn_step, map_step]
    obtain ⟨first, second⟩ | ⟨first, second⟩ := perm_other_letters (turn γ u) i
    · rw [first, second]
    · rw [first, second, Ψ_comm]

/-- The colors commute with automorphisms. -/
theorem coloring_map (ℓ : Vertex → Label) (k : ℕ) (v : Vertex) : coloring (ℓ ∘ γ) k v = coloring ℓ k (γ v) := by
  rw [coloring_eq _ k v 0, coloring_eq ℓ k (γ v) (turn γ v 0)]
  simp only [message_map, Function.comp_apply, turn_step, map_step]
  obtain ⟨first, second⟩ | ⟨first, second⟩ := perm_other_letters (turn γ v) 0
  · rw [first, second]
  · rw [first, second, colorOf_comm]

end

/-! ## The radius -/

theorem dependsOn_field (n : ℕ) (u : Vertex) (i : Fin 3) : DependsOn (field · n u i) {s | tree.dist u s.owner < n} := by
  intro Z Z' same
  induction n generalizing u i with
  | zero => rfl
  | succ n ih =>
    have behind (j) : field Z n (u.step j) j = field Z' n (u.step j) j :=
      ih _ j fun s near => same s ((u.dist_le_step_dist _ j).trans_lt (Nat.succ_lt_succ near))
    simp only [field, behind, same (.out u i) (by simp)]

/-- With `n` terms of the series, a label depends only on the variables within distance `n`. -/
theorem dependsOn_labels (n : ℕ) (v : Vertex) :
    DependsOn (fun Z => labelsOf (field Z n) Z v) {s | tree.dist v s.owner ≤ n} := fun Z Z' same => by
  have entering (j) : field Z n (v.step j) j = field Z' n (v.step j) j :=
    dependsOn_field n _ j fun s near => same s ((v.dist_le_step_dist _ j).trans near)
  simp only [labelsOf, entering, same (.vertex v) (by simp)]

theorem dependsOn_message (k : ℕ) (u : Vertex) (i : Fin 3) : DependsOn (message · k u i) {w | tree.dist u w < k} := by
  intro ℓ ℓ' same
  induction k generalizing u i with
  | zero => rfl
  | succ k ih =>
    have behind (j) : message ℓ k (u.step j) j = message ℓ' k (u.step j) j :=
      ih _ j fun w near => same w ((u.dist_le_step_dist _ j).trans_lt (Nat.succ_lt_succ near))
    simp only [message, behind, same u (by simp)]

/-- After `k` rounds, a color depends only on the labels within distance `k`. -/
theorem dependsOn_coloring (k : ℕ) (v : Vertex) : DependsOn (coloring · k v) {w | tree.dist v w ≤ k} :=
  fun ℓ ℓ' same => by
  have entering (j) : message ℓ k (v.step j) j = message ℓ' k (v.step j) j :=
    dependsOn_message k _ j fun w near => same w ((v.dist_le_step_dist _ j).trans near)
  simp only [coloring, entering, same v (by simp)]

/-- The rule with `n` terms of the series and `k` rounds is a local rule of radius `n + k`. -/
theorem isLocalRule_minSumRule (n k : ℕ) : IsLocalRule (n + k) (minSumRule n k) where
  measurable := (measurable_coloring k).fun_comp (measurable_labels n)
  commutes γ Z v := by simp only [minSumRule, labels_map, coloring_map]
  dependsOn v _ _ same := dependsOn_coloring k v fun w near => dependsOn_labels n w fun s near' =>
    same s ((v.dist_triangle w _).trans ((Nat.add_le_add near near').trans_eq (add_comm k n)))

end Bisection
