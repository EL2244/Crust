import AndGates.Background.Subspaces

/-!
# Cutting a subspace by one dimension

`cut u v U` is the kernel in `U` of the first of the linear forms `u, v, x₁, …, x_q` that does not vanish on `U`.
-/

noncomputable section

namespace AndGates.Average

open LinearMap Module

variable {q : ℕ}

/-- The linear forms on strings of `q` bits. -/
abbrev Form (q : ℕ) := Vec q →ₗ[𝔽₂] 𝔽₂

open Classical in
/-- The kernel in `U` of the first form in a list that does not vanish on `U`. -/
def cutBy (U : Submodule 𝔽₂ (Vec q)) : List (Form q) → Submodule 𝔽₂ (Vec q)
  | [] => U
  | l :: rest => if U ≤ ker l then cutBy U rest else U ⊓ ker l

/-- The coordinates are appended to `u` and `v`, so that the dimension always drops. -/
def cut (u v : Form q) (U : Submodule 𝔽₂ (Vec q)) : Submodule 𝔽₂ (Vec q) := cutBy U (u :: v :: List.ofFn fun i => proj i)

variable {U V : Submodule 𝔽₂ (Vec q)} {u v u' v' : Form q}

theorem cutBy_le (forms : List (Form q)) : cutBy U forms ≤ U := by
  fun_induction cutBy U forms <;> simp [*]

theorem cutBy_le_ker (l : Form q) (rest : List (Form q)) : cutBy U (l :: rest) ≤ ker l := by
  rw [cutBy]
  split_ifs with h
  exacts [(cutBy_le rest).trans h, inf_le_right]

theorem cutBy_mono (le : U ≤ V) (forms : List (Form q)) : cutBy U forms ≤ cutBy V forms := by
  fun_induction cutBy V forms with
  | case1 => exact le
  | case2 l rest h ih => rwa [cutBy, ite_eq_left (le.trans h)]
  | case3 l rest h => exact le_inf ((cutBy_le _).trans le) (cutBy_le_ker l rest)

theorem finrank_cutBy (forms : List (Form q)) (separate : ∀ a ∈ U, (∀ l ∈ forms, l a = 0) → a = 0) :
    finrank 𝔽₂ (cutBy U forms) = finrank 𝔽₂ U - 1 := by
  induction forms with
  | nil =>
    obtain rfl : U = ⊥ := U.eq_bot_iff.2 fun a ha => separate a ha nofun
    rw [cutBy, finrank_bot]
  | cons l rest ih =>
    by_cases h : U ≤ ker l
    · rw [cutBy, ite_eq_left h]
      exact ih fun a ha zero => separate a ha (List.forall_mem_cons.2 ⟨h ha, zero⟩)
    · rw [cutBy, ite_eq_right h]
      have := finrank_le_finrank_inf_ker U l
      have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 h)
      omega

theorem cut_le : cut u v U ≤ U := cutBy_le _

theorem cut_mono (le : U ≤ V) : cut u v U ≤ cut u v V := cutBy_mono le _

theorem finrank_cut : finrank 𝔽₂ (cut u v U) = finrank 𝔽₂ U - 1 :=
  finrank_cutBy _ fun _ _ zero => funext fun i => zero (proj i) (by simp)

theorem cut_le_ker_left : cut u v U ≤ ker u := cutBy_le_ker ..

/-- If `u` vanishes already, the cut is spent on `v`. -/
theorem cut_le_ker_right (h : U ≤ ker u) : cut u v U ≤ ker v := by
  rw [cut, cutBy, ite_eq_left h]
  exact cutBy_le_ker _ _

/-- The cut depends only on the restrictions of `u` and `v` to `U`. -/
theorem cut_congr (hu : ∀ a ∈ U, u a = u' a) (hv : ∀ a ∈ U, v a = v' a) : cut u v U = cut u' v' U := by
  have same {l l' : Form q} (h : ∀ a ∈ U, l a = l' a) : U ⊓ ker l = U ⊓ ker l' := by
    ext a
    simp +contextual [h]
  simp only [cut, cutBy, ← inf_eq_left, same hu, same hv]

end AndGates.Average
