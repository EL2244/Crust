import DegreeFalls.Curve.Duality
import DegreeFalls.Regularity.BaseChange
import DegreeFalls.Regularity.Rename

/-!
# The binary forms (Section 6.3)

Write the product `xₚ yₚ` as a polynomial `∑ fⱼ tʲ` of degree less than `N` in the value `t = φ_z(p)`. For conjugate
points the coefficients `fⱼ` are binary bilinear forms that do not depend on `p`. Our example consists of the `fⱼ` with
`j ≥ w`. They are a binary basis of the paper's space of forms `∑ gₚ xₚ yₚ`, with `g` in a Reed–Solomon code.

Since `zₚ = ∑ zⱼ tʲ` with `j < w`, the `N` regular forms `xₚ yₚ + ζ zₚ` are combinations of the `N` forms `fⱼ + ζ zⱼ`,
where `zⱼ = 0` for `j ≥ w`. So these are regular too, and our forms are among them.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset Λ

variable {K : Type} [Field K] [Algebra 𝔽₂ K] {size k : Colour → ℕ} {P : Finset K} {M a b : ℕ}
  {f : Bilinears (size .z + M) (size .x) (size .y)} {ζ : K}

/-- The variables `x` and `y` among those of all three colours. -/
private def embed (size : Colour → ℕ) : Fin (size .x) ⊕ Fin (size .y) → Coloured size
  | .inl i => ⟨.x, i⟩
  | .inr i => ⟨.y, i⟩

/-- The variable `zⱼ`, or `0` if `j ≥ w`. -/
private def check (size : Colour → ℕ) : Fin (size .z + M) → Λ K (Coloured size) :=
  Fin.append (fun i => var ⟨.z, i⟩) fun _ => 0

/-- The form `fⱼ + ζ zⱼ`. -/
private def withCheck (f : Bilinears (size .z + M) (size .x) (size .y)) (ζ : K) (j : Fin (size .z + M)) :
    Λ K (Coloured size) :=
  ∑ m, algebraMap 𝔽₂ K (f j m) • (var ⟨.x, m.1⟩ * var ⟨.y, m.2⟩ : Λ K (Coloured size)) + ζ • check size j

private theorem graded_withCheck :
    Graded (fun v : Coloured size => v.1.bidegree) (fun _ => (1, 1)) ⊥ (withCheck f ζ) := by
  have degree_var (χ : Colour) (i : Fin (size χ)) :
      var ⟨χ, i⟩ ∈ forms K (fun v : Coloured size => v.1.bidegree) χ.bidegree :=
    var_mem_forms (fun v : Coloured size => v.1.bidegree) ⟨χ, i⟩
  refine ⟨.bot _, fun j => ?_, fun _ => by decide⟩
  rw [withCheck]
  refine add_mem (sum_mem fun m _ => Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact (mul_mem_forms (degree_var .x m.1) (degree_var .y m.2) :)
  · induction j using Fin.addCases with
    | left i => rw [check, Fin.append_left]; exact degree_var .z i
    | right i => rw [check, Fin.append_right]; exact zero_mem _

private theorem withCheck_natAdd (j : Fin M) : withCheck f ζ (Fin.natAdd (size .z) j) =
    rename (embed size) (extend K (Bilinears.form (fun j => f (Fin.natAdd (size .z) j)) j)) := by
  simp only [withCheck, check, Fin.append_right, smul_zero, add_zero, Bilinears.form, map_sum, extend_smul, map_smul,
    map_mul, extend_var, rename_var, embed]

/-- The form of a point is a combination of the `fⱼ + ζ zⱼ`. -/
private theorem product_eq_sum {p : K} (expansion : ∀ m : Fin (size .x) × Fin (size .y),
      phi k .x p ^ m.1.val * phi k .y p ^ m.2.val = ∑ j, algebraMap 𝔽₂ K (f j m) * phi k .z p ^ j.val) :
    formAt size k p .x * formAt size k p .y + ζ • formAt size k p .z =
      ∑ j : Fin (size .z + M), phi k .z p ^ j.val • withCheck f ζ j := by
  have xy : formAt size k p .x * formAt size k p .y = ∑ m : Fin (size .x) × Fin (size .y),
      (phi k .x p ^ m.1.val * phi k .y p ^ m.2.val) • (var ⟨.x, m.1⟩ * var ⟨.y, m.2⟩ : Λ K (Coloured size)) := by
    simp only [formAt, linearForm, sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]
  have z : formAt size k p .z = ∑ j : Fin (size .z + M), phi k .z p ^ j.val • check size j := by
    simp [formAt, linearForm, Fin.sum_univ_add, check]
  rw [xy, z]
  simp only [withCheck, smul_add, sum_add_distrib, expansion, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm (phi k .z p ^ (_ : ℕ))]

/-- **Regular products give a regular binary list.** Let `f` be the coefficients of `xₚ yₚ` as a polynomial in `φ_z(p)`.
If the forms `xₚ yₚ + ζ zₚ` are regular, then so is `f` without its first members, one for each variable `z`. -/
theorem regularUpTo_of_products [CharP K 2] (card : #P = size .z + M)
    (expansion : ∀ m : Fin (size .x) × Fin (size .y), ∀ p ∈ P,
      phi k .x p ^ m.1.val * phi k .y p ^ m.2.val = ∑ j, algebraMap 𝔽₂ K (f j m) * phi k .z p ^ j.val)
    (reg : Regular (fun v => v.1.bidegree) (fun _ => (1, 1)) (Set.Iic (a, b)) ⊥
      (fun p => formAt size k p .x * formAt size k p .y + ζ • formAt size k p .z) P) :
    Bilinears.RegularUpTo (fun j => f (Fin.natAdd (size .z) j)) a b := by
  have down := isLowerSet_Iic (a, b)
  have graded := graded_products (ℓ := formAt size k) (fun p χ => linearForm_mem_forms Colour.bidegree χ (phi k χ p)) ζ
  -- Number the points, so that (Rank) can compare the two lists.
  have point := (P.equivFinOfCardEq card).symm
  have numbered := reg.comp graded down (fun j => (point j).1) (S' := univ) (fun j _ => (point j).2)
    fun _ _ _ _ same => point.injective (Subtype.ext same)
  have all := numbered.of_mem_idealOf (g := withCheck f ζ)
    ⟨.bot _, fun j => graded.form (point j).1, fun _ => by decide⟩ down graded_withCheck.form fun j _ => by
      simp only [product_eq_sum fun m => expansion m _ (point j).2]
      exact Ideal.mem_sup_right (sum_mem fun i hi => Submodule.smul_of_tower_mem _ _ (mem_idealOf hi))
  have last := all.comp graded_withCheck down (Fin.natAdd (size .z)) (S' := univ) (by simp) (by simp)
  simp only [withCheck_natAdd] at last
  rw [Bilinears.regularUpTo_iff, ← regular_extend_bot_iff (K := K)]
  refine Regular.of_rename ?_ ?_ last
  · rintro (i | i) (j | j) same <;> cases same <;> rfl
  · rintro (i | i) <;> rfl

end
end DegreeFalls.Curve
