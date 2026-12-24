import OilAndVinegar.Forms

/-!
# Quadratic forms and their coefficients

Every quadratic form has exactly one list of coefficients. The form and its polar form depend additively on the list.
-/

noncomputable section
namespace OilAndVinegar.Quadratic
open Matrix

variable {F : Type} [Field F] {n : ℕ}

theorem form_apply (p : Quadratic F n) (x : Fin n → F) : p.form x = ∑ ij, p ij * (x ij.val.1 * x ij.val.2) := by
  simp [form]

@[simp] theorem form_zero : form (0 : Quadratic F n) = 0 := by simp [form]

@[simp] theorem form_add (p p' : Quadratic F n) : form (p + p') = p.form + p'.form := by
  simp only [form, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp] theorem form_neg (p : Quadratic F n) : form (-p) = -p.form :=
  eq_neg_of_add_eq_zero_left (by rw [← form_add, neg_add_cancel, form_zero])

/-! ## The polar form -/

theorem toBilin'_polar (p : Quadratic F n) : p.polar.toBilin' = p.form.polarBilin := toBilin'_toMatrix' _

theorem dotProduct_polar_mulVec (p : Quadratic F n) (x y : Fin n → F) :
    x ⬝ᵥ p.polar *ᵥ y = p.form (x + y) - p.form x - p.form y := by
  rw [← toBilin'_apply', toBilin'_polar]
  rfl

theorem polar_eq (p : Quadratic F n) : p.polar = of fun i j =>
    p.form (Pi.single i 1 + Pi.single j 1) - p.form (Pi.single i 1) - p.form (Pi.single j 1) := rfl

theorem polar_add (p p' : Quadratic F n) : polar (p + p') = p.polar + p'.polar := by
  ext i j
  simpa [polar] using QuadraticMap.polar_add p.form p'.form (Pi.single i 1) (Pi.single j 1)

/-! ## Lists of coefficients correspond to quadratic forms -/

/-- A quadratic form is `x ↦ B(x, x)` for some bilinear form `B`, so it is a combination of the monomials. -/
theorem form_surjective : Function.Surjective (form : Quadratic F n → _) := by
  intro Q
  obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  obtain ⟨L, rfl⟩ := (toBilin' (R₁ := F) (n := Fin n)).surjective B
  have expansion : LinearMap.BilinMap.toQuadraticMap L.toBilin' = ∑ i, ∑ j, L i j • QuadraticMap.proj (R := F) i j := by
    ext x
    simp [toBilin'_apply, mul_assoc, mul_left_comm]
  refine (Submodule.mem_span_range_iff_exists_fun F).1 (expansion ▸ ?_)
  refine sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rcases le_total i j with le | ge
  exacts [⟨⟨(i, j), le⟩, rfl⟩, ⟨⟨(j, i), ge⟩, QuadraticMap.ext fun x => mul_comm (x j) (x i)⟩]

/-- The coefficients of the squares are values of the form, and the others are entries of the polar form. -/
theorem coeff_eq (p : Quadratic F n) {i j : Fin n} (le : i ≤ j) :
    p ⟨(i, j), le⟩ = if i = j then p.form (Pi.single i 1) else p.polar i j := by
  simp only [polar_eq, of_apply, form_apply, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.single_apply]
  split_ifs <;> rw [Fintype.sum_eq_single ⟨(i, j), le⟩ fun ⟨(k, l), _⟩ other => by grind] <;> grind

theorem form_injective : Function.Injective (form : Quadratic F n → _) := by
  intro p p' same
  funext ⟨(i, j), le⟩
  rw [coeff_eq p le, coeff_eq p' le, polar, polar, same]

end OilAndVinegar.Quadratic
