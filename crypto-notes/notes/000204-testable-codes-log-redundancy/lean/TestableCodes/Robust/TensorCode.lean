import TestableCodes.Robust.ErrorLocator

/-!
# A word of the tensor product code (Lemma A.1, Step 2)

Let two codes consist of polynomials of low degree over an extension field. If an array with columns in the first is
close to an array with rows in the second, Step 1 gives a nearby array over the extension field. By the distance of the
codes it is even nearer than that step says. Projecting its entries back to the small field puts it in the tensor
product code.
-/

noncomputable section

namespace TestableCodes.Robust
open Finset Function LinearCode

variable {H F K : Type} [Fintype H] [Nonempty H] [Field F] [Field K] [Algebra F K] {C C' : LinearCode F H}

section
variable {α : H → K} {d : ℕ} {R : H → H → K} (hα : Injective α) (low : 100 * d ≤ Fintype.card H)
include hα low

/-- Distinct polynomials of degree at most `d` agree at no more than `d` points. -/
theorem few_agreements {c c' : H → K} (hc : c ∈ reedSolomon α (d + 1)) (hc' : c' ∈ reedSolomon α (d + 1))
    (ne : c ≠ c') : ((unif H).pr fun x => c x = c' x) ≤ 1 / 100 := by
  classical
  have few : #{x | c x = c' x} < d + 1 := not_le.1 fun many =>
    ne (sub_eq_zero.1 (eq_zero_of_mem_reedSolomon hα (sub_mem hc hc') many (by simp [sub_eq_zero])))
  exact (pr_le_one_div_iff 100).2 (by omega)

/-- On a row where `f₂` differs from `R`, it differs from `f₁` in more than half of the entries. So there are few
such rows. -/
theorem rowDist_le_two_mul {f₁ f₂ : H → H → K} (rows : ∀ x, f₂ x ∈ reedSolomon α (d + 1))
    (hR : ∀ x, R x ∈ reedSolomon α (d + 1)) (near : columnDist f₁ R ≤ 1 / 10) :
    rowDist f₂ R ≤ 2 * entryDist f₁ f₂ := by
  have often (x) (differs : ∃ y, f₂ x y ≠ R x y) : 1 ≤ 2 * (unif H).pr fun y => f₁ x y ≠ f₂ x y := by
    have agree : ((unif H).pr fun y => f₁ x y = f₂ x y) ≤
        ((unif H).pr fun y => f₁ x y ≠ R x y) + (unif H).pr fun y => f₂ x y = R x y :=
      Law.pr_le_add _ fun y => by grind
    rw [Law.pr_not]
    linarith [pr_ne_le_columnDist f₁ R x, few_agreements hα low (rows x) (hR x) (ne_iff.2 differs)]
  rw [entryDist, pr_unif_prod, ← Law.ex_const_mul]
  exact Law.pr_le_ex _ (fun x => mul_nonneg zero_le_two (Law.pr_nonneg _ _)) often

/-- If `R` has columns of low degree and agrees with `f` on most rows, then every row of `R` is a linear combination of
rows of `f`, by interpolation. So is its image under a linear map to the small field. -/
theorem projected_row_mem (π : K →ₗ[F] F) {f : H → H → F} (rows : ∀ x, f x ∈ C)
    (hR : ∀ y, (R · y) ∈ reedSolomon α (d + 1)) (near : rowDist (fun x y => algebraMap F K (f x y)) R ≤ 1 / 10)
    (x : H) : (fun y => π (R x y)) ∈ C := by
  classical
  let bad : Finset H := {x | ∃ y, algebraMap F K (f x y) ≠ R x y}
  have enough : d < #badᶜ := by
    have few : #bad * 10 ≤ Fintype.card H := (pr_le_one_div_iff 10).1 near
    have := Fintype.card_pos (α := H)
    rw [card_compl]
    omega
  have good {t} (ht : t ∈ badᶜ) : ∀ y, algebraMap F K (f t y) = R t y := by simpa [bad] using ht
  have combination : (fun y => π (R x y)) = ∑ t ∈ badᶜ, π ((Lagrange.basis badᶜ α t).eval (α x)) • f t := by
    ext y
    rw [eq_sum_basis hα enough (hR y) x, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun t ht => by rw [← good ht, ← Algebra.smul_def, map_smul]; exact mul_comm _ _
  exact combination ▸ C.sum_mem fun t _ => C.smul_mem _ (rows t)

end

variable (K) in
/-- Over the extension field `K`, the code lies in a Reed–Solomon code whose degree is a hundredth of its length. -/
def IsLowDegree (C : LinearCode F H) : Prop :=
  ∃ α : H → K, Injective α ∧ ∀ c ∈ C, (fun x => algebraMap F K (c x)) ∈ reedSolomon α (Fintype.card H / 100 + 1)

/-- **Step 2 of Lemma A.1.** Let `f₁` have its columns in `C` and `f₂` its rows in `C'`, and let them differ in a small
fraction `β` of the entries. Then a word of the tensor product code differs from `f₁` on at most a fraction `2 β` of
the columns, and from `f₂` on at most a fraction `2 β` of the rows. -/
theorem exists_nearby_codeword (hC : IsLowDegree K C) (hC' : IsLowDegree K C') {f₁ f₂ : H → H → F}
    (columns : ∀ y, (f₁ · y) ∈ C) (rows : ∀ x, f₂ x ∈ C') (close : entryDist f₁ f₂ ≤ 1 / 128) :
    ∃ R₀, InTensorCode C C' R₀ ∧ columnDist f₁ R₀ ≤ 2 * entryDist f₁ f₂ ∧ rowDist f₂ R₀ ≤ 2 * entryDist f₁ f₂ := by
  obtain ⟨α, hα, hC⟩ := hC
  obtain ⟨β, hβ, hC'⟩ := hC'
  have low := Nat.mul_div_le (Fintype.card H) 100
  -- Find R over the extension field,
  let up (f : H → H → F) (x y : H) : K := algebraMap F K (f x y)
  have columnsUp (y) := hC _ (columns y)
  have rowsUp (x) := hC' _ (rows x)
  have same : entryDist f₁ f₂ = entryDist (up f₁) (up f₂) :=
    Law.pr_congr _ fun _ => (algebraMap F K).injective.ne_iff.symm
  rw [same] at close ⊢
  obtain ⟨R, hR, near₁, near₂⟩ := exists_nearby_array hα hβ low columnsUp rowsUp close
  -- and project it, which creates no new differences.
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := K))
  have project (f R) : rowDist f (fun x y => π (R x y)) ≤ rowDist (up f) R :=
    Law.pr_mono _ fun x ⟨y, ne⟩ => ⟨y, fun same => ne (by simp [← same, up, Algebra.algebraMap_eq_smul_one, hπ])⟩
  have codeword : InTensorCode C C' fun x y => π (R x y) :=
    { column := projected_row_mem hβ low π (R := swap R) columns hR.row near₁
      row := projected_row_mem hα low π rows hR.column near₂ }
  refine ⟨_, codeword, ?_, ?_⟩
  · rw [← entryDist_swap]
    exact (project (swap f₁) (swap R)).trans (rowDist_le_two_mul hα low columnsUp hR.column near₂)
  · exact (project f₂ R).trans (rowDist_le_two_mul hβ low rowsUp hR.row near₁)

end TestableCodes.Robust
