import Shared.Probability.Fourier.Abelian
import Shared.Probability.RandomLinear

/-!
# A few random rows stand in for a fresh matrix

Let `X` and `Y` be uniform matrices, where `Y` has only `m` rows. For a uniform `R`, the pair `(X + R Y, R σ)` is far from
uniform once `X` and `Y` are fixed. But no fixed function `φ` can tell: its mean over `R` has variance at most `q ^ (-m)` times
the mean of `φ ^ 2`. This is the Fourier argument in Step 2 of the proof of Lemma 9.3.
-/

noncomputable section
namespace EarlyWarning.Search
open Matrix AddChar

/-! ## Means over the cosets of a random subgroup -/

section Group
variable {G H Ω : Type} [AddCommGroup G] [AddCommGroup H]

open Classical in
/-- Averaging over a subgroup keeps the characters that are trivial on it, and subtracting the mean removes the trivial one. -/
theorem coeff_coset_mean [Fintype G] [Fintype H] (L : H →+ G) (φ : G → ℂ) (ψ : AddChar G ℂ) :
    coeff (fun g => ((unif H).cex fun h => φ (g + L h)) - (unif G).cex φ) ψ =
      if ψ ≠ 1 ∧ ∀ h, ψ (L h) = 1 then coeff φ ψ else 0 := by
  have constant (c : ℂ) : coeff (fun _ : G => c) ψ = c * if 1 = ψ then 1 else 0 := by
    rw [← coeff_addChar, ← coeff_const_mul]
    simp
  have card : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [coeff_sub, constant, coeff_cex (unif H) fun h g => φ (g + L h)]
  simp only [coeff_comp_add φ, Law.cex_mul_const]
  rw [cex_unif H, sum_comp_eq_ite]
  by_cases trivial : ψ = 1
  · simp [trivial, coeff_one]
  · by_cases h : ∀ h, ψ (L h) = 1
    · simp [trivial, Ne.symm trivial, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm trivial), ite_eq_right fun both => h both.2]
      simp

/-- If each nontrivial character is rarely trivial on a random subgroup, then the mean of `φ` over a random coset is
close to its mean over the group. -/
theorem variance_coset_mean_le [Finite G] [Finite H] (μ : Law Ω) (L : Ω → H →+ G) {ε : ℝ} (hε : 0 ≤ ε)
    (rare : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → (μ.pr fun ω => ∀ h, ψ (L ω h) = 1) ≤ ε) (φ : G → ℝ) :
    (μ.ex fun ω => (unif G).ex fun g => (((unif H).ex fun h => φ (g + L ω h)) - (unif G).ex φ) ^ 2) ≤
      ε * (unif G).ex fun g => φ g ^ 2 := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  have parseval (f : G → ℝ) : ((unif G).ex fun g => f g ^ 2) = ∑ ψ, ‖coeff (fun g => (f g : ℂ)) ψ‖ ^ 2 := by
    simp only [AddChar.parseval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [parseval, Complex.ofReal_sub, ← Law.cex_ofReal, coeff_coset_mean _ fun g => (φ g : ℂ), Law.ex_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ => ?_
  by_cases trivial : ψ = 1
  · simpa [trivial] using mul_nonneg hε (sq_nonneg _)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (rare ψ trivial) (sq_nonneg _))
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine μ.ex_congr fun ω => ?_
    by_cases h : ∀ h, ψ (L ω h) = 1
    · rw [ite_eq_left ⟨trivial, h⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right fun both => h both.2, ite_eq_right h]
      simp

end Group

/-- A variance of at most `ε α` around `α` is a variance of at most `ε` for the square root. -/
theorem ex_sqrt_sub_sq_le {μ : Law ℝ} {α ε : ℝ} (nonneg : ∀ ρ ∈ μ.support, 0 ≤ ρ) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (variance : (μ.ex fun ρ => (ρ - α) ^ 2) ≤ ε * α) : (μ.ex fun ρ => (√ρ - √α) ^ 2) ≤ ε := by
  rcases hα.eq_or_lt with rfl | pos
  · have zero := (μ.ex_eq_zero_iff fun ρ => sq_nonneg (ρ - 0)).1
      (le_antisymm (variance.trans_eq (mul_zero ε)) (μ.ex_nonneg _ fun _ => sq_nonneg _))
    refine μ.ex_le_const_support fun ρ hρ => ?_
    obtain rfl : ρ = 0 := by simpa using zero ρ hρ
    simpa using hε
  · refine le_of_mul_le_mul_right (le_trans ?_ variance) pos
    rw [← Law.ex_mul_const]
    refine μ.ex_mono_support fun ρ hρ => ?_
    calc (√ρ - √α) ^ 2 * α = (√ρ - √α) ^ 2 * √α ^ 2 := by rw [Real.sq_sqrt hα]
      _ ≤ (√ρ - √α) ^ 2 * (√ρ + √α) ^ 2 := by gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg ρ)
      _ = (√ρ ^ 2 - √α ^ 2) ^ 2 := by ring
      _ = (ρ - α) ^ 2 := by rw [Real.sq_sqrt hα, Real.sq_sqrt (nonneg ρ hρ)]

/-! ## Rerandomizing a matrix -/

variable {F ι κ m : Type} [Field F] [Fintype F] [Fintype ι] [Fintype κ] [Fintype m]

theorem exists_mulVec_eq {w : m → F} (hw : w ≠ 0) (u : ι → F) : ∃ R : Matrix ι m F, R *ᵥ w = u :=
  mem_support_law.1 ((law_mulVec (m := ι) hw).symm ▸ mem_support_unif u)

/-- A nontrivial character is rarely trivial on all the pairs `(R Y, R σ)`. -/
theorem pr_trivial_le {σ : m → F} (hσ : σ ≠ 0) (ψ : AddChar (Matrix ι κ F × (ι → F)) ℂ) (hψ : ψ ≠ 1) :
    ((unif (Matrix m κ F)).pr fun Y => ∀ R : Matrix ι m F, ψ (R * Y, R *ᵥ σ) = 1) ≤ 1 / Fintype.card F ^ Fintype.card m := by
  classical
  have split (X X' : Matrix ι κ F) (u : ι → F) : ψ (X + X', u) = ψ (X, u) * ψ (X', 0) := by
    rw [← map_add_eq_mul, Prod.mk_add_mk, add_zero]
  by_cases h : ∃ (a : ι → F) (v : κ → F), ψ (vecMulVec a v, 0) ≠ 1
  · -- The character reads the matrix. Among the matrices `Y + c vᵀ`, at most one makes it trivial.
    obtain ⟨a, v, reads⟩ := h
    set E := fun Y : Matrix m κ F => ∀ R : Matrix ι m F, ψ (R * Y, R *ᵥ σ) = 1
    have unique (Y c c') (hc : E (Y + vecMulVec c v)) (hc' : E (Y + vecMulVec c' v)) : c' = c := by
      by_contra ne
      obtain ⟨R, hR⟩ := exists_mulVec_eq (sub_ne_zero.2 ne) a
      have shift : Y + vecMulVec c' v = Y + vecMulVec c v + vecMulVec (c' - c) v := by rw [sub_vecMulVec, add_add_sub_cancel]
      have := hc' R
      rw [shift, Matrix.mul_add, split, hc R, one_mul, mul_vecMulVec, hR] at this
      exact reads this
    have average : (unif (Matrix m κ F)).pr E = (unif _).ex fun Y => (unif (m → F)).pr fun c => E (Y + vecMulVec c v) := by
      refine Eq.trans ?_ (Law.ex_comm (unif (m → F)) _ _)
      exact ((Law.ex_congr _ fun c => pr_unif_comp (law_add_right (vecMulVec c v)) E).trans (Law.ex_const _ _)).symm
    rw [average]
    refine Law.ex_le_const _ fun Y => ?_
    obtain ⟨c, hc⟩ : ∃ c, ∀ c', E (Y + vecMulVec c' v) → c' = c := by
      by_cases some : ∃ c, E (Y + vecMulVec c v)
      exacts [some.imp fun c hc c' => unique Y c c' hc, ⟨0, fun c' hc' => (some ⟨c', hc'⟩).elim⟩]
    exact (Law.pr_mono _ hc).trans_eq (by rw [pr_unif_eq, Fintype.card_fun, Nat.cast_pow])
  · -- The character reads only the vector, and `R σ` takes every value.
    have blind (X : Matrix ι κ F) : ψ (X, 0) = 1 := by
      have rows : (X, (0 : ι → F)) = ∑ i, (vecMulVec (Pi.single i 1) (X i), (0 : ι → F)) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      rw [rows, map_sum_eq_prod]
      exact Finset.prod_eq_one fun i _ => not_not.1 fun ne => h ⟨_, _, ne⟩
    rw [Law.pr_eq_zero]
    · positivity
    refine fun Y hY => hψ (eq_one_iff.2 fun ⟨X, u⟩ => ?_)
    obtain ⟨R, rfl⟩ := exists_mulVec_eq hσ u
    rw [← add_sub_cancel (R * Y) X, split, hY, blind, mul_one]

variable (φ : Matrix ι κ F × (ι → F) → ℝ) {σ : m → F}

variable (σ) in
/-- The distribution of `ρ = E_R φ(X + R Y, R σ)`, for uniform `X` and `Y`. -/
def rerandomizedMean : Law ℝ :=
  (unif (Matrix m κ F)).bind fun Y => law fun X : Matrix ι κ F => (unif (Matrix ι m F)).ex fun R => φ (X + R * Y, R *ᵥ σ)

theorem variance_rerandomizedMean_le (hσ : σ ≠ 0) : ((rerandomizedMean φ σ).ex fun ρ => (ρ - (unif _).ex φ) ^ 2) ≤
    1 / Fintype.card F ^ Fintype.card m * (unif _).ex fun g => φ g ^ 2 := by
  let L (Y : Matrix m κ F) : Matrix ι m F →+ Matrix ι κ F × (ι → F) :=
    .mk' (fun R => (R * Y, R *ᵥ σ)) fun R R' => Prod.ext (Matrix.add_mul R R' Y) (add_mulVec R R' σ)
  refine le_trans (le_of_eq (Law.ex_congr (unif (Matrix m κ F)) fun Y => ?_))
    (variance_coset_mean_le _ L (by positivity) (pr_trivial_le hσ) φ)
  -- The coset of `(X, 0)` is a uniform coset.
  rw [← unif_prod_unif, Law.ex_prod' _ _ fun g => (_ - _) ^ 2]
  refine ((Law.ex_congr _ fun u => ?_).trans (Law.ex_const _ _)).symm
  obtain ⟨R₀, rfl⟩ := exists_mulVec_eq hσ u
  rw [← ex_unif_comp (law_add_right (R₀ * Y)), ex_law]
  refine Law.ex_congr _ fun X => congrArg (fun ρ => (ρ - _) ^ 2) ?_
  rw [← ex_unif_comp (law_add_left R₀) fun R => φ (X + R * Y, R *ᵥ σ)]
  refine Law.ex_congr _ fun R => congrArg φ ?_
  rw [Matrix.add_mul, add_mulVec, ← add_assoc]
  rfl

/-- The case `σ = 0` is the other case, for a function that ignores the vector. -/
theorem rerandomizedMean_zero (σ : m → F) : rerandomizedMean φ (0 : m → F) = rerandomizedMean (fun g => φ (g.1, 0)) σ := by
  simp only [rerandomizedMean, mulVec_zero]

variable {φ}

/-- If `φ` is a probability, then the square root of its rerandomized mean is rarely far from that of its mean. -/
theorem pr_rerandomizedMean_far_le (nonneg : ∀ g, 0 ≤ φ g) (le_one : ∀ g, φ g ≤ 1) (hσ : σ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ((rerandomizedMean φ σ).pr fun ρ => δ < |√ρ - √((unif _).ex φ)|) ≤ 1 / Fintype.card F ^ Fintype.card m / δ ^ 2 := by
  have hε : (0 : ℝ) ≤ 1 / Fintype.card F ^ Fintype.card m := by positivity
  have roots := ex_sqrt_sub_sq_le (μ := rerandomizedMean φ σ) (fun ρ hρ => by
      obtain ⟨Y, -, hρ⟩ := Law.mem_support_bind.1 hρ
      obtain ⟨X, rfl⟩ := mem_support_law.1 hρ
      exact Law.ex_nonneg _ _ fun _ => nonneg _)
    ((unif _).ex_nonneg φ nonneg) hε ((variance_rerandomizedMean_le φ hσ).trans
      (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun g => pow_le_of_le_one (nonneg g) (le_one g) two_ne_zero) hε))
  refine le_trans (le_trans (Law.pr_mono _ fun ρ far => ?_) (Law.pr_ge_le _ (fun _ => sq_nonneg _) (pow_pos hδ 2)))
    (div_le_div_of_nonneg_right roots (sq_nonneg δ))
  exact (pow_le_pow_left₀ hδ.le far.le 2).trans_eq (sq_abs _)

end EarlyWarning.Search
