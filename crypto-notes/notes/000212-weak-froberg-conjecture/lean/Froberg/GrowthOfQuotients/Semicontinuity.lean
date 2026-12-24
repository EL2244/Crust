import Froberg.GrowthOfQuotients.Defect
import Froberg.NoncommutativeRank
/-!
# The defect is upper semicontinuous (Lemma 8.5)

The paper argues with Grassmannians. Here the formula for noncommutative rank expresses the defect, up to any error,
as the dimension of the kernel of one large matrix, and Lemma 5.1 applies to that. A growth factor near q/p is reduced
to the factor 1 by taking p copies in one degree and q copies in the other.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-- The case of the growth factor 1, for maps into any space. -/
theorem eventually_shrinks_le [Infinite F] {σ Λ : Type} [Fintype σ] (L : σ → M →ₗ[F] M') (T : Submodule F M)
    [FiniteDimensional F T] (S : Finset Λ) (y : F → Λ → End F M) (hy : ∀ l ∈ S, IsPolynomial fun s => y s l)
    (k : Λ → ℕ) (s₀ : F) {b ε : ℝ} (h : ∀ P ≤ moduloPowers T S (y s₀) k, dim P ≤ dim (lowerOnce L P) + b)
    (hε : 0 < ε) :
    ∀ᶠ s in cofinite, ∀ P ≤ moduloPowers T S (y s) k, dim P ≤ dim (lowerOnce L P) + (b + ε) := by
  -- Some matrix has a small kernel at s₀, and so at a general point.
  obtain ⟨ρ, c, hρ, hc⟩ := noncommutative_rank L h hε
  refine (eventually_dim_moduloPowers_le (vectors (Fin ρ) T ⊓ LinearMap.ker (matrixOf c L)) S
    (fun s l => diag (Fin ρ) (y s l)) (fun l hl => (hy l hl).diag _) k s₀).mono fun s hs P hP => ?_
  rw [← moduloPowers_inf, ← moduloPowers_inf, moduloPowers_vectors, moduloPowers_vectors] at hs
  -- A subspace that shrinks too much would force a large kernel.
  have := Submodule.finiteDimensional_of_le hP
  have count := dim_le_add (vectors (Fin ρ) P)
    (vectors (Fin ρ) (moduloPowers T S (y s) k) ⊓ LinearMap.ker (matrixOf c L))
    (vectors (Fin ρ) (lowerOnce L P)) (matrixOf c L) (fun φ hφ e => ⟨vectors_mono _ hP hφ, e⟩)
    fun φ hφ => matrixOf_mem c L (fun i _ hm => mem_lowerOnce L i hm) hφ
  rw [dim_vectors_fin, dim_vectors_fin] at count
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hρ : (0 : ℝ) < ρ)
  linarith

/-- The `q` by `p` matrices with one of the maps `L` in one entry and zeros elsewhere. -/
def blowUp {σ : Type} (L : σ → End F M) (p q : ℕ) (i : σ × Fin q × Fin p) : (Fin p → M) →ₗ[F] (Fin q → M) :=
  LinearMap.single F (fun _ : Fin q => M) i.2.1 ∘ₗ L i.1 ∘ₗ LinearMap.proj i.2.2

theorem lowerOnce_blowUp_le {σ : Type} (L : σ → End F M) (p q : ℕ) (P : Submodule F M) :
    lowerOnce (blowUp L p q) (vectors (Fin p) P) ≤ vectors (Fin q) (lowerOnce L P) :=
  lowerOnce_le fun i _ hφ => single_mem_vectors i.2.1 (mem_lowerOnce L i.1 (mem_vectors.1 hφ i.2.2))

/-- The images of a subspace of Tᵖ depend only on the span `U` of its entries. -/
theorem exists_le_lowerOnce_blowUp {σ : Type} (L : σ → End F M) (p q : ℕ) {T : Submodule F M}
    {P : Submodule F (Fin p → M)} (hP : P ≤ vectors (Fin p) T) :
    ∃ U ≤ T, P ≤ vectors (Fin p) U ∧ vectors (Fin q) (lowerOnce L U) ≤ lowerOnce (blowUp L p q) P := by
  let π : Fin p → (Fin p → M) →ₗ[F] M := fun b => LinearMap.proj b
  refine ⟨lowerOnce π P, lowerOnce_le fun b φ hφ => mem_vectors.1 (hP hφ) b,
    fun φ hφ b _ => mem_lowerOnce π b hφ, vectors_le fun a => ?_⟩
  let Q := (lowerOnce (blowUp L p q) P).comap (LinearMap.single F (fun _ : Fin q => M) a)
  exact lowerOnce_le (Q := Q) fun i =>
    lowerOnce_le (Q := Q.comap (L i)) fun b φ hφ => mem_lowerOnce (blowUp L p q) (i, a, b) hφ

/-- So for p μ ≤ q, a bound `b` at the growth factor μ gives the bound p b for these matrices at the factor 1. -/
theorem blowUp_shrinks_le {σ : Type} [Fintype σ] (L : σ → End F M) {T : Submodule F M} [FiniteDimensional F T]
    {μ b : ℝ} (h : ∀ U ≤ T, dim U ≤ μ * dim (lowerOnce L U) + b) {p q : ℕ} (hq : p * μ ≤ q)
    {P : Submodule F (Fin p → M)} (hP : P ≤ vectors (Fin p) T) :
    dim P ≤ dim (lowerOnce (blowUp L p q) P) + p * b := by
  obtain ⟨U, hU, entries, images⟩ := exists_le_lowerOnce_blowUp L p q hP
  have := Submodule.finiteDimensional_of_le hU
  have := Submodule.finiteDimensional_of_le hP
  calc dim P ≤ p * dim U := (dim_mono entries).trans_eq (dim_vectors_fin p U)
    _ ≤ p * (μ * dim (lowerOnce L U) + b) := mul_le_mul_of_nonneg_left (h U hU) p.cast_nonneg
    _ ≤ q * dim (lowerOnce L U) + p * b := by linarith [mul_le_mul_of_nonneg_right hq (dim_nonneg (lowerOnce L U))]
    _ ≤ dim (lowerOnce (blowUp L p q) P) + p * b := by grw [← dim_mono images, dim_vectors_fin]

/-- **Lemma 8.5.** Let the powers that are divided out vary polynomially with `s`. A bound on the defect at `s₀`
then holds at a general point, up to any error. -/
theorem eventually_defectLE [Infinite F] {σ Λ : Type} [Fintype σ] (v : σ → End F M) (T : Submodule F M)
    [FiniteDimensional F T] (S : Finset Λ) (y : F → Λ → End F M) (hy : ∀ l ∈ S, IsPolynomial fun s => y s l)
    (k : Λ → ℕ) (s₀ : F) {j : ℕ} {μ b ε : ℝ} (hμ : 0 ≤ μ) (h : DefectLE v (moduloPowers T S (y s₀) k) j μ b)
    (hε : 0 < ε) : ∀ᶠ s in cofinite, DefectLE v (moduloPowers T S (y s) k) j μ (b + ε) := by
  obtain ⟨σ', _, L, hL⟩ := exists_products v j
  -- Approximate μ from above by q/p.
  obtain ⟨p, hp⟩ := exists_nat_gt (dim (lowerOnce L T) / (ε / 2))
  have hε' : 0 < ε / 2 := by linarith
  have hp0 : (0 : ℝ) < p := (div_nonneg (dim_nonneg _) hε'.le).trans_lt hp
  rw [div_lt_iff₀ hε'] at hp
  obtain ⟨q, hq, hq'⟩ : ∃ q : ℕ, p * μ ≤ q ∧ (q : ℝ) ≤ p * μ + 1 :=
    ⟨Nat.ceil (p * μ), Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg hp0.le hμ)).le⟩
  refine (eventually_shrinks_le (blowUp L p q) (vectors (Fin p) T) S (fun s l => diag (Fin p) (y s l))
    (fun l hl => (hy l hl).diag _) k s₀ (b := p * b) (fun P hP => ?_) (mul_pos hp0 hε')).mono
    fun s hs P hP => ?_
  · rw [moduloPowers_vectors] at hP
    exact blowUp_shrinks_le L (fun U hU => hL U ▸ h U hU) hq hP
  -- At a general point, apply the bound for the matrices to p copies of a subspace.
  · have := Submodule.finiteDimensional_of_le hP
    have bounded := dim_mono (lowerOnce_mono L (hP.trans (moduloPowers_le _ _ _ _)))
    rw [← hL]
    refine le_of_mul_le_mul_left ?_ hp0
    calc p * dim P = dim (vectors (Fin p) P) := (dim_vectors_fin p P).symm
      _ ≤ dim (lowerOnce (blowUp L p q) (vectors (Fin p) P)) + (p * b + p * (ε / 2)) :=
        hs _ ((vectors_mono _ hP).trans (moduloPowers_vectors _ T S (y s) k).ge)
      _ ≤ q * dim (lowerOnce L P) + (p * b + p * (ε / 2)) := by
        grw [dim_mono (lowerOnce_blowUp_le L p q P), dim_vectors_fin]
      _ ≤ p * (μ * dim (lowerOnce L P) + (b + ε)) := by
        linarith [mul_le_mul_of_nonneg_right hq' (dim_nonneg (lowerOnce L P))]

end Froberg.Dual
