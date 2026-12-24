import QuantumEvenMansour.Embedding.Geometry

/-! # Bounds for one round multiply to bounds for all rounds

Each of the three properties of `expand` says that a family of functions is nearly orthogonal: the mean square of a linear
combination is at most a weighted sum of the squared coefficients. Such bounds pass to tensor products. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Finset
open scoped BigOperators
variable {ι ι' Ω Ω' : Type} [Fintype ι] [Fintype ι'] [Fintype Ω] [Fintype Ω']

/-- The Gram matrix of the functions `k i`, for `i` in `s`, is at most the diagonal matrix `w`. -/
def Dominated (s : ι → Prop) (k : ι → Ω → ℝ) (w : ι → ℝ) : Prop :=
  ∀ g : ι → ℝ, (∀ i, g i ≠ 0 → s i) → 𝔼 ω : Ω, (∑ i, g i * k i ω) ^ 2 ≤ ∑ i, g i ^ 2 * w i

variable {s : ι → Prop} {k : ι → Ω → ℝ} {w : ι → ℝ} {s' : ι' → Prop} {k' : ι' → Ω' → ℝ} {w' : ι' → ℝ}

/-- It is enough to prove the dual statement, a Bessel inequality. -/
theorem dominated_of_bessel [DecidablePred s] (pos : ∀ i, 0 < w i)
    (bessel : ∀ f, ∑ i with s i, ⟪k i, f⟫ ^ 2 / w i ≤ ⟪f, f⟫) : Dominated s k w := by
  intro g hg
  have term (i : ι) (c : ℝ) : 2 * (g i * c) ≤ g i ^ 2 * w i + if s i then c ^ 2 / w i else 0 := by
    split_ifs with hi
    · have := pos i
      have square : 0 ≤ (g i * w i - c) ^ 2 / w i := by positivity
      have : (g i * w i - c) ^ 2 / w i = g i ^ 2 * w i + c ^ 2 / w i - 2 * (g i * c) := by field_simp; ring
      linarith
    · simp [not_not.1 (mt (hg i) hi)]
  have total := sum_le_sum (s := univ) fun i _ => term i (⟪k i, combine k g⟫)
  rw [← mul_sum, ← combine_inner, sum_add_distrib, ← sum_filter] at total
  simp only [← combine_apply, ← inner_self]
  linarith [bessel (combine k g)]

theorem dominated_const [DecidablePred s] {c : ℝ} (pos : 0 < c) (bessel : ∀ f, ∑ i with s i, ⟪k i, f⟫ ^ 2 ≤ c * ⟪f, f⟫) :
    Dominated s k fun _ => c :=
  dominated_of_bessel (fun _ => pos) fun f => by rw [← sum_div, div_le_iff₀' pos]; exact bessel f

theorem Dominated.of_equiv (h : Dominated s k w) (e : ι ≃ ι') (d : Ω ≃ Ω') (hs : ∀ i, s' (e i) → s i)
    (hk : ∀ i ω, k' (e i) (d ω) = k i ω) (hw : ∀ i, w' (e i) = w i) : Dominated s' k' w' := by
  intro g hg
  rw [← expect_comp d]
  simp only [← e.sum_comp, hk, hw]
  exact h (fun i => g (e i)) fun i hi => hs i (hg _ hi)

theorem Dominated.prod (h : Dominated s k w) (h' : Dominated s' k' w') (nonneg : ∀ i, 0 ≤ w i) :
    Dominated (fun p : ι × ι' => s p.1 ∧ s' p.2) (fun p (ω : Ω × Ω') => k p.1 ω.1 * k' p.2 ω.2) fun p => w p.1 * w' p.2 := by
  intro g hg
  calc 𝔼 ω : Ω × Ω', (∑ p : ι × ι', g p * (k p.1 ω.1 * k' p.2 ω.2)) ^ 2
      = 𝔼 ω' : Ω', 𝔼 ω : Ω, (∑ i, (∑ i', g (i, i') * k' i' ω') * k i ω) ^ 2 := by
        rw [expect_prod_type, expect_comm]
        simp only [Fintype.sum_prod_type, sum_mul, mul_assoc, mul_comm (k' _ _)]
    _ ≤ 𝔼 ω' : Ω', ∑ i, (∑ i', g (i, i') * k' i' ω') ^ 2 * w i := by
        refine expect_le_expect fun ω' _ => h _ fun i hi => ?_
        obtain ⟨i', -, ne⟩ := exists_ne_zero_of_sum_ne_zero hi
        exact (hg _ (left_ne_zero_of_mul ne)).1
    _ ≤ ∑ i, (∑ i', g (i, i') ^ 2 * w' i') * w i := by
        simp only [expect_sum_comm, ← expect_mul]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h' _ fun i' ne => (hg (i, i') ne).2) (nonneg i)
    _ = _ := by simp only [Fintype.sum_prod_type, sum_mul, mul_assoc, mul_comm (w' _)]

theorem Dominated.fin {n : ℕ} {k : Fin n → ι → Ω → ℝ} {w : Fin n → ι → ℝ} (h : ∀ c, Dominated s (k c) (w c))
    (nonneg : ∀ c i, 0 ≤ w c i) :
    Dominated (fun I : Fin n → ι => ∀ c, s (I c)) (fun I (P : Fin n → Ω) => ∏ c, k c (I c) (P c))
      fun I => ∏ c, w c (I c) := by
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    refine ((h 0).prod (ih (fun c => h c.succ) fun c => nonneg c.succ) (nonneg 0)).of_equiv
      (Fin.consEquiv fun _ => ι) (Fin.consEquiv fun _ => Ω) (fun p hp => ⟨hp 0, fun c => hp c.succ⟩) ?_ ?_
    · exact fun p ω => Fin.prod_univ_succ _
    · exact fun p => Fin.prod_univ_succ _

/-- A tensor product is dominated by the product of the weights. -/
theorem Dominated.pi {ρ : Type} [Fintype ρ] [DecidableEq ρ] {k : ρ → ι → Ω → ℝ} {w : ρ → ι → ℝ}
    (h : ∀ c, Dominated s (k c) (w c)) (nonneg : ∀ c i, 0 ≤ w c i) :
    Dominated (fun I : ρ → ι => ∀ c, s (I c)) (fun I (P : ρ → Ω) => ∏ c, k c (I c) (P c)) fun I => ∏ c, w c (I c) := by
  have e := (Fintype.equivFin ρ).symm
  refine (Dominated.fin (fun c => h (e c)) fun c => nonneg (e c)).of_equiv
    (e.arrowCongr (Equiv.refl ι)) (e.arrowCongr (Equiv.refl Ω)) (fun I hI c => by simpa using hI (e c)) ?_ ?_
  · intro I P; rw [← e.prod_comp]; simp
  · intro I; rw [← e.prod_comp]; simp

end QuantumEvenMansour.Waves
