import TestableCodes.Walk.Cayley
import TestableCodes.Walk.Noise

/-!
# Small-set expanders with many large eigenvalues (Theorem 1.2)

The vertices of the graph are the parity checks, and a step adds noise that is drawn as in the test. The `N` single
errors give `N` large eigenvalues, in a graph with at most `N ^ C` vertices. Testability means that all the large
eigenvalues arise from a few errors. Their eigenvectors behave like polynomials of low degree on the cube, and small
sets expand because such polynomials cannot concentrate on them.
-/

namespace TestableCodes
open Filter Finset Module

namespace Walk

/-- Hölder's inequality with the exponents `4 / 3` and `4`, for an indicator `A`. Apply Cauchy–Schwarz twice. -/
theorem holder_indicator {Ω : Type} (μ : Law Ω) {A : Ω → ℝ} (indicator : ∀ ω, A ω ^ 2 = A ω) (P : Ω → ℝ) :
    (μ.ex fun ω => A ω * P ω) ^ 4 ≤ μ.ex A ^ 3 * μ.ex fun ω => P ω ^ 4 := by
  have first : (μ.ex fun ω => A ω * P ω) ^ 2 ≤ μ.ex A * μ.ex fun ω => A ω * P ω ^ 2 := by
    simpa only [← mul_assoc, ← sq, mul_pow, indicator] using μ.ex_mul_sq_le A fun ω => A ω * P ω
  have fourth (t : ℝ) : (t ^ 2) ^ 2 = t ^ 4 := by ring
  have second : (μ.ex fun ω => A ω * P ω ^ 2) ^ 2 ≤ μ.ex A * μ.ex fun ω => P ω ^ 4 := by
    simpa only [indicator, fourth] using μ.ex_mul_sq_le A fun ω => P ω ^ (2 : ℕ)
  calc (μ.ex fun ω => A ω * P ω) ^ 4
    _ ≤ (μ.ex A * μ.ex fun ω => A ω * P ω ^ 2) ^ 2 := fourth _ ▸ pow_le_pow_left₀ (sq_nonneg _) first 2
    _ ≤ μ.ex A ^ 2 * (μ.ex A * μ.ex fun ω => P ω ^ 4) := by rw [mul_pow]; gcongr
    _ = μ.ex A ^ 3 * μ.ex fun ω => P ω ^ 4 := by ring

variable {K n d : ℕ} {ρ ε : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)} {A : V → ℝ}

/-- **A small set has little Fourier weight in low degrees**, by Hölder's inequality and hypercontractivity. -/
theorem lowWeight_le_of_small (distance : (4 * d : ℕ) < V.dual.minDist) (indicator : ∀ f, A f ^ 2 = A f) (hε : 0 ≤ ε)
    (small : (unif V).ex A ≤ ε ^ 2 / 9 ^ d) : lowWeight d A ≤ ε * (unif V).ex A := by
  have density : 0 ≤ (unif V).ex A := Law.ex_nonneg _ _ fun f => indicator f ▸ sq_nonneg _
  obtain zero | pos := le_or_gt (lowWeight d A) 0
  · exact zero.trans (mul_nonneg hε density)
  refine le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (pow_pos pos 2)) (mul_nonneg hε density)
  calc lowWeight d A ^ 2 * lowWeight d A ^ 2
    _ = ((unif V).ex fun f => A f * lowPart d A f) ^ 4 := by rw [lowPart, ex_mul_part, lowWeight]; ring
    _ ≤ (unif V).ex A ^ 3 * (unif V).ex fun f => lowPart d A f ^ 4 := holder_indicator _ indicator _
    _ ≤ (unif V).ex A ^ 3 * (9 ^ d * lowWeight d A ^ 2) := by gcongr; exact bonami distance A fun _ => id
    _ = (unif V).ex A * 9 ^ d * ((unif V).ex A * lowWeight d A) ^ 2 := by ring
    _ ≤ ε ^ 2 * ((unif V).ex A * lowWeight d A) ^ 2 := by gcongr; exact (le_div_iff₀ (by positivity)).1 small
    _ = (ε * (unif V).ex A) ^ 2 * lowWeight d A ^ 2 := by ring

variable (h : CountsErrors V Φ d (1 / 2)) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
include h hρ₀ hρ₁

/-- **A step rarely stays in a small set.** Its low degrees have little weight, and its high degrees have small
eigenvalues. -/
theorem stability_le_of_small (hε : 0 ≤ ε) (deep : ρ ^ d ≤ ε ^ 2) (indicator : ∀ f, A f ^ 2 = A f)
    (small : (unif V).ex A ≤ ε ^ 2 / 9 ^ d) : stability (noise V Φ ρ) A ≤ 2 * ε * (unif V).ex A := by
  have low : lowWeight d A ≤ ε * (unif V).ex A :=
    lowWeight_le_of_small (h.lt_minDist (by norm_num) (by omega)) indicator hε small
  have high (w : Dual F₂ V) (hw : ¬degree w ≤ d) : eigenvalue (noise V Φ ρ) w ≤ ε :=
    le_of_sq_le_sq ((eigenvalue_noise_sq_le h hρ₀ hρ₁ le_rfl (not_le.1 hw)).trans deep) hε
  calc stability (noise V Φ ρ) A
    _ = ∑ w, coeff A w ^ 2 * eigenvalue (noise V Φ ρ) w := stability_eq A _
    _ ≤ lowWeight d A + (∑ w, coeff A w ^ 2) * ε := sum_coeff_sq_mul_le A _ hε (eigenvalue_le_one _) high
    _ = lowWeight d A + (unif V).ex A * ε := by simp only [parseval, indicator]
    _ ≤ 2 * ε * (unif V).ex A := by linarith

/-- **The single errors give `N` different characters with the eigenvalue `ρ`.** -/
theorem many_large_eigenvalues (hd : 1 ≤ d) {t : ℝ} (ht : t ≤ ρ) :
    2 ^ n ≤ #{w | t ≤ eigenvalue (noise V Φ ρ) w} := by
  have located := errorSet_single (h.lt_minDist (by norm_num) (by omega : 2 * d ≤ 100 * d)) hd
  refine le_of_eq_of_le (by simp) <| card_le_card_of_injOn (s := univ)
    (fun z : Position n => syndrome V (Pi.single z 1)) (fun z _ => ?_) fun z _ z' _ same => ?_
  · exact mem_filter.2 ⟨mem_univ _, by rwa [eigenvalue_noise_single h hρ₀ hρ₁]⟩
  · simpa [located] using congrArg errorSet same

end Walk

open Walk in
/-- **Theorem 1.2 follows from Theorem 7.1.** -/
theorem ManyOddBuckets.smallSetExpanders (many : ManyOddBuckets) : SmallSetExpanders := by
  intro η hη
  obtain ⟨ρ, hρ₀, hρ₁, close⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - η ≤ ρ :=
    ⟨max (1 / 2) (1 - η), lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), le_max_right _ _⟩
  obtain ⟨d, hd, deep⟩ := exists_pow_le hρ₀.le hρ₁ (by positivity : 0 < (η / 2) ^ 2)
  obtain ⟨K, -, C, codes⟩ := many.exists_countsErrors hd one_half_pos 0
  refine ⟨1 / (C + 1), by positivity, (η / 2) ^ 2 / 9 ^ d, by positivity, frequently_atTop.2 fun m => ?_⟩
  -- The graph is the Cayley graph of the checks, written in coordinates.
  obtain ⟨n, length, V, Φ, dimension, h⟩ := codes (m + 1) (by omega)
  let e : V ≃ₗ[F₂] Fin V.dim → F₂ := (finBasis F₂ V).equivFun
  have large : 2 ^ n ≤ #{i | 1 - η ≤ (isHermitian_cayleyWalk ((noise V Φ ρ).map e)).eigenvalues i} := by
    rw [card_eigenvalues_map _ e (1 - η ≤ ·)]
    exact many_large_eigenvalues h hρ₀ hρ₁.le hd close
  -- It has at least N vertices, and at most N ^ C.
  have lower : m ≤ V.dim := by
    have vertices : 2 ^ n ≤ 2 ^ V.dim := large.trans ((card_le_univ _).trans (by simp))
    exact (Nat.le_of_succ_le (mem_Icc.1 length).1).trans ((Nat.pow_le_pow_iff_right one_lt_two).1 vertices)
  have upper : ((2 : ℝ) ^ V.dim) ^ (1 / (C + 1) : ℝ) ≤ (2 ^ n : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_natCast_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [mul_one_div, div_le_iff₀' (by positivity)]
    exact_mod_cast dimension.trans (Nat.mul_le_mul_right n C.le_succ)
  refine ⟨V.dim, lower, (noise V Φ ρ).map e, _, upper.trans (Nat.cast_le.2 large), fun S nonempty small => ?_⟩
  -- Small sets expand.
  refine le_expansion_map e hη.le (fun A indicator rare => ?_) nonempty (by simpa using small)
  exact (stability_le_of_small h hρ₀ hρ₁.le (half_pos hη).le deep indicator rare).trans_eq (by ring)

end TestableCodes
