import DepthThree.Cover
import DepthThree.Product.Criterion
import DepthThree.Product.Hankel

/-!
# A product of three polynomials (Section 12)

Of the free variables, keep the `xᵢ` with `i` in a Golomb ruler `I`, and the `y_l` with `l` in any set `J`. On these,
the forms described by `a` and `a'` differ by a random Hankel matrix, which has large rank, so the forms are nearly
orthogonal.

The paper takes `I` and `J` of equal size and then uses only some of the columns. Here `|I| = 2h` and `|J| = h` from the
start.
-/

noncomputable section

namespace DepthThree

open Filter Finset Matrix Real

variable {b : ℕ}

/-! ## Large rank gives near-orthogonality -/

theorem law_cubePoint (ι : Type) [Finite ι] : law (cubePoint : (ι → Bool) → ι → 𝔽₂) = unif _ :=
  law_bijective (Equiv.piCongrRight fun _ => (BitType.toBool (B := 𝔽₂)).symm).bijective

/-- On a subcube, a bilinear form is its free part, plus a function of `x` alone and a function of `y` alone. -/
theorem bilinear_piecewise (I J : Finset (Fin b)) (G : Fin (2 * b - 1) → 𝔽₂) (x₀ y₀ : Fin b → Bool) :
    ∃ φ ψ : (Fin b → Bool) → 𝔽₂, ∀ x y,
      ∑ i, ∑ l, G (plus i l) * cubePoint (I.piecewise x x₀) i * cubePoint (J.piecewise y y₀) l =
        φ x + (ψ y + hankel I J G *ᵥ (fun l => cubePoint y l.1) ⬝ᵥ fun i => cubePoint x i.1) := by
  refine ⟨fun x => ∑ i ∈ I, ∑ l ∈ Jᶜ, G (plus i l) * cubePoint x i * cubePoint y₀ l,
    fun y => ∑ i ∈ Iᶜ, ∑ l, G (plus i l) * cubePoint x₀ i * cubePoint (J.piecewise y y₀) l, fun x y => ?_⟩
  have free : (hankel I J G *ᵥ (fun l => cubePoint y l.1) ⬝ᵥ fun i => cubePoint x i.1) =
      ∑ i ∈ I, ∑ l ∈ J, G (plus i l) * cubePoint x i * cubePoint y l := by
    rw [← sum_coe_sort I]
    refine sum_congr rfl fun i _ => (sum_mul _ _ _).trans ?_
    rw [← sum_coe_sort J]
    exact sum_congr rfl fun l _ => mul_right_comm _ _ _
  rw [free, add_left_comm, ← sum_add_distrib, ← sum_compl_add_sum I]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp only [cubePoint, piecewise, ite_eq_right (mem_compl.1 hi)]
  · rw [← sum_compl_add_sum J]
    refine congrArg₂ _ (sum_congr rfl fun l hl => ?_) (sum_congr rfl fun l hl => ?_)
    · simp only [cubePoint, piecewise, ite_eq_left hi, ite_eq_right (mem_compl.1 hl)]
    · simp only [cubePoint, piecewise, ite_eq_left hi, ite_eq_left hl]

/-- The inner product of two subfunctions is governed by the rank of the matrix of `a' + a`. -/
theorem inner_sq_le (I J : Finset (Fin b)) (z₀ : Fin b ⊕ Fin b → Bool) (a a' : Fin (2 * b - 1) → Bool) :
    ((unif (Fin b ⊕ Fin b → Bool)).ex fun z => sign (tripleProduct b) (Sum.elim a ((I.disjSum J).piecewise z z₀)) *
      sign (tripleProduct b) (Sum.elim a' ((I.disjSum J).piecewise z z₀))) ^ 2 ≤
      (2 : ℝ) ^ (-(hankel I J (cubePoint a' + cubePoint a)).rank : ℝ) := by
  obtain ⟨φ, ψ, split⟩ := bilinear_piecewise I J (cubePoint a' + cubePoint a) (z₀ ∘ .inl) (z₀ ∘ .inr)
  have uniform (I : Finset (Fin b)) : ((unif (Fin b → Bool)).map fun x (i : I) => (cubePoint x i.1 : 𝔽₂)) = unif _ :=
    (law_comp (law_restrict Subtype.val_injective) cubePoint).trans (law_cubePoint I)
  refine le_of_eq_of_le (congrArg (· ^ 2) ?_) (lindsey (uniform I) (uniform J) _ φ ψ)
  simp only [unif_fun, Law.iid, Law.pi_sumElim, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => ?_
  have parts : (I.disjSum J).piecewise (Sum.elim x y) z₀ =
      Sum.elim (I.piecewise x (z₀ ∘ .inl)) (J.piecewise y (z₀ ∘ .inr)) :=
    funext fun v => by cases v <;> simp [piecewise]
  rw [← split, parts, sign, sign, mul_comm, ← bitSign_add]
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  rfl

/-- Half the largest number of repetitions of a difference, in a ruler with `2h` marks. -/
def repeats (h : ℕ) : ℕ := ⌈(h : ℝ) ^ (0.1 : ℝ)⌉₊

theorem nearlyOrthogonalOn_of_golomb : ∀ᶠ h : ℕ in atTop, ∀ (b : ℕ) (I J : Finset (Fin b)), #I = 2 * h → #J = h →
    IsGolomb (2 * repeats h) I → NearlyOrthogonalOn (sign (tripleProduct b)) 0.01 0.8 (I.disjSum J) := by
  let θ (h : ℕ) := ⌈(h : ℝ) ^ (0.85 : ℝ)⌉₊
  have large : ∀ᶠ h : ℕ in atTop, (2 * θ h : ℝ) ≤ h ∧
      (θ h * (h - (2 * h : ℕ) + θ h * (2 * repeats h : ℕ)) : ℝ) ≤ -((2 * h + h : ℕ) : ℝ) ^ (1 + 0.8 : ℝ) := by growth
  filter_upwards [large] with h ⟨half, exponent⟩ b I J hI hJ ruler z₀ a'
  have rank := pr_rank_small ruler J (θ h)
  rw [← pr_unif_comp (law_add_left (cubePoint a')), ← pr_unif_comp (law_cubePoint _), hI, hJ] at rank
  rw [card_disjSum, hI, hJ]
  refine le_trans (Law.pr_mono _ fun a high => not_lt.1 fun full => high.not_ge ?_)
    (rank.trans (rpow_le_rpow_of_exponent_le one_le_two exponent))
  refine abs_le_of_sq_le_sq ((inner_sq_le I J z₀ a a').trans ?_) (rpow_nonneg zero_le_two _)
  rw [← rpow_natCast, ← rpow_mul zero_le_two]
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_add] at full
  exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [h.cast_nonneg (α := ℝ)])

/-! ## The free variables contain a ruler -/

theorem pr_randomSubset_preimage {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {e : κ → ι}
    (he : Function.Injective e) (p : ℝ) (E : Finset κ → Prop) :
    ((randomSubset ι p).pr fun P => E {v | e v ∈ P}) = (randomSubset κ p).pr E := by
  simp only [randomSubset, Law.pr_map, Law.iid, ← Law.pi_map_comp (fun _ : ι => coin p) he, mem_filter, mem_univ,
    true_and]

/-- **Lemma 12.5,** for one interval. A random set of expected size `3h` almost certainly contains a ruler with `2h`
marks. -/
theorem pr_no_golomb {h w N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (mean : b * p = 3 * h) (hN : 4 * w * N ≤ h)
    (hb : b ≤ 2 ^ w) (sparse : exp 1 * b / w * p ^ 2 ≤ 1 / 4) :
    ((randomSubset (Fin b) p).pr fun P => ¬∃ I ⊆ P, #I = 2 * h ∧ IsGolomb (2 * w) I) ≤
      exp (-(h / 24)) + (1 / 2) ^ (w * N) := by
  have small := (subPoisson_binomial h0 h1 (Fintype.card (Fin b))).lower (M := 3 * h) (δ := 1 / 6)
    (by rw [Fintype.card_fin, mean]) (by positivity) (by norm_num)
  rw [← randomSubset_map_card h0 h1, Law.pr_map, show ((1 / 6) ^ 2 * (3 * h) / 2 : ℝ) = h / 24 by ring] at small
  rify at hb
  have far : _ ≤ (2 ^ w * (1 / 4) ^ w : ℝ) ^ N := (pr_far_from_golomb h0 h1 b w N).trans (by gcongr)
  rw [← mul_pow, ← pow_mul, show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num] at far
  refine (Law.pr_le_add _ fun P none => or_iff_not_imp_left.2 fun large ⟨I, sub, near, ruler⟩ => none ?_).trans
    (add_le_add small far)
  have : 5 * h < 2 * #P := by rify; linarith
  obtain ⟨I', sub', card⟩ := exists_subset_card_eq (s := I) (n := 2 * h) (by rw [mul_assoc] at hN near; omega)
  exact ⟨I', sub'.trans sub, card, ruler.subset sub'⟩

/-- A third of the number of variables that are kept. -/
def third (b : ℕ) : ℕ := ⌈√(b * logb 2 b)⌉₊

theorem tendsto_third : Tendsto third atTop atTop := by
  unfold third
  growth

private theorem eventually_failure_small : ∀ᶠ h : ℕ in atTop,
    2 * (exp (-(h / 24)) + (1 / 2) ^ (repeats h * (h / (4 * repeats h)))) ≤ (2 : ℝ) ^ (-0.01 * (3 * h : ℕ) : ℝ) := by
  have := log_two_lt_one
  growth

/-- The product satisfies the near-orthogonality condition, with `d` of order `√(b log b)`. -/
theorem nearOrthogonality_tripleProduct :
    ∀ᶠ b : ℕ in atTop, NearOrthogonality (sign (tripleProduct b)) (3 * third b) 0.01 0.8 := by
  let w (b : ℕ) := repeats (third b)
  let p (b : ℕ) : ℝ := 2 * (3 * third b : ℕ) / (b + b : ℕ)
  have large : ∀ᶠ b : ℕ in atTop, (0 : ℝ) < b ∧ p b ≤ 1 ∧ b ≤ 2 ^ w b ∧ exp 1 * b / w b * p b ^ 2 ≤ 1 / 4 := by growth
  filter_upwards [large, tendsto_third.eventually (eventually_failure_small.and nearlyOrthogonalOn_of_golomb)]
    with b ⟨b0, h1, hb, sparse⟩ ⟨total, orthogonal⟩
  refine ⟨abs_sign_le _, ?_⟩
  have side := pr_no_golomb (h := third b) (p := p b) (by dsimp only [p]; positivity) h1
    (by dsimp only [p]; push_cast; field_simp; ring) (Nat.mul_div_le _ _) hb sparse
  have left := (pr_randomSubset_preimage (ι := Fin b ⊕ Fin b) Sum.inl_injective _ _).trans_le side
  have right := (pr_randomSubset_preimage (ι := Fin b ⊕ Fin b) Sum.inr_injective _ _).trans_le side
  rw [Fintype.card_sum, Fintype.card_fin]
  refine le_trans (Law.pr_le_add _ fun P none => ?_) ((add_le_add left right).trans ((two_mul _).ge.trans total))
  refine not_and_or.1 fun ⟨⟨I, subI, hI, ruler⟩, J', subJ', hJ', _⟩ => none ?_
  obtain ⟨J, subJ, hJ⟩ := exists_subset_card_eq (s := J') (n := third b) (by omega)
  refine ⟨I.disjSum J, ?_, by rw [card_disjSum]; omega, orthogonal b I J hI hJ ruler⟩
  rintro (i | l) mem
  exacts [(mem_filter.1 (subI (inl_mem_disjSum.1 mem))).2, (mem_filter.1 (subJ' (subJ (inr_mem_disjSum.1 mem)))).2]

/-! ## The correlation bound and the circuit lower bound -/

/-- For `k` a small multiple of `√(b log b)`, the product has correlation at most `2^(-k)` with every CNF of width
`k`. -/
theorem tripleProduct_uncorrelated : ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, k ≤ c * √(b * logb 2 b) →
    cnfCorrelation k (sign (tripleProduct b)) ≤ 1 / 2 ^ k := by
  obtain ⟨c, c0, bound⟩ := criterion (ε := 0.01) (γ := 0.8) (by norm_num) (by norm_num)
  have large : ∀ᶠ b : ℕ in atTop, 4 * (3 * third b) ≤ b + b ∧ 3 ≤ √(b * logb 2 b) ∧
      logb 2 b ≤ 3 * logb 2 (3 * third b : ℕ) := by
    clear bound
    growth
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [(by clear bound large; growth : Tendsto (fun b => 3 * third b) atTop atTop).eventually bound, large,
    nearOrthogonality_tripleProduct] with b bound ⟨room, root, logs⟩ near k hk
  have lower : √(b * logb 2 b) ≤ third b := Nat.le_ceil _
  have upper : third b < √(b * logb 2 b) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  refine (bound _ _ _ k (by simpa using room) near ?_).trans ?_
  · calc _ ≤ c / 6 * √(b * logb 2 b) * (4 * √(b * logb 2 b)) :=
          mul_le_mul hk (by push_cast; linarith) (Nat.cast_nonneg _) (by positivity)
      _ = 2 / 3 * c * b * logb 2 b := by linear_combination 2 / 3 * c * mul_self_sqrt (by positivity : 0 ≤ b * logb 2 b)
      _ ≤ _ := (mul_le_mul_of_nonneg_left logs (by positivity)).trans_eq
        (by rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]; ring)
  · rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left lower c0.le, k.cast_nonneg (α := ℝ)])

end DepthThree
