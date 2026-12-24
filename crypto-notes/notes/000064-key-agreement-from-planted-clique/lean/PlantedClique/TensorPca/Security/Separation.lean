import PlantedClique.TensorPca.Security.LastLine

/-!
# Step 2 of Proposition 14.14. Separating Bob's signal from the noise

The main term is a correlation with the contraction of the tensors `γ ψ` plus noise. We expand this contraction by the
set of nodes that take Bob's tensor `ψ`. If there are none, the contraction is hard. If there are some but not all, the
cut makes it small. If all take it, it is his sign, with the coefficient `∏ α γ`, and this is nearly `∏ θ w`.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {I : Type} [Fintype I] {k m n C : ℕ} {H : Network k}

/-! ## Expanding the contraction -/

section

variable [NeZero m] (hard : HardForTests H m C) {F : (Fin k × I × Triple m → ℝ) → ℝ} (test : RealTest m C F)
  {e : Fin k → I → ℝ} (he : ∀ u, l2Norm (e u) = 1)
include hard test he

/-- Unless all nodes take the signal, the contraction has little correlation with a test. -/
theorem HardForTests.partly_le {y : H.Edge → Fin m → ℝ} (unit : ∀ e, l2Norm (y e) = 1) {U : Finset (Fin k)}
    (proper : U ≠ univ) : |(gaussian _).ex fun G => F G * H.contraction (partly H U y (along e G))| ≤ (√m)⁻¹ := by
  have one := one_le_cast m
  obtain rfl | ⟨u, inside⟩ := U.eq_empty_or_nonempty
  · -- If none takes it, this is the hardness of the network.
    calc _ ≤ 1 / (m : ℝ) := hard.along test he
      _ ≤ (√m)⁻¹ := by rw [one_div]; gcongr; exact Real.sqrt_le_self_iff.2 (.inr one)
  · -- Otherwise the contraction itself is small, by (Cut).
    obtain ⟨w, outside⟩ := not_forall.1 (mt eq_univ_of_forall proper)
    have cut := contraction_cut H unit inside outside
    rw [← gaussian_map_along he, Random.MeanLE.map_iff (hf := cut.measurable)] at cut
    exact (cut.bounded_mul test.bounded test.measurable).abs_ex_le

/-- Against a test, multiples of a signal plus noise have nearly the contraction of these multiples alone. -/
theorem HardForTests.shifted {b : ℝ} {ψ : Fin k → Triple m → ℝ} (bob : IsSignal H b ψ) (γ : Fin k → ℝ) :
    |((gaussian _).ex fun G => F G * H.contraction fun q => γ q.1 * ψ q.1 q.2 + along e G q)
      - (∏ u, γ u / threshold m) * (b * (gaussian _).ex F)| ≤ (∏ u, (|γ u / threshold m| + 1)) / √m := by
  obtain ⟨σ, y, unit, sign, tensors⟩ := bob
  -- There is one term for each set `U` of nodes that take the signal.
  let term (U : Finset (Fin k)) : ℝ := (∏ u ∈ U, γ u / threshold m * sgn (σ u))
    * (gaussian _).ex fun G => F G * H.contraction (partly H U y (along e G))
  have expand :
      ((gaussian _).ex fun G => F G * H.contraction fun q => γ q.1 * ψ q.1 q.2 + along e G q) = ∑ U, term U := by
    have scale (u i) : γ u * ψ u i = γ u / threshold m * sgn (σ u) * (threshold m * nodeTensor H y u i) := by
      have pos := threshold_pos m
      simp only [tensors, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [scale, contraction_add H fun u => γ u / threshold m * sgn (σ u), mul_sum, mul_left_comm (F _), term,
      ← Random.ex_const_mul]
    refine integral_finsetSum _ fun U _ => .const_mul ?_ _
    simp only [mul_comm (F _), contraction_eq_sum, along]
    exact .mul_bounded (by integrable_by_growth) test.measurable test.bounded
  -- The term of the full set is the sign of the signal, and every other term is small.
  have all : term univ = (∏ u, γ u / threshold m) * (b * (gaussian _).ex F) := by
    have one (z) : H.contraction (partly H univ y z) = 1 :=
      (congrArg _ (funext fun _ => ite_eq_left (mem_univ _))).trans (contraction_signal H unit)
    simp only [term, one, mul_one, prod_mul_distrib, sign, mul_assoc]
  have other {U} (proper : U ≠ univ) : |term U| ≤ (∏ u ∈ U, |γ u / threshold m|) * (√m)⁻¹ := by
    simp only [term, abs_mul, abs_prod, abs_sgn, mul_one]
    grw [hard.partly_le test he unit proper]
  calc _ = |∑ U ∈ univ.erase univ, term U| := by
        rw [expand, ← all, ← add_sum_erase _ _ (mem_univ univ), add_sub_cancel_left]
    _ ≤ ∑ U ∈ univ.erase univ, (∏ u ∈ U, |γ u / threshold m|) * (√m)⁻¹ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U mem => other (ne_of_mem_erase mem))
    _ ≤ ∑ U : Finset (Fin k), (∏ u ∈ U, |γ u / threshold m|) * (√m)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by rw [prod_add_one, powerset_univ, div_eq_mul_inv, sum_mul]

end

/-! ## The main term, given the cores -/

section

variable [NeZero n] (hard : HardForTests H (side k n) C) {f : Outcomes k n → ℝ} (test : RunTest C f) {b : ℝ}
  {ψ : Tensors k n} (bob : IsSignal H b ψ) {ω : Cores k n} (regular : ∀ u, (ω u).Regular)

include hard test bob regular in
/-- First keep only the part of the main term in which all nodes take Bob's tensor. -/
theorem mainTerm_expand :
    |mainTerm H ψ f ω - (∏ u, (ω u).α * (ω u).γ) * (b * (gaussian _).ex fun G => f (outcomes ω ψ G))|
      ≤ (∏ u, nodeSize k n (ω u)) / √(side k n) := by
  have shifted :=
    hard.shifted (test.given_cores ω ψ) (fun u => (regular u).orthonormal.l2Norm_line) bob fun u => (ω u).γ
  have large := (Real.one_le_sqrt.2 (one_le_cast (side k n))).trans (sqrt_le_threshold _)
  simp only [mainTerm, nodeSize]
  generalize threshold (side k n) = T at *
  have pos : 0 < T := by linarith
  -- Multiply this estimate by the factors `T α`, where `T = M ^ (1/4)`, and compare with `nodeSize` at each node.
  have factors : ∏ u, (ω u).α * (ω u).γ = (∏ u, T * (ω u).α) * ∏ u, (ω u).γ / T :=
    (prod_congr rfl fun u _ => by field_simp).trans prod_mul_distrib
  have node (α γ x : ℝ) : |T * α| * (|γ / T| + 1) ≤ |T * α| + (|x| + T * |α * γ - x|) :=
    calc _ = |T * α| + |α * γ| := by simp only [abs_mul, abs_div, abs_of_pos pos]; field_simp; ring
      _ ≤ _ := by linarith [abs_sub_abs_le_abs_sub (α * γ) x, le_mul_of_one_le_left (abs_nonneg (α * γ - x)) large]
  calc _ ≤ |∏ u, T * (ω u).α| * ((∏ u, (|(ω u).γ / T| + 1)) / √(side k n)) := by
        rw [factors, mul_assoc, ← mul_sub, abs_mul]
        gcongr
        exact shifted
    _ = (∏ u, |T * (ω u).α| * (|(ω u).γ / T| + 1)) / √(side k n) := by rw [abs_prod, prod_mul_distrib, mul_div_assoc]
    _ ≤ _ := by gcongr with u; exact node ..

/-- If the factors of two products differ by little, then so do the products. One inequality says both that `b` is at
most `N` and that `a` is within `N / L` of it, and in this form it passes to products. -/
private theorem abs_prod_sub_prod_le {ι : Type} (s : Finset ι) {a b N : ι → ℝ} {L : ℝ} (large : 1 ≤ L)
    (close : ∀ i, |b i| + L * |a i - b i| ≤ N i) :
    |∏ i ∈ s, b i| + L * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∏ i ∈ s, N i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [prod_insert hi]
    generalize ∏ i ∈ s, a i = A, ∏ i ∈ s, b i = B at ih
    have pos : 0 < L := by linarith
    have split : |a i * A - b i * B| ≤ |b i| * |A - B| + |a i - b i| * |B| + |a i - b i| * |A - B| := by
      simp only [← abs_mul]
      exact le_of_eq_of_le (congrArg _ (by ring)) (abs_add_three _ _ _)
    calc _ ≤ (|b i| + L * |a i - b i|) * (|B| + L * |A - B|) := by
          rw [abs_mul]
          linarith [mul_le_mul_of_nonneg_left split pos.le,
            le_mul_of_one_le_left (show 0 ≤ L * (|a i - b i| * |A - B|) by positivity) large]
      _ ≤ _ := mul_le_mul (close i) ih (by positivity) (le_trans (by positivity) (close i))

/-- Then replace each `α γ` by `θ w`. -/
theorem coefficient_near (ω : Cores k n) :
    |∏ u, (ω u).α * (ω u).γ - ∏ u, bobGain k n * (ω u).w| ≤ (∏ u, nodeSize k n (ω u)) / √(side k n) := by
  have root := Real.one_le_sqrt.2 (one_le_cast (side k n))
  have node (u) : |bobGain k n * (ω u).w| + √(side k n) * |(ω u).α * (ω u).γ - bobGain k n * (ω u).w|
      ≤ nodeSize k n (ω u) :=
    le_add_of_nonneg_of_le (abs_nonneg _) (by gcongr; exact sqrt_le_threshold _)
  rw [le_div_iff₀' (by linarith)]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (abs_prod_sub_prod_le univ root node)

include hard test bob regular in
/-- So the main term is nearly `∏ θ w` times Bob's sign times the mean of Eve's test. -/
theorem mainTerm_near :
    |mainTerm H ψ f ω - (∏ u, bobGain k n * (ω u).w) * (b * (gaussian _).ex fun G => f (outcomes ω ψ G))|
      ≤ 2 / √(side k n) * ∏ u, nodeSize k n (ω u) := by
  have expand := mainTerm_expand hard test bob regular
  have bounded : |b * (gaussian _).ex fun G => f (outcomes ω ψ G)| ≤ 1 := by
    rw [abs_mul, bob.abs_sign, one_mul]
    exact Random.abs_ex_le_const _ fun _ => test.bounded _
  generalize (b * (gaussian _).ex fun G => f (outcomes ω ψ G)) = y at *
  have replace : |(∏ u, (ω u).α * (ω u).γ) * y - (∏ u, bobGain k n * (ω u).w) * y|
      ≤ (∏ u, nodeSize k n (ω u)) / √(side k n) := by
    grw [← sub_mul, abs_mul, bounded, mul_one, coefficient_near ω]
  exact (abs_sub_le _ _ _).trans ((add_le_add expand replace).trans_eq (by ring))

end

/-! ## Averaging over the cores -/

/-- The product of the numbers `w` of all nodes, where `x` lists the numbers `α β`. These lie in `[-1, 1]` with
probability 1, and we clip them so that the product is bounded everywhere. -/
def prodW (n : ℕ) (x : Fin k → ℝ) : ℝ := ∏ u, sqrtM k n * clip (x u)

@[fun_prop] theorem measurable_prodW : Measurable (prodW (k := k) n) := by unfold prodW; fun_prop

theorem abs_prodW_mul_le [NeZero n] (x : Fin k → ℝ) {y : ℝ} (bounded : |y| ≤ 1) : |prodW n x * y| ≤ sqrtM k n ^ k := by
  simp only [prodW, abs_mul, abs_prod, abs_of_pos (sqrtM_pos k n)]
  grw [bounded, abs_clip_le]
  simp

/-- The mean of `f ∏ w` in a null run in which Bob has the signal `ψ`. -/
def nullMean (f : Outcomes k n → ℝ) (ψ : Tensors k n) : ℝ :=
  (Random.pi fun u => conversation n (turnCount k) (bobStrength k n / 3) 0 (ψ u)).ex fun o =>
    prodW n (fun u => (o u).α * (o u).β) * f o

@[fun_prop] theorem measurable_nullMean {f : Outcomes k n → ℝ} (hf : Measurable f) : Measurable (nullMean f) := by
  unfold nullMean; fun_prop

/-- The numbers `w` depend only on the cores. -/
theorem nullMean_eq [NeZero k] [NeZero n] {f : Outcomes k n → ℝ} (test : RunTest C f) {ψ : Tensors k n}
    (unit : ∀ u, l2Norm (ψ u) = 1) :
    nullMean f ψ = (cores k n).ex fun ω => (∏ u, (ω u).w) * (gaussian _).ex fun G => f (outcomes ω ψ G) := by
  have hf := test.measurable
  rw [nullMean, ex_null_conversations unit (by fun_prop) fun o => abs_prodW_mul_le _ (test.bounded o)]
  refine Random.ex_congr_ae (ae_cores.mono fun ω regular => ?_)
  have unclipped : prodW n (fun u => (ω u).α * (ω u).β) = ∏ u, (ω u).w := prod_congr rfl fun u _ => by
    rw [Core.w, sqrt_rows, clip_of_abs_le]
    exact (abs_mul _ _).trans_le (mul_le_one₀ (regular u).abs_α_le (abs_nonneg _) (regular u).abs_β_le)
  rw [← unclipped, ← Random.ex_const_mul]
  rfl

/-- **Step 2.** Given Bob's signal, the mean of the main term is nearly `θ ^ k` times the mean of `b f ∏ w` in a null
run, where `b` is his sign. -/
theorem from_contraction_to_bob (k C : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, ∀ {H : Network k} {f b ψ},
    HardForTests H (side k n) C → RunTest C f → IsSignal H b ψ →
      |(cores k n).ex (mainTerm H ψ f) - bobGain k n ^ k * (b * nullMean f ψ)| ≤ (n : ℝ) ^ (2 * k) / √(side k n) := by
  filter_upwards [meanLE_nodeSize k, eventually_neZero, eventually_ge_atTop 12]
    with n size _ large H f b ψ hard test bob
  have hf := test.measurable
  -- The nodes are independent, so their factors multiply.
  have errors : (cores k n).MeanLE (fun ω => 2 / √(side k n) * ∏ u, nodeSize k n (ω u))
      (n ^ (2 * k) / √(side k n)) := by
    refine ((Random.MeanLE.pi_prod fun _ : Fin k => size).const_mul (by positivity)).mono ?_
    rw [Fin.prod_const, div_mul_eq_mul_div]
    gcongr ?_ / _
    calc 2 * (6 * n : ℝ) ^ k ≤ 2 ^ k * (6 * n : ℝ) ^ k := by gcongr; exact le_self_pow₀ one_le_two (NeZero.ne k)
      _ = (12 * n : ℝ) ^ k := by rw [← mul_pow, ← mul_assoc]; norm_num
      _ ≤ (n * n : ℝ) ^ k := by gcongr; exact_mod_cast large
      _ = _ := by ring
  simp only [nullMean_eq test bob.unit, ← Random.ex_const_mul (cores k n)]
  refine (errors.of_le (ae_cores.mono fun ω regular => ?_)).abs_ex_sub_le
  rw [mul_left_comm b, ← mul_assoc, ← Fin.prod_const, ← prod_mul_distrib]
  exact mainTerm_near hard test bob regular

end PlantedClique.Pca
