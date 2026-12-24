import PlantedClique.TensorPca.Security.Separation
import PlantedClique.TensorPca.Security.ReplyLast
import PlantedClique.Signs.Completion

/-!
# Step 3 of Proposition 14.14. Bob's sign

In a null run, fix all messages but Bob's replies. A reply can be made from a spike in fresh noise, by applying a
multiple of `Yᵀ` and adding more noise. The direction of the spike is hidden, so Lemma 14.9 applies once more. The term
of degree `k` is a correlation with the hard contraction, and what is left has degree `k + 2` in Bob's strength `r'`.

The paper divides `Y` by `3 √M`, and ends with `O(n ^ (2 k + 2) r' ^ (k + 2))`. We divide it by `n ^ (3/4) √M`, and our
form of Lemma 14.9 loses `n²` in each degree. So we end with the larger `(n³ r') ^ (k + 2)`, and make up for this by
taking a network with at least 16 nodes.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {k m n t C : ℕ} {r : ℝ}

/-! ## Spikes in noise hide their sign -/

/-- Below the degree `k + 2`, parity leaves only the linear term of a test. -/
theorem oddMean_sub_linearTerm {F : (Fin k × I × Triple m → ℝ) → ℝ} (test : RealTest m C F) (r a : ℝ) (c φ) :
    (oddMean fun σ => (gaussian _).ex fun G => F (r • spikes σ (a * threshold m) c φ + G))
        - (r * a) ^ k * linearTerm F 0 c φ
      = oddMean fun σ => taylorRemainder F (k + 2) r (spikes σ (a * threshold m) c φ) := by
  have low : (oddMean fun σ => lowTerms F (k + 2) r 0 0 (spikes σ (a * threshold m) c φ))
      = (r * a) ^ k * linearTerm F 0 c φ := by
    simp only [lowTerms, linearTerm]
    rw [oddMean_ex fun _ => integrable_lowTerms test.measurable test.bounded .., ← Random.ex_const_mul]
    refine Random.ex_congr _ fun G => ?_
    simp only [spikes_self]
    simp only [spikes_dotProduct, zero_add, oddMean_mul_const, oddMean_low_terms, spikeProduct, prod_mul_distrib,
      Fin.prod_const, Pi.zero_apply, add_zero]
    ring
  rw [← low, ← oddMean_sub]
  simp only [lowTerms, zero_add, ex_truncatedDensity_mul test.measurable test.bounded, sub_sub_cancel]

/-- The last number of a hidden direction is at most `√n / n ^ (t / 4)`, and a weak strength absorbs the `√n`. -/
private theorem abs_coefficient_le [NeZero n] {Us : Bases n t} {d : Vec n t} (hides : Hides Us d) (weak : Weak n r) :
    |r * √(√n) ^ t * d ⬝ᵥ Us.line| ≤ 1 := by
  have one := one_le_cast n
  have low := weak.nonneg
  have small := calc
    √(√n) ^ t * |d ⬝ᵥ Us.line| ≤ √n := (le_div_iff₀' (by positivity)).1 hides.abs_dotProduct_line_le
    _ ≤ (n : ℝ) ^ 4 := (Real.sqrt_le_self_iff.2 (.inr one)).trans (le_self_pow₀ one four_ne_zero)
  calc _ = r * (√(√n) ^ t * |d ⬝ᵥ Us.line|) := by rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    _ ≤ 1 / (n : ℝ) ^ 4 * (n : ℝ) ^ 4 := by grw [weak.le, small]
    _ = 1 := by field_simp

/-- So the mean of the linear term is small: it is a correlation with the hard contraction, times at most 1. -/
theorem abs_ex_linearTerm_le [NeZero m] [NeZero n] {H : Network k} {Us : Fin k → Bases n t} {d F}
    (hard : HardForTests H m C) (hides : ∀ u, Hides (Us u) (d u)) (unit : ∀ u, l2Norm (d u) = 1) (test : RealTest m C F)
    (weak : Weak n r) : |(unknowns H m Us d).ex fun (c, φ) => (r * √(√n) ^ t) ^ k * linearTerm F 0 c φ| ≤ 1 / m :=
  calc _ = (∏ u, |r * √(√n) ^ t * d u ⬝ᵥ (Us u).line|)
          * |(gaussian _).ex fun G => F G * H.contraction (along (fun u => (Us u).line) G)| := by
        rw [← abs_prod, ← abs_mul, prod_mul_distrib, Fin.prod_const, mul_assoc, Random.ex_const_mul,
          ex_linearTerm (fun u => (hides u).1) unit test]
        simp only [Pi.zero_apply, add_zero]
        rfl
    _ ≤ 1 * (1 / m) :=
        mul_le_mul (prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => abs_coefficient_le (hides u) weak)
          (hard.along test fun u => (hides u).1.l2Norm_line) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Without a filter, a test's correlation with the sign of a signal has degree `k + 2` in the strength, apart from an
error of `O(1 / m)`. -/
theorem spikes_hide_sign (odd : HardAtOddOrders) (k t C : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {Us : Fin k → Bases n t} {d F r}, HardForTests H (side k n) C → (∀ u, Hides (Us u) (d u)) →
    (∀ u, l2Norm (d u) = 1) → RealTest (side k n) C F → Weak n r →
      |oddMean fun σ => (unknowns H (side k n) Us d).ex fun (c, φ) => (gaussian _).ex fun G =>
        F (r • spikes σ (amplitude k n t) c φ + G)| ≤ (n ^ 2 * r) ^ (k + 2) + 2 / side k n := by
  filter_upwards [spikes_remainder odd k t C (30 * k ^ 2) (D := k + 2) (by omega), eventually_neZero]
    with n remainder _ H Us d F r hard hides unit test weak
  have hF := test.measurable
  -- The terms of degree `k + 2` or more are small, by Lemma 14.9.
  have high := meanLE_oddMean (remainder H hides unit test weak)
  simp only [amplitude, ← oddMean_sub_linearTerm test, ← cast_side] at high
  -- So is the term of degree `k`, by Lemma 14.10.
  have low := abs_ex_linearTerm_le hard hides unit test weak
  rw [oddMean_ex fun σ => .of_bounded (by fun_prop) fun _ => Random.abs_ex_le_const _ fun _ => test.bounded _]
  calc _ ≤ (n ^ 2 * r) ^ (k + 2) + 1 / (side k n : ℝ) + 1 / side k n :=
        (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add high.abs_ex_sub_le low)
    _ = _ := by ring

/-! ## The reply is a linear image of a spike in noise -/

/-- A test of matrices `S Bᵀ` in noise is a test of the matrices `S` in noise, if each `B` has norm at most 1. The new
test multiplies its input by `Bᵀ`, and adds the noise that is then missing. -/
theorem RealTest.exists_of_mul [DecidableEq J] {f : (Fin k → Matrix I J ℝ) → ℝ} (test : RealTest m C f)
    {B : Fin k → Matrix J K ℝ} (short : ∀ u, (B u).opNorm ≤ 1) : ∃ F : (Fin k × I × K → ℝ) → ℝ, RealTest m C F ∧
      ∀ S, (Random.pi fun u => withNoise (slice S u * (B u)ᵀ)).ex f = (gaussian _).ex fun G => F (S + G) := by
  have hf := test.measurable
  have each (S : Matrix I K ℝ) (u) : withNoise (S * (B u)ᵀ) = (gaussianMatrix I K).bind fun G =>
      (gaussianMatrix I J).map fun N => (S + G) * (B u)ᵀ + N * (complement (B u))ᵀ := by
    conv_lhs => rw [withNoise, ← gaussianMatrix_top_up (mul_transpose_add_complement (short u))]
    flatten
    simp only [Matrix.add_mul, add_assoc]
  refine ⟨fun X => ((gaussianMatrix I J).iid (Fin k)).ex fun N =>
    f fun u => slice X u * (B u)ᵀ + N u * (complement (B u))ᵀ, ?_, fun S => ?_⟩
  · exact .mix _ fun N => test.comp (by unfold slice; fun_prop)
  simp only [each]
  rw [Random.pi_bind _, Random.ex_bind_of_bounded _ test.bounded, ← Random.iid, gaussianMatrix_iid, Random.ex_map _]
  exact Random.ex_congr _ fun G => by rw [Random.pi_map _, Random.ex_map _]; rfl

/-- So if the other messages are typical, the replies hide Bob's sign as spikes in noise would. -/
theorem replies_hide_sign (odd : HardAtOddOrders) (k C : ℕ) (hk : 2 ≤ k) : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f : Outcomes k n → ℝ} {ω : Fin k → Unanswered n _ _}, HardForTests H (side k n) C → RunTest C f →
    (∀ u, l2Norm (ω u).d = 1) → (∀ u, (ω u).Typical) →
      |oddMean fun σ => answeredMean H (bobStrength k n / 3) f ω σ|
        ≤ (n ^ 3 * bobStrength k n) ^ (k + 2) + 2 / side k n := by
  have : NeZero k := ⟨by omega⟩
  filter_upwards [spikes_hide_sign odd k (turnCount k) C, eventually_neZero]
    with n hidden _ H f ω hard test unit typical
  have one := one_le_cast n
  -- Scale each first message down to a norm of at most 1.
  let B (u : Fin k) := (n * amplitude k n (turnCount k))⁻¹ • (ω u).Y
  have short (u) : (B u).opNorm ≤ 1 := by
    rw [opNorm_real_smul, abs_of_pos (by positivity)]
    exact inv_mul_le_one_of_le₀ (typical u).1 (by positivity)
  -- The mean of the reply is the image, under this map, of a spike that is `n` times as strong.
  have means (s : ℝ) (σ) (d : Fin k → Vec n (turnCount k)) (ψ : Tensors k n) (u) :
      s • vecMulVec (d u) ((ω u).Y *ᵥ (sgn (σ u) • ψ u))
        = slice ((n * s) • spikes σ (amplitude k n (turnCount k)) d ψ) u * (B u)ᵀ := by
    ext i j
    simp only [B, Matrix.smul_apply, vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, slice, of_apply, spikes,
      Pi.smul_apply, transpose_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by field_simp
  -- So Eve's test of the replies is a test of such spikes in noise.
  have replies : RealTest (side k n) C fun X : Fin k → Wide n _ => f fun u => (ω u).outcome (X u) :=
    (test.efficient (fun u => (ω u).bases) (fun u => (ω u).α) fun u => (ω u).β).comp
      (g := fun X => (fun u => (ω u).Y, X))
  obtain ⟨F, hF, same⟩ := replies.exists_of_mul short
  simp only [answeredMean, Unanswered.answer, means, same]
  refine (hidden hard (fun u => (typical u).2) unit hF (weak_bob k hk)).trans ?_
  gcongr ?_ ^ _ + _
  linarith [show 0 < (n : ℝ) ^ 3 * bobStrength k n by positivity]

/-! ## Averaging over the other messages -/

/-- The mean of `b f ∏ w` in a null run, where `b` is Bob's sign. -/
def bobCorrelation (H : Network k) (f : Outcomes k n → ℝ) : ℝ := bobMean H fun b ψ => b * nullMean f ψ

/-- Clipping can only make the product of the numbers `w` smaller. -/
private theorem abs_prodW_le (x : Fin k → ℝ) : |prodW n x| ≤ ∏ u, |sqrtM k n * x u| := by
  simp only [prodW, abs_prod, abs_mul]
  gcongr ∏ u, _ * ?_ with u
  simpa using abs_clip_sub_clip_le (x u) 0

section

variable [NeZero n] {F : Wide n (turnCount k)} (hF : F * Fᵀ = 1) (H : Network k) {f : Outcomes k n → ℝ}
  (test : RunTest C f)
include hF test

/-- The numbers `w` are fixed before Bob's signs and replies are drawn. -/
theorem bobCorrelation_eq : bobCorrelation H f = ((unanswered _ F).iid (Fin k)).ex fun ω =>
    prodW n (fun u => (ω u).α * (ω u).β) * oddMean fun σ => answeredMean H (bobStrength k n / 3) f ω σ := by
  have hf := test.measurable
  let g (o : Outcomes k n) : ℝ := prodW n (fun u => (o u).α * (o u).β) * f o
  have hg : Measurable g := by simp only [g]; fun_prop
  have bounded (o) : |g o| ≤ sqrtM k n ^ k := abs_prodW_mul_le _ (test.bounded o)
  calc bobCorrelation H f
      = oddMean fun σ => ((unanswered _ F).iid (Fin k)).ex fun ω => answeredMean H (bobStrength k n / 3) g ω σ := by
        simp only [← ex_replies_last H hF hg bounded]
        simp only [bobCorrelation, bobMean, oddMean, nullMean, Random.ex_const_mul, g]
    _ = _ := by
        rw [oddMean_ex fun σ => .of_bounded (by fun_prop) fun ω => abs_answeredMean_le H bounded ω σ]
        simp only [answeredMean, g, Random.ex_const_mul, oddMean_const_mul]

/-- Each is at most 1 on average, and at most `√M` always. So a bound that holds for typical messages carries over. -/
theorem abs_bobCorrelation_le [NeZero k] {ε δ : ℝ} (nonneg : 0 ≤ ε)
    (usually : ∀ {ω : Fin k → Unanswered n _ _}, (∀ u, l2Norm (ω u).d = 1) → (∀ u, (ω u).Typical) →
      |oddMean fun σ => answeredMean H (bobStrength k n / 3) f ω σ| ≤ ε)
    (rare : (((unanswered _ F).iid (Fin k)).pr fun ω => ∃ u, ¬(ω u).Typical) ≤ δ) :
    |bobCorrelation H f| ≤ ε + sqrtM k n ^ k * δ := by
  have hf := test.measurable
  have average : ((unanswered (Triple (side k n)) F).iid (Fin k)).MeanLE
      (fun ω => ε * ∏ u, |sqrtM k n * ((ω u).α * (ω u).β)|) ε := by
    simpa only [sqrt_rows, prod_const_one, mul_one] using
      (Random.MeanLE.pi_prod fun _ : Fin k => (unanswered_product (C := Triple (side k n)) hF).abs).const_mul nonneg
  rw [bobCorrelation_eq hF H test]
  refine (average.of_rare rare (pow_pos (sqrtM_pos k n) k).le ?_ (hf := by unfold oddMean; fun_prop)).abs_ex_le
  filter_upwards [Random.ae_pi fun _ => ae_unanswered hF] with ω regular
  refine ⟨abs_prodW_mul_le _ (abs_oddMean_le (abs_answeredMean_le H test.bounded ω)), fun typical => ?_⟩
  grw [abs_mul, mul_comm, usually (fun u => (regular u).1) (not_exists_not.1 typical), abs_prodW_le]

end

/-- **Step 3,** with a larger bound than the paper's. In a null run, Eve's correlation with Bob's sign has degree
`k + 2` in his strength, apart from an error of `O(1 / m)`. -/
theorem bob_sign_is_hidden (odd : HardAtOddOrders) (k C : ℕ) (hk : 2 ≤ k) : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f : Outcomes k n → ℝ}, HardForTests H (side k n) C → RunTest C f →
      |bobCorrelation H f| ≤ (n ^ 3 * bobStrength k n) ^ (k + 2) + 3 / side k n := by
  have : NeZero k := ⟨by omega⟩
  -- Atypical messages should add at most `1 / m`, so we ask for a probability of at most `1 / (√M ^ k m)`.
  obtain ⟨A, power⟩ : ∃ A : ℕ, ∀ n : ℕ, (n : ℝ) ^ A = sqrtM k n ^ k * side k n :=
    ⟨45 * k ^ 2 * k + 30 * k ^ 2, fun n => by rw [sqrtM_eq, cast_side]; ring⟩
  filter_upwards [replies_hide_sign odd k C hk, unanswered_typical k (A + 1), eventually_ge_atTop k]
    with n hidden typical large H f hard test
  have : NeZero n := ⟨by omega⟩
  obtain ⟨U, hU⟩ := exists_frame (card_le_card_succ n (turnCount k))
  calc |bobCorrelation H f|
      ≤ (n ^ 3 * bobStrength k n) ^ (k + 2) + 2 / side k n + sqrtM k n ^ k * (1 / (n : ℝ) ^ A) :=
        abs_bobCorrelation_le (F := Uᵀ) hU H test (by positivity) (hidden hard test)
          (pr_some_node_le (typical _ hU) large)
    _ = _ := by rw [power]; field_simp; ring

end PlantedClique.Pca
