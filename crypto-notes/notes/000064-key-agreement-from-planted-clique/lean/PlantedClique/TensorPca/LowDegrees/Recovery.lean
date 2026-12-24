import PlantedClique.Signs.Completion
import PlantedClique.TensorPca.LowDegrees.FixedSample
import PlantedClique.TensorPca.LowDegrees.Ratios
import PlantedClique.TensorPca.Tame
import Shared.Probability.Gaussian.Distance

/-!
# From detecting a spike to finding it

This is Step 4 of Lemma 14.9. Contract one leg of an instance with a unit vector `v`. What remains is an instance of one
order less, whose signal-to-noise ratio has been multiplied by `⟨v, x⟩`. So a test that detects spikes tells whether `v`
is nearly orthogonal to the secret, and that is enough to find the secret.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset Matrix MeasureTheory

variable {P n B N W Z : ℕ} {σ ζ t : ℝ} {v x : Fin n → ℝ} {F : Tensor P n → ℝ}

/-! ## Contracting one leg -/

/-- The linear map that contracts the first leg of a tensor with `v`. -/
def slicing (P : ℕ) (v : Fin n → ℝ) : Matrix (Fin P → Fin n) (Fin (P + 1) → Fin n) ℝ :=
  .of fun i c => if Fin.tail c = i then v (c 0) else 0

theorem slicing_mulVec (T : Tensor (P + 1) n) (i : Fin P → Fin n) :
    (slicing P v *ᵥ T) i = ∑ u, v u * T (Fin.cons u i) := by
  refine (Fintype.sum_of_injective (fun u => (Fin.cons u i : Fin (P + 1) → Fin n))
    (fun _ _ same => by simpa using congrFun same 0) _ _ (fun c other => ?_) (by simp [slicing])).symm
  have differs : Fin.tail c ≠ i := by rintro rfl; exact other ⟨c 0, Fin.cons_self_tail c⟩
  simp [slicing, differs]

/-- For a unit vector the rows are orthonormal, so the noise stays standard. -/
theorem slicing_orthonormal (hv : l2Norm v = 1) : slicing P v * (slicing P v)ᵀ = 1 := Matrix.ext fun i i' =>
  (slicing_mulVec (slicing P v i') i).trans <| by
    rw [Matrix.one_apply]
    by_cases same : i = i' <;> simp [slicing, same, ← dotProduct.eq_1, dotProduct_self_of_unit hv]

theorem slicing_spiked (G : Tensor (P + 1) n) :
    slicing P v *ᵥ spiked σ x G = spiked (σ * (v ⬝ᵥ x)) x (slicing P v *ᵥ G) := funext fun i => by
  simp only [slicing_mulVec, spiked, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct, mul_sum, sum_mul,
    ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Contracting an instance with a unit vector `v` leaves an instance whose ratio is multiplied by `⟨v, x⟩`. -/
theorem pr_slicing (hv : l2Norm v = 1) (E : Tensor P n → Prop) (hE : Measurable E) :
    ((gaussian _).pr fun G => E (slicing P v *ᵥ spiked σ x G))
      = (gaussian _).pr fun G => E (spiked (σ * (v ⬝ᵥ x)) x G) := by
  rw [← gaussian_map_orthonormal_rows (slicing_orthonormal (P := P) hv), Random.pr_map]
  simp only [slicing_spiked]

/-! ## Detectors -/

/-- Instances with nearby spikes are statistically close. -/
theorem pr_spiked_le (hx : l2Norm x = 1) (σ σ' : ℝ) (E : Tensor P n → Prop) (hE : Measurable E) :
    ((gaussian _).pr fun G => E (spiked σ x G)) ≤ ((gaussian _).pr fun G => E (spiked σ' x G)) + |σ - σ'| := by
  let shift := (σ - σ') • tensorPower P x
  let shifted := (gaussian _).map (shift + ·)
  have event : Measurable fun G => E (spiked σ' x G) := by fun_prop
  have moved (G : Tensor P n) : spiked σ' x (shift + G) = spiked σ x G :=
    funext fun i => by simp only [shift, spiked, tensorPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← sub_le_iff_le_add']
  calc _ = (shifted.pr fun G => E (spiked σ' x G)) - (gaussian _).pr fun G => E (spiked σ' x G) := by
        rw [Random.pr_map]; simp only [moved]
    _ ≤ shifted.toMeasure.statDist (stdGaussian _) := le_of_abs_le (Measure.abs_sub_le_statDist event.setOf)
    _ ≤ √(shift ⬝ᵥ shift) / √(2 * Real.pi) := by rw [Random.toMeasure_map]; exact statDist_stdGaussian_shift_le shift
    _ ≤ √(shift ⬝ᵥ shift) := div_le_self (by positivity) (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
    _ = |σ - σ'| := by
        rw [dotProduct_self_eq_l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg _), l2Norm_real_smul, l2Norm_tensorPower, hx]
        simp

/-- Except with probability `ζ`, the function `F` is at most `t` on noise, and above `5 t` on an instance whose ratio
lies between `σ / (100 n)` and `σ` in absolute value. This holds for every secret. A precision of `1 / Z²` in the input
and of `1 / Z` in the value is enough to see the difference. -/
structure Detector (σ ζ t : ℝ) (Z : ℕ) (F : Tensor P n → ℝ) : Prop where
  measurable : Measurable F
  lipschitz : ∀ T T', |F T - F T'| ≤ Z * l2Norm (T - T')
  visible : 1 / Z ≤ t
  quiet : ((gaussian _).pr fun G => t < F G) ≤ ζ
  loud : ∀ (x : Fin n → ℝ) (s : ℝ), l2Norm x = 1 → 0.01 / n ≤ |s| → |s| ≤ 1 →
    ((gaussian _).pr fun G => F (spiked (σ * s) x G) ≤ 5 * t) ≤ ζ

/-- The value of `F` on a tensor of the next order, after contracting it in the direction of `v`. -/
def inDirection (F : Tensor P n → ℝ) (v : Fin n → ℝ) (T : Tensor (P + 1) n) : ℝ := F (slicing P (unit v) *ᵥ T)

/-- The solver's answer, given an estimate of the detector's value for each direction. A direction passes as orthogonal
if its estimate is low. -/
def recovered (N : ℕ) (t : ℝ) (estimate : (Fin n → ℝ) → ℝ) : Fin n → ℝ := ratios N fun v => v = 0 ∨ estimate v ≤ 3 * t

/-- A small circuit computes the answer from the estimates. -/
theorem easyReal_recovered : ∃ K : ℕ, ∀ (X : Type) [Bits X] (n N Z : ℕ) (t : ℝ) (g : (Fin n → ℝ) → X → ℝ), 2 ≤ Z →
    n ≤ Z → N ≤ Z → (∀ v, EasyReal Z (g v)) → ∀ i, EasyReal (Z ^ K) fun w => recovered N t (g · w) i := by
  classical
  apply Exists.intro
  intro X _ n N Z t g hZ hn hN estimates i
  unfold recovered ratios firstValue
  easy [estimates, easy_minimal]

/-- If the side and the ratio are at most `B`, then the solver can afford a detector that errs once in this many
calls. -/
def reliability (B : ℕ) : ℕ := 20000 * B ^ 4

/-! ## The solver succeeds -/

namespace Detector

private theorem ne_zero_of_far (far : 0.02 / n < |v ⬝ᵥ x|) : v ≠ 0 := fun zero =>
  far.not_ge (by rw [zero, zero_dotProduct, abs_zero]; positivity)

private theorem abs_dotProduct_eq : |v ⬝ᵥ x| = l2Norm v * |unit v ⬝ᵥ x| := by
  conv_lhs => rw [← l2Norm_smul_unit v, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_nonneg (l2Norm_nonneg v)]

/-- A direction that is not nearly orthogonal to the secret is seldom taken for one. -/
theorem pr_false_pass_le (h : Detector σ ζ t Z F) (hx : l2Norm x = 1) (short : l2Norm v ≤ 2) :
    ((gaussian _).pr fun G => 0.02 / n < |v ⬝ᵥ x| ∧ inDirection F v (spiked σ x G) ≤ 5 * t) ≤ ζ := by
  obtain near | far := le_or_gt |v ⬝ᵥ x| (0.02 / n)
  · simpa [near.not_gt, Random.pr] using (Random.pr_nonneg _ _).trans h.quiet
  have hv := l2Norm_unit (ne_zero_of_far far)
  simp only [far, true_and, inDirection]
  rw [abs_dotProduct_eq] at far
  rw [pr_slicing hv (F · ≤ 5 * t) (h.measurable.le' measurable_const)]
  refine h.loud x _ hx ?_ ((abs_dotProduct_le _ _).trans (by rw [hv, hx, one_mul]))
  have := far.trans_le (mul_le_mul_of_nonneg_right short (abs_nonneg _))
  rw [div_eq_mul_inv] at this ⊢
  linarith

/-- A direction that is very nearly orthogonal to the secret leaves an instance that is close to noise. -/
theorem pr_false_alarm_le (h : Detector σ ζ t Z F) (hx : l2Norm x = 1) (near : |v ⬝ᵥ x| ≤ l2Norm v / N) :
    ((gaussian _).pr fun G => v ≠ 0 ∧ t < inDirection F v (spiked σ x G)) ≤ ζ + |σ| / N := by
  obtain rfl | nonzero := eq_or_ne v 0
  · simpa [Random.pr] using add_nonneg ((Random.pr_nonneg _ _).trans h.quiet) (by positivity : 0 ≤ |σ| / N)
  have alarm := (measurable_const (a := t)).lt h.measurable
  have angle : |unit v ⬝ᵥ x| ≤ 1 / N :=
    le_of_mul_le_mul_left (by rwa [mul_one_div, ← abs_dotProduct_eq]) (l2Norm_pos.2 nonzero)
  have noise (G : Tensor P n) : spiked 0 x G = G := funext fun i => by simp [spiked]
  simp only [ne_eq, nonzero, not_false_eq_true, true_and, inDirection]
  rw [pr_slicing (l2Norm_unit nonzero) _ alarm, ← mul_one_div |σ|]
  refine (pr_spiked_le hx _ 0 _ alarm).trans ?_
  simp only [noise, sub_zero, abs_mul]
  exact add_le_add h.quiet (by gcongr)

/-- Estimates of the detector's values lead to the secret, unless an estimate is inaccurate, or one of the
`n² (2 N + 1)` probes passes wrongly, or one of the `n` probes that have to pass raises a false alarm. -/
theorem le_pr_wellAligned (h : Detector σ ζ t Z F) (hx : l2Norm x = 1) (pos : 0 < N) (hW : 2 * n ≤ W)
    {estimate : (Fin n → ℝ) → Tensor (P + 1) n → ℝ} {δ : ℝ}
    (inaccurate : ((gaussian _).pr fun G => ∃ v ≠ 0, 2 * t < |estimate v G - inDirection F v (spiked σ x G)|) ≤ δ) :
    1 - (δ + ((n * (n * (2 * N + 1)) : ℕ) * ζ + n * (ζ + |σ| / N)))
      ≤ (gaussian _).pr fun G => WellAligned W x (recovered N t (estimate · G)) := by
  -- The probes that have to pass are those that compare each coordinate with the largest one.
  have := nonempty_of_unit hx
  obtain ⟨j, -, largest⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  choose g near using fun i => exists_probe pos hx (largest i (mem_univ i))
  -- Take a union bound over all mistakes.
  have passes := ((gaussian _).pr_exists_le _).trans <| sum_le_sum fun (q : Fin n × Fin n × Fin (2 * N + 1)) _ =>
    h.pr_false_pass_le hx (l2Norm_probe_le q.1 q.2.1 q.2.2)
  have alarms := ((gaussian _).pr_exists_le _).trans <| sum_le_sum fun i _ => h.pr_false_alarm_le hx (near i)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at passes alarms
  have union {E E' : Tensor (P + 1) n → Prop} {p p' : ℝ} (h : (gaussian _).pr E ≤ p) (h' : (gaussian _).pr E' ≤ p') :=
    (Random.pr_or_le _ E E').trans (add_le_add h h')
  refine Random.one_sub_le_pr (union inaccurate (union passes alarms)) fun G none => ?_
  -- If there is no mistake, then only nearly orthogonal probes pass, and enough of them do.
  simp only [not_or, not_exists, not_and, not_lt, not_le, abs_le] at none
  obtain ⟨accurate, sound, complete⟩ := none
  refine wellAligned_ratios hx hW (fun i j g passes => not_lt.1 fun far => ?_) ⟨j, fun i => ⟨g i, ?_⟩⟩
  · linarith [passes.resolve_left (ne_zero_of_far far), (accurate _ (ne_zero_of_far far)).1, sound (i, j, g) far]
  · exact (eq_or_ne _ _).imp id fun nonzero => by linarith [(accurate _ nonzero).2, complete i nonzero]

variable {g : (Fin n → ℝ) → ((Fin (P + 1) → Fin n) → Numeral W) → ℝ}

/-- The estimates may be made from the digits of the instance, since the detector is a Lipschitz function. -/
theorem pr_inaccurate_le (h : Detector σ ζ t Z F) (hx : l2Norm x = 1) (hZ : 2 ≤ Z) (size : n ^ (P + 1) ≤ W)
    (ratio : |σ| ≤ W) (many : Z ^ 2 ≤ W) (close : ∀ v w, |g v w - inDirection F v fun i => value (w i)| ≤ 1 / W) :
    ((gaussian _).pr fun G => ∃ v ≠ 0,
      2 * t < |g v (fun i => digits W (spiked σ x G i)) - inDirection F v (spiked σ x G)|) ≤ 2 / W := by
  have large : 4 ≤ W := (Nat.pow_le_pow_left hZ 2).trans many
  have fine : Z * (1 / W : ℝ) ≤ 1 / Z := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), one_mul, ← sq]
    exact_mod_cast many
  have finer : (1 / W : ℝ) ≤ Z * (1 / W) := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (by omega))
  -- If the instance is read accurately, then so is each of its slices.
  refine le_trans (Random.pr_mono _ fun G ⟨v, nonzero, far⟩ => not_le.1 fun read => far.not_ge ?_)
    (pr_misread_le size ratio large hx.le)
  have shrinks := opNorm_le_one_of_orthonormal (slicing_orthonormal (P := P) (l2Norm_unit nonzero))
  have sliced := (opNorm_le_one_iff.1 shrinks _).trans read
  rw [mulVec_sub] at sliced
  have rounding : |inDirection F v (asRead W (spiked σ x G)) - inDirection F v (spiked σ x G)| ≤ Z * (1 / W) :=
    (h.lipschitz _ _).trans (mul_le_mul_of_nonneg_left sliced Z.cast_nonneg)
  calc _ ≤ (1 / W + Z * (1 / W) : ℝ) := (abs_sub_le _ _ _).trans (add_le_add (close v _) rounding)
    _ ≤ 2 * t := by linarith [h.visible]

/-- With a grid of mesh `1 / (100 B²)`, all mistakes together have probability at most 0.05. -/
private theorem mistakes_le (pos : 0 < B) (side : n ≤ B) (ratio : |σ| ≤ B) (many : 200 ≤ W) :
    2 / W + ((n * (n * (2 * (100 * B ^ 2) + 1)) : ℕ) * (1 / reliability B)
      + n * (1 / reliability B + |σ| / (100 * B ^ 2 : ℕ))) ≤ (0.05 : ℝ) := by
  have one : (1 : ℝ) ≤ B := Nat.one_le_cast.2 pos
  calc _ ≤ 2 / 200 + (B * (B * (2 * (100 * B ^ 2) + B ^ 2)) * (1 / (20000 * B ^ 4))
        + B * (1 / (20000 * B ^ 1) + B / (100 * B ^ 2)) : ℝ) := by
        push_cast [reliability]
        gcongr
        exacts [by exact_mod_cast many, one_le_pow₀ one, by norm_num]
    _ ≤ _ := by field_simp; norm_num

/-- So a solver that estimates the detector from the digits succeeds. Here `B` bounds the side and the ratio. -/
theorem succeeds (h : Detector σ (1 / reliability B) t Z F) (pos : 0 < n) (side : n ≤ B) (ratio : |σ| ≤ B)
    (hZ : 2 ≤ Z) (hB : B ≤ Z) (size : n ^ (P + 1) ≤ Z) (many : 200 * Z ^ 2 ≤ W)
    (close : ∀ v w, |g v w - inDirection F v fun i => value (w i)| ≤ 1 / W) :
    0.95 ≤ successOnDigits σ fun w => recovered (100 * B ^ 2) t (g · w) := by
  have square : Z ≤ Z ^ 2 := Nat.le_self_pow two_ne_zero Z
  have posB := pos.trans_le side
  refine le_successOnDigits_of_forall pos fun x hx => ?_
  have accurate := h.pr_inaccurate_le hx hZ (by omega) (ratio.trans (Nat.cast_le.2 (by omega))) (by omega) close
  linarith [h.le_pr_wellAligned (N := 100 * B ^ 2) (W := W) hx (by positivity) (by omega) accurate,
    mistakes_le (W := W) posB side ratio (by omega)]

/-- **Step 4.** An efficient detector for the order `P` that seldom errs solves tensor PCA of order `P + 1`. -/
theorem pcaSolvable (C : ℕ) : ∃ K : ℕ, ∀ (P n B Z : ℕ) (σ t : ℝ) (F : Tensor P n → ℝ), 0 < n → n ≤ B → |σ| ≤ B →
    2 ≤ Z → B ≤ Z → n ^ (P + 1) ≤ Z → RealTest Z C F → Detector σ (1 / reliability B) t Z F →
      ∀ S ≥ Z ^ K, PcaSolvable (P + 1) n σ S := by
  obtain ⟨K₁, estimates⟩ := RealTest.exists_estimate C
  obtain ⟨K₂, easy⟩ := easyReal_recovered
  obtain ⟨K₃, solvable⟩ := pcaSolvable_of_easy
  apply Exists.intro
  intro P n B Z σ t F pos side ratio hZ hB size test h S large
  obtain ⟨_, _⟩ : Z ≤ Z ^ 2 ∧ B ^ 2 ≤ Z ^ 2 := ⟨Nat.le_self_pow two_ne_zero Z, Nat.pow_le_pow_left hB 2⟩
  -- The solver reads `W` places. From them it estimates the detector in each direction `v` that it probes, by `g v`.
  obtain ⟨W, places⟩ : ∃ W, W = 200 * Z ^ 2 := ⟨_, rfl⟩
  have sliced (v : Fin n → ℝ) : RealTest W C (inDirection F v) := test.comp.mono (by omega) le_rfl
  choose g small close using fun v =>
    estimates _ W W _ (by omega) (by simp only [Fintype.card_fun, Fintype.card_fin]; omega) le_rfl (sliced v)
  have succeeds := h.succeeds pos side ratio hZ hB size places.ge close
  -- All of this has polynomial size.
  have computes := easy _ n (100 * B ^ 2) (W + W ^ K₁) t g (by omega) (by omega) (by omega) fun v =>
    (small v).mono (by omega)
  refine solvable _ n W (W + (W + W ^ K₁) ^ K₂) σ _ (by omega) (by omega) (by omega)
    (fun i => (computes i).mono (by omega)) succeeds S (le_trans ?_ large)
  rw [places]
  poly_size

end Detector

end PlantedClique.Pca
