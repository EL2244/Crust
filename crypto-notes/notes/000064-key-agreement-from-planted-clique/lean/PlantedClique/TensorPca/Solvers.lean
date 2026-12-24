import PlantedClique.Gaussians.Spheres
import PlantedClique.TensorPca.Numerals

/-!
# Solving tensor PCA with exact real arithmetic

This file takes the place of Lemma 14.3. The assumption is about Boolean circuits that read digits, but the solvers in
Lemmas 14.9 and 14.10 are described with real numbers. Their calculations are easy real functions (`EasyReal`), which a
circuit handles exactly, whatever real coefficients they have. So only the answer and the instance have to be rounded.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset Matrix MeasureTheory

variable {α I : Type} [MeasurableSpace α] {P n W Z : ℕ} {x y : Fin n → ℝ} {σ : ℝ}

/-- A vector as a circuit reads it, with `W` places on each side of the point. -/
def asRead (W : ℕ) (y : I → ℝ) (i : I) : ℝ := value (digits W (y i))

@[fun_prop] theorem measurable_asRead (W : ℕ) {y : α → I → ℝ} (hy : Measurable y) :
    Measurable fun a => asRead W (y a) :=
  Measurable.of_eval fun _ => .fun_comp .of_discrete (measurable_digits W hy.eval)

variable [Fintype I]

theorem l2Norm_asRead_sub_le {y : I → ℝ} (h : ∀ i, |y i| < 2 ^ W) : l2Norm (asRead W y - y) ≤ Fintype.card I / 2 ^ W :=
  (l2Norm_le_sum_norm _).trans ((sum_le_sum fun i _ => abs_value_digits_sub_le (h i)).trans (by simp [div_eq_mul_inv]))

@[fun_prop] theorem measurable_spiked (σ : ℝ) {x : α → Fin n → ℝ} {G : α → Tensor P n} (hx : Measurable x)
    (hG : Measurable G) : Measurable fun a => spiked σ (x a) (G a) := by
  unfold spiked; fun_prop

theorem ae_sphere_le_one : ∀ᵐ x ∂(sphere I).toMeasure, l2Norm x ≤ 1 := by
  rw [sphere_eq, Random.ae_map]
  exact ae_of_all _ l2Norm_unit_le

/-- An inequality between two probabilities can be averaged over a parameter, which will be the secret. -/
theorem ex_pr_le_add {β : Type} [MeasurableSpace β] {μ : Random α} {ν : Random β} {E F : α → β → Prop} {δ : ℝ}
    (le : ∀ᵐ a ∂μ.toMeasure, ν.pr (E a) ≤ ν.pr (F a) + δ) (hE : Measurable fun p : α × β => E p.1 p.2 := by fun_prop)
    (hF : Measurable fun p : α × β => F p.1 p.2 := by fun_prop) :
    (μ.ex fun a => ν.pr (E a)) ≤ (μ.ex fun a => ν.pr (F a)) + δ := by
  have integrable {E : α → β → Prop} (hE : Measurable fun p : α × β => E p.1 p.2) :
      Integrable (fun a => ν.pr (E a)) μ.toMeasure :=
    .of_bounded (Random.measurable_pr measurable_const hE) fun _ => Random.abs_pr_le_one _ _
  simpa [Random.ex, integral_add (integrable hF)]
    using integral_mono_ae (integrable hE) ((integrable hF).add (integrable_const δ)) le

/-! ## Choosing among candidates -/

section

variable {k : ℕ}

/-- This rule lets the tactic `easy` test whether `c` is the first index that has a property. -/
theorem easy_minimal {X : Type} [Bits X] {s : ℕ} {Q : X → Fin k → Prop} {c : Fin k}
    (h : Easy s fun w => Q w c ∧ ∀ c' < c, ¬Q w c') : Easy s fun w => Minimal (Q w) c :=
  h.congr fun _ => minimal_iff_forall_lt

open Classical in
/-- The value at the first index that has the property `Q`, written so that a circuit can compute it. -/
def firstValue (Q : Fin k → Prop) (val : Fin k → ℝ) : ℝ := ∑ c, if Minimal Q c then val c else 0

theorem exists_firstValue {Q : Fin k → Prop} (h : ∃ c, Q c) : ∃ c, Q c ∧ ∀ val, firstValue Q val = val c := by
  obtain ⟨c, first⟩ := exists_minimal_of_wellFoundedLT Q h
  exact ⟨c, first.prop, by simp [firstValue, minimal_iff_eq first.prop fun _ => first.le]⟩

end

/-! ## Rounding the answer -/

/-- The answer `y` is aligned with `x` with room to spare, and has a moderate length. So it may be rounded. -/
@[mk_iff] structure WellAligned {n : ℕ} (Z : ℕ) (x y : Fin n → ℝ) : Prop where
  long : 1 ≤ l2Norm y
  short : l2Norm y ≤ 2 ^ Z
  aligned : 0.95 * l2Norm y ≤ |x ⬝ᵥ y|

@[fun_prop] theorem measurable_wellAligned (Z : ℕ) {x y : α → Fin n → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => WellAligned Z (x a) (y a) := by
  simp only [wellAligned_iff]
  fun_prop

@[fun_prop] theorem measurable_aligned {x y : α → Fin n → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => Aligned (x a) (y a) := by
  unfold Aligned Ne; fun_prop

theorem WellAligned.mono (h : WellAligned Z x y) (le : Z ≤ W) : WellAligned W x y :=
  { h with short := h.short.trans (pow_le_pow_right₀ one_le_two le) }

/-- Every nearby vector is a good answer, at any scale. -/
theorem WellAligned.of_near {y' : Fin n → ℝ} {c : ℝ} (h : WellAligned W x y) (hx : l2Norm x ≤ 1)
    (near : l2Norm (y' - y) ≤ 1 / 64) (pos : 0 < c) : Aligned x (c • y') := by
  obtain ⟨shorter, longer⟩ := abs_le.1 ((abs_l2Norm_sub_l2Norm_le y' y).trans near)
  have overlap : |x ⬝ᵥ y - x ⬝ᵥ y'| ≤ 1 / 64 := by
    grw [abs_sub_comm, ← dotProduct_sub, abs_dotProduct_le, hx, near, one_mul]
  refine ⟨smul_ne_zero pos.ne' (l2Norm_pos.1 (by linarith [h.long])), ?_⟩
  rw [← l2Norm_eq_norm_toLp, l2Norm_real_smul, dotProduct_smul, smul_eq_mul, abs_mul, mul_left_comm]
  gcongr
  linarith [h.long, h.aligned, abs_sub_abs_le_abs_sub (x ⬝ᵥ y) (x ⬝ᵥ y')]

/-- So six more places are enough to write it down. -/
theorem WellAligned.rounded {c : ℝ} (h : WellAligned W x y) (hx : l2Norm x ≤ 1) (hn : n ≤ W) (pos : 0 < c) :
    Aligned x (c • asRead (W + 6) y) := by
  have inRange (i : Fin n) : |y i| < 2 ^ (W + 6) := by grw [abs_apply_le_l2Norm, h.short]; gcongr <;> simp
  have few : (n : ℝ) ≤ 2 ^ W := mod_cast hn.trans Nat.lt_two_pow_self.le
  refine h.of_near hx ((l2Norm_asRead_sub_le inRange).trans ?_) pos
  rw [Fintype.card_fin, div_le_iff₀ (by positivity), pow_add]
  linarith

/-- The probability that an answer which is computed from `W` places of the instance is well aligned. -/
def successOnDigits (σ : ℝ) (out : ((Fin P → Fin n) → Numeral W) → Fin n → ℝ) : ℝ :=
  (sphere (Fin n)).ex fun x => (gaussian _).pr fun G => WellAligned W x (out fun i => digits W (spiked σ x G i))

/-- It is enough to succeed for each secret separately. -/
theorem le_successOnDigits_of_forall {out : ((Fin P → Fin n) → Numeral W) → Fin n → ℝ} {p : ℝ} (pos : 0 < n)
    (h : ∀ x, l2Norm x = 1 → p ≤ (gaussian _).pr fun G => WellAligned W x (out fun i => digits W (spiked σ x G i))) :
    p ≤ successOnDigits σ out :=
  have : Measurable out := .of_discrete
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  ((sphere (Fin n)).ex_const p).ge.trans <| integral_mono_ae (integrable_const p)
    (.of_bounded (by fun_prop) fun _ => Random.abs_pr_le_one _ _) (ae_sphere.mono h)

/-- If each well aligned answer is turned into a good one, this bounds the probability in the assumption. -/
theorem successOnDigits_le {out final : ((Fin P → Fin n) → Numeral W) → Fin n → ℝ}
    (h : ∀ x w, l2Norm x ≤ 1 → WellAligned W x (out w) → Aligned x (final w)) :
    successOnDigits σ out ≤ pcaSuccess σ fun T => final fun i => digits W (T i) := by
  have : Measurable out := .of_discrete
  have : Measurable final := .of_discrete
  have event : Measurable fun p : _ × Tensor P n => Aligned p.1 (final fun i => digits W (spiked σ p.1 p.2 i)) := by
    fun_prop
  calc successOnDigits σ out
      ≤ ((sphere _).ex fun x => (gaussian _).pr fun G => Aligned x (final fun i => digits W (spiked σ x G i))) + 0 :=
        ex_pr_le_add (ae_sphere_le_one.mono fun x hx => (Random.pr_mono _ fun _ => h x _ hx).trans (add_zero _).ge)
    _ = _ := (add_zero _).trans (measureReal_prod event.setOf).symm

/-- **A solver may compute its answer exactly** from the digits that it reads. -/
theorem pcaSolvable_of_easy : ∃ K : ℕ, ∀ (P n W Z : ℕ) (σ : ℝ) (out : ((Fin P → Fin n) → Numeral W) → Fin n → ℝ),
    2 ≤ Z → n ≤ W → W ≤ Z → (∀ i, EasyReal Z (out · i)) → 0.95 ≤ successOnDigits σ out →
      ∀ S ≥ Z ^ K, PcaSolvable P n σ S := by
  -- A small circuit writes the answer down to `W + 6` places.
  obtain ⟨K, small⟩ : ∃ K, ∀ (X : Type) [Bits X] (n W Z : ℕ) (out : X → Fin n → ℝ), 2 ≤ Z → n ≤ Z → W ≤ Z →
      (∀ i, EasyReal Z (out · i)) → ∃ s, HasCirc (fun w i => digits (W + 6) (out w i)) s ∧ s + W + 6 ≤ Z ^ K := by
    apply Exists.intro
    intro X _ n W Z out hZ hn hW easy
    exact ⟨_, (LocalCirc.pi fun i => localCirc_digits _ (easy i)).hasCirc, by poly_size⟩
  refine ⟨K, fun P n W Z σ out hZ hn hW easy often S large => ?_⟩
  obtain ⟨s, circ, size⟩ := small _ n W Z out hZ (hn.trans hW) hW easy
  -- As a circuit that reads and writes `S` places it scales the answer, which does no harm.
  exact ⟨_, hasRealCirc_of_fewer_digits (circ.mono (by omega)) (by omega) (by omega), often.trans <|
    successOnDigits_le (final := fun w i => 2 ^ (S - (W + 6)) * value (digits (W + 6) (out w i)))
      fun x w hx good => good.rounded hx hn (by positivity)⟩

/-! ## Rounding the instance -/

private theorem sq_le_two_pow (large : 4 ≤ W) : W * W ≤ 2 ^ W := by
  induction W, large using Nat.le_induction with
  | base => rfl
  | succ W large ih => rw [pow_succ]; nlinarith only [large, ih]

/-- If no entry of the noise is large, then the instance is in range, and a circuit reads it accurately. -/
theorem l2Norm_misread_le (size : n ^ P ≤ W) (ratio : |σ| ≤ W) (large : 4 ≤ W) (hx : l2Norm x ≤ 1) {G : Tensor P n}
    (small : ∀ i, |G i| < W) : l2Norm (asRead W (spiked σ x G) - spiked σ x G) ≤ 1 / W := by
  have entries : Fintype.card (Fin P → Fin n) ≤ W := by simpa using size
  have square : (W * W : ℝ) ≤ 2 ^ W := mod_cast sq_le_two_pow large
  have inRange (i : Fin P → Fin n) : |spiked σ x G i| < 2 ^ W :=
    calc _ ≤ |σ| * ∏ l, |x (i l)| + |G i| := by grw [spiked, abs_add_le, abs_mul, abs_prod]
      _ ≤ W + |G i| := by grw [abs_apply_le_l2Norm x, hx, prod_const_one, ratio, mul_one]
      _ < W * 4 := by linarith [small i, abs_nonneg (G i)]
      _ ≤ 2 ^ W := by grw [← square]; gcongr; exact mod_cast large
  calc _ ≤ (Fintype.card (Fin P → Fin n) / 2 ^ W : ℝ) := l2Norm_asRead_sub_le inRange
    _ ≤ W / (W * W) := by gcongr
    _ = 1 / W := by field_simp

/-- So a circuit nearly always reads the instance accurately. -/
theorem pr_misread_le (size : n ^ P ≤ W) (ratio : |σ| ≤ W) (large : 4 ≤ W) (hx : l2Norm x ≤ 1) :
    ((gaussian _).pr fun G : Tensor P n => 1 / W < l2Norm (asRead W (spiked σ x G) - spiked σ x G)) ≤ 2 / W := by
  have entries : Fintype.card (Fin P → Fin n) ≤ W := by simpa using size
  calc _ ≤ (gaussian _).pr fun G : Tensor P n => ∃ i, W ≤ |G i| := Random.pr_mono _ fun G misread => by
        by_contra! small
        exact misread.not_ge (l2Norm_misread_le size ratio large hx small)
    _ ≤ Fintype.card (Fin P → Fin n) * Real.exp (-W ^ 2 / 2) := stdGaussian_exists_abs_ge_le W.cast_nonneg
    _ ≤ W * (W ^ 2 / 2 : ℝ)⁻¹ := by
        rw [neg_div, Real.exp_neg]
        gcongr
        linarith [Real.add_one_le_exp (W ^ 2 / 2)]
    _ = 2 / W := by field_simp

end PlantedClique.Pca
