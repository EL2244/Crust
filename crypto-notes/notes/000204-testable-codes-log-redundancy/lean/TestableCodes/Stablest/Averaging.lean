import TestableCodes.Stablest.Smoothing
import TestableCodes.Stablest.TwoPoint

/-!
# Averaging out one coordinate at a time

Let `J` be nearly concave. Averaging a function `f` over one coordinate can decrease the mean of `J (f x, f y)` only by
the error of the inequality for one bit. If `f` is smoothed first and the coordinate has small influence, this error is
a small fraction of the variance that the averaging removes from `f`. So the errors have a small sum, and after all the
coordinates `f` has become a constant.
-/

noncomputable section

namespace TestableCodes.Stablest
open Cube Finset Function

variable {I B : Type} [Fintype I] [DecidableEq I] [BitType B] [Finite B] [Nonempty B] {ρ η δ τ C l u : ℝ}
  {J : ℝ → ℝ → ℝ} {f : (I → B) → ℝ}

/-! ## Averaging over a coordinate -/

/-- The part of `f` that does not depend on the coordinate `i`. -/
def average (i : I) (f : (I → B) → ℝ) (x : I → B) : ℝ := (f x + f (flipAt i x)) / 2

/-- The rest of `f`. Its second moment is the influence of `i`. -/
def laplacian (i : I) (f : (I → B) → ℝ) (x : I → B) : ℝ := (f x - f (flipAt i x)) / 2

theorem coeff_laplacian (i : I) (S : Finset I) : coeff (laplacian i f) S = if i ∈ S then coeff f S else 0 :=
  coeff_half_sub_flipAt f i S

theorem coeff_average (i : I) (S : Finset I) : coeff (average i f) S = if i ∈ S then 0 else coeff f S := by
  have rest : average i f = fun x => f x - laplacian i f x := funext fun x => by rw [average, laplacian]; ring
  rw [rest, coeff_sub, coeff_laplacian]
  split_ifs <;> simp

theorem average_noiseOp (θ : ℝ) (i : I) : average i (noiseOp θ f) = noiseOp θ (average i f) :=
  ext_coeff fun S => by simp [coeff_average, coeff_noiseOp]

theorem laplacian_noiseOp (θ : ℝ) (i : I) : laplacian i (noiseOp θ f) = noiseOp θ (laplacian i f) :=
  ext_coeff fun S => by simp [coeff_laplacian, coeff_noiseOp]

theorem average_mem_Icc (hf : ∀ x, f x ∈ Set.Icc l u) (i : I) (x : I → B) : average i f x ∈ Set.Icc l u := by
  have ⟨_, _⟩ := hf x
  have ⟨_, _⟩ := hf (flipAt i x)
  rw [average]
  constructor <;> linarith

theorem influence_average_le (i j : I) : influence (average i f) j ≤ influence f j := by
  simp only [influence_eq_sum, coeff_average]
  exact sum_le_sum fun S _ => by split_ifs <;> simp [sq_nonneg]

/-- Averaging over a coordinate lowers the second moment by its influence. -/
theorem ex_average_sq (i : I) :
    ((unif (I → B)).ex fun x => average i f x ^ 2) + influence f i = (unif (I → B)).ex fun x => f x ^ 2 := by
  rw [← parseval, ← parseval, influence_eq_sum, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => by rw [coeff_average]; split_ifs <;> simp

/-- A property that survives averaging over one coordinate passes from a function to its mean. -/
theorem average_induction {P : ((I → B) → ℝ) → Prop} (start : P f) (step : ∀ g i, P g → P (average i g)) :
    P fun _ => (unif (I → B)).ex f := by
  have partly (T : Finset I) : ∃ g, P g ∧ ∀ S, coeff g S = if ∀ i ∈ T, i ∉ S then coeff f S else 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨f, start, by simp⟩
    | insert i T _ ih =>
      obtain ⟨g, hg, coeffs⟩ := ih
      exact ⟨_, step g i hg, fun S => by by_cases hi : i ∈ S <;> simp [coeff_average, coeffs, hi]⟩
  obtain ⟨g, hg, coeffs⟩ := partly univ
  suffices g = fun _ => (unif (I → B)).ex f from this ▸ hg
  refine ext_coeff fun S => ?_
  simp only [coeffs, coeff_const, mem_univ, true_implies, ← eq_empty_iff_forall_notMem]
  exact ite_congr rfl (fun empty => by rw [empty, coeff_empty]) fun _ => rfl

/-! ## The cost of one coordinate -/

/-- The mean of `J (f x, f y)`, for two uniform points `x, y` of the cube with correlation `ρ`. -/
def noisyMean (ρ : ℝ) (J : ℝ → ℝ → ℝ) (f : (I → B) → ℝ) : ℝ :=
  (unif (I → B)).ex fun x => (noisy ρ x).ex fun y => J (f x) (f y)

/-- For the product, this mean is the noise stability. -/
theorem noisyMean_mul (hρ : |ρ| ≤ 1) : noisyMean ρ (· * ·) f = ∑ S : Finset I, ρ ^ #S * coeff f S ^ 2 := by
  simp only [noisyMean, Law.ex_const_mul]
  simp only [← noiseOp_eq_ex hρ, ex_mul_noiseOp, sq]

/-- The two points may draw their coordinate `i` afresh. -/
theorem noisyMean_eq_resample (i : I) : noisyMean ρ J f = (unif (I → B)).ex fun x => (noisy ρ x).ex fun y =>
    (noisyPair B ρ).ex fun b => J (f (update x i b.1)) (f (update y i b.2)) := by
  have resample := Law.ex_pi_update (fun _ : I => noisyPair B ρ) i fun z => J (f (Prod.fst ∘ z)) (f (Prod.snd ∘ z))
  simp only [ex_pi_noisyPair, comp_update] at resample
  exact resample

/-- The two values of the coordinate `i` move `f` away from its average by `±a`, where `a` is `±laplacian i f`. -/
theorem exists_update_eq (i : I) (b : B) (x : I → B) : ∃ a, a ^ 2 = laplacian i f x ^ 2 ∧
    f (update x i b) = average i f x + a ∧ f (update x i (BitType.not b)) = average i f x - a := by
  refine ⟨(f (update x i b) - f (update x i (BitType.not b))) / 2, ?_⟩
  obtain rfl | rfl := BitType.eq_or_eq_not b (x i)
  all_goals
    simp only [average, laplacian, flipAt_eq_update, BitType.not_not, update_eq_self]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

/-- The inequality for one bit, with all the other bits fixed. -/
theorem NearlyConcave.noisyMean_le_average (hJ : NearlyConcave ρ δ C l u J) (hρ : |ρ| ≤ 1)
    (hf : ∀ x, f x ∈ Set.Icc l u) (i : I) : noisyMean ρ J f ≤ noisyMean ρ J (average i f) +
      2 * (unif (I → B)).ex fun x => δ * laplacian i f x ^ 2 + C * laplacian i f x ^ 4 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  choose a square plus minus using exists_update_eq (f := f) i b
  have inside (x : I → B) : around (average i f x) (a x) ⊆ Set.Icc l u :=
    Set.uIcc_subset_Icc (minus x ▸ hf _) (plus x ▸ hf _)
  have fourth (x : I → B) : a x ^ 4 = laplacian i f x ^ 4 := by
    linear_combination (a x ^ 2 + laplacian i f x ^ 2) * square x
  calc noisyMean ρ J f
    _ = (unif _).ex fun x => (noisy ρ x).ex fun y => twoPointMean ρ J (average i f x) (a x) (average i f y) (a y) := by
      simp only [noisyMean_eq_resample i, ex_noisyPair hρ b, plus, minus, twoPointMean]
    _ ≤ _ := Law.ex_mono _ fun x => Law.ex_mono _ fun y => hJ _ _ _ _ (inside x) (inside y)
    _ = _ := by
      simp only [square, fourth, noisyMean, Law.ex_add, Law.ex_const, ex_ex_noisy hρ]
      ring

/-- After smoothing, a coordinate of small influence costs only a small multiple of its influence. -/
theorem NearlyConcave.smoothed_le_average (hJ : NearlyConcave ρ δ C l u J) (hρ : |ρ| ≤ 1) (hη : η ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (short : u - l ≤ 2) (hf : ∀ x, f x ∈ Set.Icc l u) {i : I} (small : influence f i ≤ τ) :
    noisyMean ρ J (noiseOp (1 - η) f) ≤
      noisyMean ρ J (noiseOp (1 - η) (average i f)) + 2 * (δ + C * τ ^ η) * influence f i := by
  have second : ((unif (I → B)).ex fun x => noiseOp (1 - η) (laplacian i f) x ^ 2) ≤ influence f i := by
    rw [ex_noiseOp_sq]
    refine (sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) ?_).trans_eq (parseval (laplacian i f))
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (sub_nonneg.2 hη.2) (sub_le_self 1 hη.1))
  have bounded (x : I → B) : laplacian i f x ∈ Set.Icc (-1) 1 := by
    have ⟨_, _⟩ := hf x
    have ⟨_, _⟩ := hf (flipAt i x)
    rw [laplacian]
    constructor <;> linarith
  have fourth := calc ((unif (I → B)).ex fun x => noiseOp (1 - η) (laplacian i f) x ^ 4)
    _ ≤ influence f i ^ (1 + η) := ex_noiseOp_pow_four_le hη bounded
    _ = influence f i * influence f i ^ η := Real.rpow_one_add' (influence_nonneg f i) (by linarith [hη.1])
    _ ≤ influence f i * τ ^ η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (influence_nonneg f i) small hη.1) (influence_nonneg f i)
  have cost := hJ.noisyMean_le_average hρ (noiseOp_mem_Icc hη hf) i
  simp only [average_noiseOp, laplacian_noiseOp, Law.ex_add, Law.ex_const_mul] at cost
  linarith [mul_le_mul_of_nonneg_left second hδ, mul_le_mul_of_nonneg_left fourth hC]

/-! ## The cost of all coordinates -/

/-- **A smoothed function of small influences does no better than a constant**, up to a small error. -/
theorem NearlyConcave.smoothed_le_const (hJ : NearlyConcave ρ δ C l u J) (hρ : |ρ| ≤ 1) (hη : η ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hl : 0 ≤ l) (hu : u ≤ 1) (hf : ∀ x, f x ∈ Set.Icc l u)
    (small : ∀ i, influence f i ≤ τ) :
    noisyMean ρ J (noiseOp (1 - η) f) ≤ J ((unif (I → B)).ex f) ((unif (I → B)).ex f) + 2 * (δ + C * τ ^ η) := by
  -- Each step pays for its error out of the second moment, so this potential never decreases.
  let potential (g : (I → B) → ℝ) :=
    noisyMean ρ J (noiseOp (1 - η) g) - 2 * (δ + C * τ ^ η) * (unif (I → B)).ex fun x => g x ^ 2
  let Invariant (g : (I → B) → ℝ) := (∀ x, g x ∈ Set.Icc l u) ∧ (∀ i, influence g i ≤ τ) ∧ potential f ≤ potential g
  have step (g : (I → B) → ℝ) (i : I) : Invariant g → Invariant (average i g) := by
    rintro ⟨hg, small, so_far⟩
    refine ⟨average_mem_Icc hg i, fun j => (influence_average_le i j).trans (small j), so_far.trans ?_⟩
    simp only [potential, ← ex_average_sq (f := g) i]
    linarith [hJ.smoothed_le_average hρ hη hδ hC (by linarith) hg (small i)]
  obtain ⟨-, -, total⟩ := average_induction (P := Invariant) ⟨hf, small, le_rfl⟩ step
  -- Noise does not change a constant, and the second moment has dropped by at most 1.
  have constant (c : ℝ) (x : I → B) : noiseOp (1 - η) (fun _ => c) x = c := by
    simpa using noiseOp_mem_Icc (l := c) (u := c) (f := fun _ => c) hη (by simp) x
  have moment : ((unif (I → B)).ex fun x => f x ^ 2) ≤ 1 :=
    Law.ex_le_const _ fun x => pow_le_one₀ (hl.trans (hf x).1) ((hf x).2.trans hu)
  have rate : 0 ≤ 2 * (δ + C * τ ^ η) := by positivity
  simp only [potential, noisyMean, constant, Law.ex_const] at total ⊢
  linarith [mul_le_mul_of_nonneg_left moment rate, mul_nonneg rate (sq_nonneg ((unif (I → B)).ex f))]

end TestableCodes.Stablest
