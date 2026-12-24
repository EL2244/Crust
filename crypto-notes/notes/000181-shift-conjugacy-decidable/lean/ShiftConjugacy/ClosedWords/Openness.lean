import ShiftConjugacy.NegativeCoefficients.SafeSteps
import ShiftConjugacy.Words.Weights
import ShiftConjugacy.Words.RelativeGroups.Quotients
/-!
# Safety is an open condition

If a letter between two limits is safe, then so is every nearby letter between nearby matrices. And near a frame every
small letter is safe, which gives (9.4).
-/
namespace ShiftConjugacy.WordGroups
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι α : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι 𝒮} {l : Filter α}
  {f g : α → SeriesMatrix ι} {U V W : SeriesMatrix ι} {c w : ℝ}

/-- The matrices converge, and so do their inverses. -/
structure ConvergesWithInverse (l : Filter α) (f : α → SeriesMatrix ι) (U : SeriesMatrix ι) : Prop where
  val : ∀ i j, Converges l (fun n => f n i j) (U i j)
  inv : ∀ i j, Converges l (fun n => (f n)⁻¹ i j) (U⁻¹ i j)

theorem ConvergesWithInverse.mul (h : ConvergesWithInverse l f U) (h' : ConvergesWithInverse l g V) :
    ConvergesWithInverse l (fun n => f n * g n) (U * V) := by
  constructor <;> intro i j <;> simp only [Matrix.mul_inv_rev, Matrix.mul_apply]
  · exact converges_sum fun k _ => (h.val i k).mul (h'.val k j)
  · exact converges_sum fun k _ => (h'.inv i k).mul (h.inv k j)

theorem convergesWithInverse_frame (h : Frame W) : ConvergesWithInverse l (fun _ => W) W :=
  ⟨fun i j => converges_const (h.mem i j), fun i j => converges_const (h.inv i j)⟩

theorem convergesWithInverse_word (h : InEL P) : ConvergesWithInverse atTop (fun n => P.map (𝒮.term n)) (P.map 𝒮.lim) :=
  ⟨fun i j => (P i j).conv, fun i j => by simp only [← map_inv_word _ h]; exact (P⁻¹ i j).conv⟩

/-- The bounds for the limit hold near it, with a little to spare. -/
theorem ConvergesWithInverse.nearlyNonneg (h : ConvergesWithInverse l f U) {B η : ℝ} {ω : ι → ℝ}
    (hU : NearlyNonneg B ω U) (hω : ∀ i, 0 ≤ ω i) (hη : 0 < η) :
    ∀ᶠ n in l, NearlyNonneg (B + η) (fun i => ω i + η) (f n) := by
  have all {p : ι → ι → α → Prop} (h : ∀ i j, ∀ᶠ n in l, p i j n) : ∀ᶠ n in l, ∀ i j, p i j n :=
    eventually_all.2 fun i => eventually_all.2 (h i)
  filter_upwards [all fun i j => (h.val i j).dvd 1,
    all fun i j => (h.inv i j).normLE (hU.inv i j) (lt_add_of_pos_right B hη),
    all fun i j => (h.val i j).near _ (mul_pos hη hη)] with n const inverse near
  refine ⟨hU.acyclic.congr fun i j => ?_, inverse, fun i j => ?_⟩
  · rw [← sub_eq_zero, ← map_sub]; exact const_of_dvd (const i j) le_rfl
  · have wrong := (near i j).positivePart.add (hU.positivePart i j)
    rw [Matrix.sub_apply, sub_add_sub_cancel] at wrong
    exact wrong.mono (by nlinarith [mul_nonneg (hω i) hη.le, mul_nonneg (hω j) hη.le])

/-- **A letter near a safe one is safe.** -/
theorem ConvergesWithInverse.safe (h : ConvergesWithInverse l f U) (h' : ConvergesWithInverse l g V) {x : α → Series}
    {z : Series} (hx : Converges l x z) (hs : Safe c U V z) : ∀ᶠ n in l, Safe c (f n) (g n) (x n) := by
  obtain ⟨B, ω, hB, hω, hc, letter, before, after⟩ := hs
  obtain ⟨η, hη, hc⟩ := safe_room hc
  filter_upwards [hx.normLE letter (lt_add_of_pos_right B hη), h.nearlyNonneg before hω hη, h'.nearlyNonneg after hω hη]
    with n letter before after
  exact ⟨B + η, _, by linarith, fun i => add_nonneg (hω i) hη.le, hc, letter, before, after⟩

/-- As its weight tends to 0, a word tends to I. -/
theorem convergesWithInverse_light : ConvergesWithInverse light (fun P : Matrix ι ι 𝒮 => P.map 𝒮.lim) 1 := by
  have small : ∀ ε : ℝ, 0 < ε → ∃ w, 0 < w ∧ 2 * w ≤ 1 ∧ 2 * w ≤ ε := fun ε hε =>
    ⟨min 1 ε / 2, half_pos (lt_min one_pos hε), by linarith [min_le_left 1 ε], by linarith [min_le_right 1 ε]⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact ⟨MatrixIn.one i j, fun ε hε =>
      (small ε hε).imp fun w ⟨pos, half, le⟩ => ⟨pos, fun P hP => (hP.near half i j).1.mono le⟩⟩
  · rw [inv_one]
    exact ⟨MatrixIn.one i j, fun ε hε =>
      (small ε hε).imp fun w ⟨pos, half, le⟩ => ⟨pos, fun P hP => (hP.near half i j).2.mono le⟩⟩

/-- **Near a frame, all small letters are safe.** -/
theorem small_words_safe (hW : Frame W) (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ (P Q : Matrix ι ι 𝒮) (z : Series),
    WeightLE P ε → WeightLE Q ε → NormLE z ε → Safe c (P.map 𝒮.lim * W) (Q.map 𝒮.lim * W) z := by
  obtain ⟨B, ω, hB, hω, hc, -, frame, -⟩ := hW.safe hW (zero_mem _) hc
  obtain ⟨η, hη, hc⟩ := safe_room hc
  obtain ⟨ε, hε, near⟩ :=
    (convergesWithInverse_light.mul (convergesWithInverse_frame hW)).nearlyNonneg (B := B) (by rwa [one_mul]) hω hη
  refine ⟨min ε 1, lt_min hε one_pos, fun P Q z hP hQ hz => ?_⟩
  exact ⟨B + η, _, by linarith, fun i => add_nonneg (hω i) hη.le, hc, hz.mono (by linarith [min_le_right ε 1]),
    near P (hP.mono (min_le_left _ _)), near Q (hQ.mono (min_le_left _ _))⟩

end
end ShiftConjugacy.WordGroups
