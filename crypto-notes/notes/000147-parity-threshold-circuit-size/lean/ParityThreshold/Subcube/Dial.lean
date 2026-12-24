import ParityThreshold.Subcube.Turning

/-!
# The dial (Lemma 3.2)

Stand at distance `b` from the origin of a line and point at `t`. The dial of power `u` has `u + 1` hands, which move up to `u`
times as fast as this pointer. It is a polynomial of degree `u`, and near the origin every step of length `20 b / u` or more
turns it.
-/

noncomputable section

namespace ParityThreshold

open Finset Cube Real ComplexConjugate InnerProductGeometry RealInnerProductSpace

/-- The pointer `z = t + b √-1`. -/
def pointer (b t : ℝ) : ℂ := ⟨t, b⟩

/-- Hand number `a` of a dial of power `u` with pointer `z`. -/
def hand (u a : ℕ) (z : ℂ) : ℂ := z ^ a * conj z ^ (u - a)

/-- The dial `H_{b,u}(t)` with scale `b` and power `u`. Its hands form a vector of `ℂ^(u+1)`, which we regard as the real
Euclidean space `ℝ^(2u+2)`. -/
def dial (b : ℝ) (u : ℕ) (t : ℝ) : EuclideanSpace ℂ (Fin (u + 1)) :=
  .toLp 2 fun a => (√(u + 1))⁻¹ • hand u a (pointer b t)

variable {b t t' : ℝ} {u : ℕ}

/-! ## Its degree -/

section
variable {ι : Type} [Fintype ι] {F G : (ι → Bool) → ℂ} {d e : ℕ}

theorem vectorDegreeLE_iff_re_im : VectorDegreeLE F d ↔ DegreeLE (fun x => (F x).re) d ∧ DegreeLE (fun x => (F x).im) d :=
  ⟨fun h => ⟨by simpa using h 1, by simpa using h .I⟩,
    fun ⟨re, im⟩ v => by simpa using (re.mul_const v.re).add (im.mul_const v.im)⟩

theorem VectorDegreeLE.mul (hF : VectorDegreeLE F d) (hG : VectorDegreeLE G e) :
    VectorDegreeLE (fun x => F x * G x) (d + e) := by
  rw [vectorDegreeLE_iff_re_im] at *
  exact ⟨(hF.1.mul hG.1).sub (hF.2.mul hG.2), (hF.1.mul hG.2).add (hF.2.mul hG.1)⟩

theorem VectorDegreeLE.pow (hF : VectorDegreeLE F 1) : ∀ a, VectorDegreeLE (fun x => F x ^ a) a
  | 0 => fun v => degreeLE_const ⟪v, 1⟫ 0
  | a + 1 => (hF.pow a).mul hF

/-- A dial that follows a linear function has degree at most its power. -/
theorem degreeLE_dial {ℓ : (ι → Bool) → ℝ} (hℓ : DegreeLE ℓ 1) (b : ℝ) (u : ℕ) :
    VectorDegreeLE (fun x => dial b u (ℓ x)) u := by
  have z (b) : VectorDegreeLE (fun x => pointer b (ℓ x)) 1 := vectorDegreeLE_iff_re_im.2 ⟨hℓ, degreeLE_const b 1⟩
  have hands (a : Fin (u + 1)) : VectorDegreeLE (fun x => hand u a (pointer b (ℓ x))) (a + (u - a)) :=
    ((z b).pow a).mul ((z (-b)).pow (u - a))
  intro v
  simp only [dial, PiLp.inner_apply, real_inner_smul_right]
  exact .sum fun a _ => ((hands a (v a)).const_mul _).mono (by omega)

end

/-! ## Its length, and how it turns -/

theorem norm_pointer_sq : ‖pointer b t‖ ^ 2 = t ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, pointer, Complex.normSq_mk, sq, sq]

theorem inner_dial : ⟪dial b u t, dial b u t'⟫ =
    (∑ a ∈ range (u + 1), hand u a (pointer b t * conj (pointer b t'))).re / (u + 1) := by
  have mul (a : ℕ) (z z' : ℂ) : hand u a (z * conj z') = hand u a z * conj (hand u a z') := by
    simp only [hand, map_mul, map_pow, mul_pow]
    ring
  rw [real_inner_comm, PiLp.inner_apply, Complex.re_sum, sum_div, sum_range]
  refine sum_congr rfl fun a _ => ?_
  simp only [dial, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← mul_inv, mul_self_sqrt (by positivity), Complex.inner, mul, inv_mul_eq_div]

/-- The squared length of the dial. -/
theorem norm_dial_sq : ‖dial b u t‖ ^ 2 = (t ^ 2 + b ^ 2) ^ u := by
  have each : ∀ a ∈ range (u + 1), (hand u a (pointer b t * conj (pointer b t))).re = (t ^ 2 + b ^ 2) ^ u := by
    intro a ha
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pointer_sq, hand, Complex.conj_ofReal, ← pow_add,
      Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 ha)), ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← real_inner_self_eq_norm_sq, inner_dial, Complex.re_sum, sum_congr rfl each, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)]

theorem norm_dial : ‖dial b u t‖ = ‖pointer b t‖ ^ u := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_dial_sq, pow_right_comm, norm_pointer_sq]

/-- The hands form a geometric series, so they nearly cancel unless `ω` is close to the real line. For `ω = exp (θ √-1)`
this is `|sin ((u + 1) θ)| ≤ 1`. -/
theorem hands_cancel (u : ℕ) (ω : ℂ) : ‖∑ a ∈ range (u + 1), hand u a ω‖ * |ω.im| ≤ ‖ω‖ ^ (u + 1) := by
  have series : (∑ a ∈ range (u + 1), hand u a ω) * (ω - conj ω) = ω ^ (u + 1) - conj ω ^ (u + 1) :=
    geom_sum₂_mul ω (conj ω) (u + 1)
  have chord : ‖ω - conj ω‖ = 2 * |ω.im| := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  have := norm_sub_le (ω ^ (u + 1)) (conj ω ^ (u + 1))
  rw [← series, norm_mul, chord, norm_pow, norm_pow, Complex.norm_conj] at this
  linarith

/-- The pointer swings through an angle `θ` with `sin θ ≥ 2 / (u + 1)`. Here `b |t' - t| = |z| |z'| sin θ` is twice the area
of the triangle that it sweeps. -/
theorem pointer_swings (hu : 7 ≤ u) (hb : 0 < b) (near : |t| ≤ 2 * b) (step : 20 * b ≤ u * |t' - t|) :
    ‖pointer b t‖ * ‖pointer b t'‖ ≤ (u + 1) / 2 * (b * |t' - t|) := by
  have square : ‖pointer b t‖ ^ 2 ≤ 5 * b ^ 2 := by
    linarith [norm_pointer_sq (b := b) (t := t), pow_le_pow_left₀ (abs_nonneg t) near 2, sq_abs t]
  have short : ‖pointer b t‖ ≤ 9 / 4 * b :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith [sq_nonneg b])
  have triangle : ‖pointer b t'‖ ≤ ‖pointer b t‖ + |t' - t| := by
    have : pointer b t' = pointer b t + (t' - t : ℝ) := Complex.ext (by simp [pointer]) (by simp [pointer])
    rw [this, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_add_le _ _
  have hu : (7 : ℝ) ≤ u := by exact_mod_cast hu
  calc ‖pointer b t‖ * ‖pointer b t'‖ ≤ ‖pointer b t‖ * (‖pointer b t‖ + |t' - t|) := by gcongr
    _ ≤ 5 * b ^ 2 + 9 / 4 * b * |t' - t| := by linarith [mul_le_mul_of_nonneg_right short (abs_nonneg (t' - t))]
    _ ≤ (u + 9) / 4 * (b * |t' - t|) := by linarith [mul_le_mul_of_nonneg_left step hb.le]
    _ ≤ (u + 1) / 2 * (b * |t' - t|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 3.2.** Within `2 b` of the origin, every step of length at least `20 b / u` turns the dial. -/
theorem dial_turns (hu : 7 ≤ u) (hb : 0 < b) (near : |t| ≤ 2 * b) (step : 20 * b ≤ u * |t' - t|) :
    3 / 4 ≤ sin (angle (dial b u t) (dial b u t')) ^ 2 := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = pointer b t * conj (pointer b t') := ⟨_, rfl⟩
  have norm : ‖ω‖ = ‖pointer b t‖ * ‖pointer b t'‖ := by rw [hω, norm_mul, Complex.norm_conj]
  have area : |ω.im| = b * |t' - t| := by
    have : ω.im = b * (t' - t) := by simp [hω, pointer]; ring
    rw [this, abs_mul, abs_of_pos hb]
  have moved : 0 < |ω.im| := area ▸ mul_pos hb (pos_of_mul_pos_right (by linarith) u.cast_nonneg)
  have swing : ‖ω‖ ≤ (u + 1) / 2 * |ω.im| := by rw [norm, area]; exact pointer_swings hu hb near step
  -- The hands cancel to at most half their total length, so the cosine is at most `1 / 2`.
  have half : ‖∑ a ∈ range (u + 1), hand u a ω‖ ≤ ‖ω‖ ^ u / 2 * (u + 1) := by
    refine le_of_mul_le_mul_right ((hands_cancel u ω).trans ?_) moved
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left swing (pow_nonneg (norm_nonneg ω) u)]
  have product : |⟪dial b u t, dial b u t'⟫| ≤ ‖ω‖ ^ u / 2 := by
    rw [inner_dial, ← hω, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u + 1), div_le_iff₀ (by positivity)]
    exact (Complex.abs_re_le_norm _).trans half
  have cosine : |cos (angle (dial b u t) (dial b u t'))| ≤ 1 / 2 := by
    rw [cos_angle, norm_dial, norm_dial, ← mul_pow, ← norm, abs_div, abs_pow, abs_norm]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  rw [sin_sq, ← sq_abs]
  linarith [pow_le_pow_left₀ (abs_nonneg _) cosine 2]

end ParityThreshold
