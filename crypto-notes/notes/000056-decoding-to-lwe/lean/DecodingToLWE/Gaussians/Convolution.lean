import DecodingToLWE.Gaussians.IndependentSums
import DecodingToLWE.Gaussians.RandomizedRounding

/-! # Rounding twice is rounding once

Round a real number at random, scale the result, and round again. If the widths are large enough, the outcome is close to a
single rounding, and the variances add up. This one statement takes the place of parts (b), (c) and (d) of Lemma 11.3, so no
continuous Gaussian is needed. As in the paper, the proof completes a square and sums in two ways. -/

noncomputable section
namespace DecodingToLWE
open Real
variable {Q q : ℕ} [NeZero Q] [NeZero q] {T σ σ₀ σ₁ σ₂ a : ℝ}

/-- The joint weight of the two roundings `k` and `z` is a Gaussian in `z` times a Gaussian in `k` whose centre depends on `z`. -/
theorem complete_square (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) (sq : σ ^ 2 = (a * σ₁) ^ 2 + σ₂ ^ 2) (c y k z : ℝ) :
    gaussianWeight σ₁ (k - c) * gaussianWeight σ₂ (z - (y + a * k)) = gaussianWeight σ (z - (y + a * c)) *
      gaussianWeight (σ₁ * σ₂ / σ) (k - (c + a * σ₁ ^ 2 * (z - (y + a * c)) / σ ^ 2)) := by
  have : 0 < a ^ 2 * σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  simp only [gaussianWeight, ← exp_add, div_pow, sq, mul_pow]
  congr 1
  field_simp
  ring

/-- Scaling by q / Q makes sense for residues modulo `Q`. -/
theorem roundMod_scaled (hσ : 0 < σ) (scale : a * Q = q) (y : ℝ) (k : ℤ) :
    roundMod q σ (y + a * (k : ZMod Q).val) = roundMod q σ (y + a * k) := by
  have : y + a * (k : ZMod Q).val = (q * -(k / Q) : ℤ) + (y + a * k) := by
    rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    generalize k / Q = j
    push_cast
    rw [← scale]; ring
  rw [this, roundMod_int_add hσ]
  simp

/-- **The convolution lemma.** The scale is `a` = q / Q. -/
theorem close_round_round (hT : 1 ≤ T) (scale : a * Q = q) (wide₁ : 2 * T ≤ σ₁) (wide₂ : T ≤ σ₂) (wide₂' : 2 * T * a ≤ σ₂)
    (hσ : 0 < σ) (sq : σ ^ 2 = (a * σ₁) ^ 2 + σ₂ ^ 2) (c y : ℝ) :
    Close (2 * exp (-T ^ 2)) ((roundMod Q σ₁ c).bind fun x => roundMod q σ₂ (y + a * x.val))
      (roundMod q σ (y + a * c)) := by
  have h₁ : 0 < σ₁ := by linarith
  have h₂ : 0 < σ₂ := by linarith
  have a0 : 0 ≤ a := le_of_mul_le_mul_right (by rw [zero_mul, scale]; positivity) (Nat.cast_pos.2 (NeZero.pos Q))
  have wide : T ≤ σ₁ * σ₂ / σ := by
    rw [le_div_iff₀ hσ]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have first := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) wide₂' 2) (sq_nonneg σ₁)
    have second := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) wide₁ 2) (sq_nonneg σ₂)
    rw [mul_pow, sq]
    linarith [sq_nonneg (σ₁ * σ₂)]
  refine close_of_proportional (A := theta σ₂ 0 * theta σ₁ c) (B := theta (σ₁ * σ₂ / σ) 0 * theta σ (y + a * c))
    (exp_neg_sq_le_one T) (mul_pos (theta_pos h₂ _) (theta_pos h₁ _)) fun x => ?_
  obtain ⟨f, f0, mass⟩ : ∃ f : ZMod q → ℝ, (∀ z, 0 ≤ f z) ∧ ∀ μ : Law (ZMod q), μ.mass x = μ.ex f :=
    ⟨fun z => if z = x then 1 else 0, fun _ => by positivity, fun μ => μ.pr_eq _⟩
  rw [mass, mass, mul_assoc, mul_assoc]
  -- The weight of the event that the first rounding gives `k`, the second gives `z`, and `z` is `x` modulo `q`.
  let weight (p : ℤ × ℤ) := gaussianWeight σ₁ (p.1 - c) * gaussianWeight σ₂ (p.2 - (y + a * p.1)) * f p.2
  -- Summing over `z` first gives the two roundings, and summing over `k` first gives the single one. Each inner sum is a
  -- factor `theta`, which is nearly constant.
  have rows (k : ℤ) : HasSum (fun z => weight (k, z))
      (theta σ₂ (y + a * k) * (gaussianWeight σ₁ (k - c) * (roundMod q σ₂ (y + a * (k : ZMod Q).val)).ex f)) := by
    rw [roundMod_scaled h₂ scale, mul_left_comm]
    exact ((hasSum_roundMod h₂ _ f).mul_left _).congr_fun fun z => mul_assoc ..
  have columns (z : ℤ) : HasSum (fun k => weight (k, z))
      (theta (σ₁ * σ₂ / σ) (c + a * σ₁ ^ 2 * (z - (y + a * c)) / σ ^ 2) * (gaussianWeight σ (z - (y + a * c)) * f z)) :=
    ((hasSum_theta (by linarith) _).mul_right _).congr_fun fun k => by
      simp only [weight]; rw [complete_square h₁ h₂ sq]; ring
  have twice := (hasSum_roundMod (q := Q) h₁ c fun x => (roundMod q σ₂ (y + a * x.val)).ex f).mul_left (theta σ₂ 0)
  have once := (hasSum_roundMod hσ (y + a * c) f).mul_left (theta (σ₁ * σ₂ / σ) 0)
  have row_near (k : ℤ) := theta_mul_justBelow hT wide₂ (y + a * k)
    (mul_nonneg (gaussianWeight_pos σ₁ (k - c)).le ((roundMod q σ₂ (y + a * (k : ZMod Q).val)).const_le_ex f0))
  have weight0 (p : ℤ × ℤ) : 0 ≤ weight p := mul_nonneg (mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _)).le (f0 _)
  have total : HasSum weight (∑' p, weight p) := Summable.hasSum <| summable_prod_of_rows weight0 rows <|
    .of_nonneg_of_le (fun k => hasSum_le (fun z => weight0 (k, z)) hasSum_zero (rows k)) (fun k => (row_near k).2)
      twice.summable
  exact ⟨_, .sum (total.prod_fiberwise rows) twice row_near,
    .sum (((Equiv.prodComm ℤ ℤ).hasSum_iff.2 total).prod_fiberwise columns) once fun z =>
      theta_mul_justBelow hT wide _ (mul_nonneg (gaussianWeight_pos _ _).le (f0 _))⟩

/-- Without scaling: the sum of two roundings is close to a rounding of the sum. -/
theorem close_round_add_round (hT : 1 ≤ T) (wide₁ : 2 * T ≤ σ₁) (wide₂ : 2 * T ≤ σ₂) (c y : ℝ) :
    Close (2 * exp (-T ^ 2)) (convolve (roundMod q σ₁ c) (roundMod q σ₂ y)) (roundMod q √(σ₁ ^ 2 + σ₂ ^ 2) (c + y)) := by
  have h₂ : 0 < σ₂ := by linarith
  have h := close_round_round (Q := q) (q := q) (σ := √(σ₁ ^ 2 + σ₂ ^ 2)) (σ₂ := σ₂) hT (one_mul _) wide₁ (by linarith)
    (by linarith) (by positivity) (by rw [sq_sqrt (by positivity), one_mul]) c y
  have shift (x : ZMod q) : roundMod q σ₂ (y + x.val) = (roundMod q σ₂ y).map (x + ·) := by
    rw [add_comm, ← Int.cast_natCast, roundMod_int_add h₂, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [one_mul, shift] at h
  rwa [add_comm c]

/-- The same for many roundings. -/
theorem close_sum_of_roundings {ι : Type} [Finite ι] (hT : 1 ≤ T) (wide₀ : 2 * T ≤ σ₀) (wide : 2 * T ≤ σ) (c₀ : ℝ)
    (c : ι → ℝ) (S : Finset ι) :
    Close (S.card * (2 * exp (-T ^ 2))) (convolve (roundMod q σ₀ c₀) (sumOver S fun j => roundMod q σ (c j)))
      (roundMod q √(σ₀ ^ 2 + S.card * σ ^ 2) (c₀ + ∑ j ∈ S, c j)) := by
  classical
  induction S using Finset.induction_on generalizing σ₀ c₀ with
  | empty => exact .of_eq (by simp [sqrt_sq (show 0 ≤ σ₀ by linarith)]) (by simp)
  | insert j S hj ih =>
    have wider : 2 * T ≤ √(σ₀ ^ 2 + σ ^ 2) :=
      wide₀.trans ((le_sqrt' (by linarith)).2 (le_add_of_nonneg_right (sq_nonneg σ)))
    have rest := ih wider (c₀ + c j)
    rw [sq_sqrt (by positivity)] at rest
    rw [sumOver_insert hj, ← convolve_assoc, Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_succ,
      add_comm _ (1 : ℝ), add_mul, add_mul, one_mul, one_mul, ← add_assoc, ← add_assoc]
    exact ((close_round_add_round hT wide₀ wide c₀ (c j)).bind_left _).trans rest

/-- **Lemma 11.3 (c)**, for any number of summands. -/
theorem close_sum_gaussians (ι : Type) [Fintype ι] [Nonempty ι] {s : ℝ} (hs : 2 ≤ s) :
    Close (Fintype.card ι * (2 * exp (-(s / 2) ^ 2))) (((discreteGaussianMod q s).iid ι).map fun e => ∑ i, e i)
      (discreteGaussianMod q (s * √(Fintype.card ι))) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  have card : (Fintype.card ι : ℝ) = (Finset.univ.erase j).card + 1 := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ j)).symm
  have h := close_sum_of_roundings (q := q) (T := s / 2) (σ₀ := s) (σ := s) (by linarith) (by linarith) (by linarith) 0
    (fun _ => 0) (Finset.univ.erase j)
  rw [← sumOver_insert (Finset.notMem_erase j _) fun _ => roundMod q s 0, Finset.insert_erase (Finset.mem_univ j),
    show s ^ 2 + (Finset.univ.erase j).card * s ^ 2 = s ^ 2 * Fintype.card ι by rw [card]; ring, sqrt_mul (sq_nonneg s),
    sqrt_sq (by linarith), Finset.sum_const_zero, add_zero, roundMod_zero, roundMod_zero] at h
  exact h.mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end DecodingToLWE
