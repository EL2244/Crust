import Witness.Instances

/-! # The claims on lines, special inputs, counts and sums, at small curves and at the two curves -/
namespace HashToGroup.Instances
open Standards Small Pins Sp800186

theorem cubic : Irreducible (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C E.b) ∧
    X1 E - ETA E ^ 2 / (X1 E - ETA E ^ 2 / (X1 E - ETA E ^ 2 / (5 - X0 E) - X0 E) - X0 E) = 5 :=
  ⟨(Claim.cubic E).1, ((Claim.cubic E).2 _ (.id _) 5).1 (by decide +kernel) (by decide +kernel)⟩

/-- A field with a root of the cubic. -/
theorem cycle : ∃ (K : Type) (_ : Field K) (ι : GF P384.p →+* K) (α : K), α ^ 3 - 3 * α + ι E384.b = 0 := by
  let K := AlgebraicClosure (GF P384.p)
  have d : (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C (algebraMap _ K E384.b)).degree = 3 := by compute_degree!
  obtain ⟨α, h⟩ := IsAlgClosed.exists_root _ (d.trans_ne (by decide))
  exact ⟨K, inferInstance, algebraMap _ K, α, by simpa using h⟩

theorem eta_unique : (16 : GF 23) = ETA E ∧ (7 : GF 23) ≠ ETA E ∧ ¬IsSquare (7 : GF 23) :=
  ⟨(Claim.eta_unique E 16).2 ⟨by decide +kernel, 4, by decide⟩, by decide +kernel,
    fun h => absurd ((Claim.eta_unique E 7).2 ⟨by decide +kernel, h⟩) (by decide +kernel)⟩

theorem first_abscissa : {t | IsSquare (g E (X0 E + ETA E * t ^ 2))}.ncard = 11 := Claim.first_abscissa E

theorem form_AC : formAC E (7, 3) = formC E (7, 3) := Claim.form_AC E _

theorem not_abscissa : ¬E.OnCurve (some (X1 E, 8)) := Claim.not_abscissa E 8

theorem on_line : preimages (fun j => onPairs E (1 + j * 3, 2 + j * 4)) P ≤ 3 ∧
    preimages (fun j => onPairs E (1 + j * 3, 2 + j * 4)) Q ≤ 2 :=
  ⟨(Claim.on_line E 1 2 3 4 (by decide) (by decide) P).trans (by decide +kernel),
    (Claim.on_line E 1 2 3 4 (by decide) (by decide) Q).trans (by decide +kernel)⟩

theorem fixed_s : point E (formB E (7, 3)) = -point E (formB E (7, 0)) ∧ point E (formB E (7, 4)) = point E (formB E (7, 0)) :=
  ⟨(Claim.fixed_s E 7 3 (by decide +kernel)).trans (if_pos (by decide +kernel)),
    (Claim.fixed_s E 7 4 (by decide +kernel)).trans (if_neg (by decide +kernel))⟩

theorem fixed_t : formB E (1, 5) = formB E (2, 5) := Claim.fixed_t E 1 2 5 (by decide +kernel) (by decide +kernel)

theorem t_zero : affine (formB E (0, 0)) = some (P0 E) ∧ affine (formB E (1, 0)) = some (P0 E) ∧
    affine (formB E (7, 0)) ≠ some (P0 E) :=
  ⟨(Claim.t_zero E 0).2 (.inl rfl), (Claim.t_zero E 1).2 (.inr (by decide +kernel)),
    mt (Claim.t_zero E 7).1 (by decide +kernel)⟩

theorem through_origin : preimages (fun h => onPairs E (-2 * h, h)) P = 19 := by
  have := (Claim.through_origin E P (by decide +kernel)).2
  rw [τE] at this; omega

theorem zero_input : affine (DERIVE E 1 0) = some (P0 E) := Claim.zero_input E

theorem count_neg_P0 : preimages (onPairs E) (-P) = 29 := by
  have := Claim.count_neg_P0 E P (by decide +kernel)
  rw [τE] at this; omega

theorem success_P0 : success (TRY E (P0 E)) = 15 / 23 := by rw [Claim.success_P0, τE]; norm_num

theorem bias_onPairs_lt : bias (onPairs E) < 17 / 92 := by
  have := Claim.bias_onPairs_lt E (by rw [τE]; decide)
  rw [τE] at this; norm_num at this ⊢; exact this

theorem pointwise : |(preimages (onPairs F) R : ℝ) / (31 : ℕ) ^ 2 * N F - 1| ≤ 22 / 31 ∧
    |success (TRY F (2, 15)) - 1 / 2| ≤ 19 / 62 := by
  have h := Claim.pointwise F R nofun (by decide +kernel)
  have h' := Claim.success_near_half F (2, 15) R.2 (by decide +kernel)
  rw [τF] at h h'
  exact ⟨h.trans_eq (by norm_num), h'.trans_eq (by norm_num)⟩

theorem bias_halves : bias (halves (p := 31) 1) = 900 * (1 / 961 - 1 / 1024) ∧
    |bias (onBytes F 1) - bias (onPairs F)| ≤ 1 / 16 := by
  have h := Claim.bias_halves F (L := 1) (by decide) (by decide)
  have h' := Claim.bias_onBytes_sharp F (L := 1) (by decide)
  rw [show Sec1.clog2 31 = 5 by decide] at h h'
  exact ⟨h.trans (by norm_num), h'.trans_eq (by norm_num)⟩

/-- The two curves have P0, good and bad values of s, and primes close to a power of two. -/
theorem premises : E384.OnCurve (some (P0 E384)) ∧ E521.OnCurve (some (P0 E521)) ∧
    IS_SQUARE (g E384 (X0 E384 - ETA E384 * 1 ^ 2)) ∧ ¬IS_SQUARE (g E384 (X0 E384 - ETA E384 * 3 ^ 2)) ∧
    IS_SQUARE (g E521 (X0 E521 - ETA E521 * 0 ^ 2)) ∧ ¬IS_SQUARE (g E521 (X0 E521 - ETA E521 * 1 ^ 2)) ∧
    (2 ^ Sec1.clog2 P384.p) ^ 2 ≤ 2 * P384.p ^ 2 ∧ (2 ^ Sec1.clog2 P521.p) ^ 2 ≤ 2 * P521.p ^ 2 := by
  decide +kernel

/-- The base points meet the hypotheses of the remaining claims on single points. -/
theorem base_points_384 : ∃ h : E384.OnCurve (some P384.G),
    |(preimages (onPairs E384) ⟨_, h⟩ : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |(preimages (onBytes E384 48) ⟨_, h⟩ : ℝ) / 256 ^ 96 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |success (TRY E384 P384.G) - 1 / 2| ≤ 2 ^ (-194.176 : ℝ) ∧
    biasOn (fun coins => (INVERT E384 48 256 (some P384.G) coins).map (halves 48))
      {h' | onPairs E384 h' = ⟨_, h⟩} ≤ 1 / 2 ^ 255 ∧
    biasOn (fun coins => (FourthRoot.INVERT E384 48 256 (some P384.G) coins).map (halves 48))
      {uv | FourthRoot.onPairs E384 uv = ⟨_, h⟩} ≤ 1 / 2 ^ 255 ∧
    Game.meanTries (TRY E384 P384.G) 256 ≤ .ofReal (2 + 1 / 2 ^ 191) ∧
    preimages (fun X : Vector Byte 48 => onBytes E384 48 (X ++ X)) ⟨_, h⟩ ≤ 4 :=
  have h : E384.OnCurve (some P384.G) := P384.valid.onCurve
  have ne : P384.G ≠ P0 E384 := by decide +kernel
  have d := Claim.pointwise_decimal_384 _ h ne
  ⟨h, d.1, d.2.1, d.2.2, Claim.invert_fibre_numbers.1 _ h ne, Claim.FourthRoot.invert_fibre_numbers.1 ⟨_, h⟩,
    (Claim.mean_tries _).1 _ h ne,
    (Claim.on_lines_384 0 ⟨_, h⟩ _ (.tail _ (.tail _ (.head _)))).trans_eq (if_neg (mt Option.some.inj ne))⟩

theorem base_points_521 : ∃ h : E521.OnCurve (some P521.G),
    |(preimages (onPairs E521) ⟨_, h⟩ : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |(preimages (onBytes E521 66) ⟨_, h⟩ : ℝ) / 256 ^ 132 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |success (TRY E521 P521.G) - 1 / 2| ≤ 2 ^ (-262.493 : ℝ) ∧
    biasOn (fun coins => (INVERT E521 66 320 (some P521.G) coins).map (halves 66))
      {h' | onPairs E521 h' = ⟨_, h⟩} ≤ 1 / 2 ^ 319 ∧
    biasOn (fun coins => (FourthRoot.INVERT E521 66 320 (some P521.G) coins).map (halves 66))
      {uv | FourthRoot.onPairs E521 uv = ⟨_, h⟩} ≤ 1 / 2 ^ 319 ∧
    Game.meanTries (TRY E521 P521.G) 320 ≤ .ofReal (2 + 1 / 2 ^ 259) ∧
    preimages (fun X : Vector Byte 66 => onBytes E521 66 (X ++ X)) ⟨_, h⟩ ≤ 384 :=
  have h : E521.OnCurve (some P521.G) := P521.valid.onCurve
  have ne : P521.G ≠ P0 E521 := by decide +kernel
  have d := Claim.pointwise_decimal_521 _ h ne
  ⟨h, d.1, d.2.1, d.2.2, Claim.invert_fibre_numbers.2 _ h ne, Claim.FourthRoot.invert_fibre_numbers.2 ⟨_, h⟩,
    (Claim.mean_tries _).2 _ h ne,
    (Claim.on_lines_521 0 ⟨_, h⟩ _ (.tail _ (.tail _ (.head _)))).trans_eq (if_neg (mt Option.some.inj ne))⟩

/-- The value of s that complements give on P-384 meets the hypothesis of fixed_s. -/
theorem complement : let s : GF P384.p := .ofNat _ (2 ^ 384 - 1)
    point E384 (formB E384 (s, 1)) = -point E384 (formB E384 (s, 0)) :=
  have := Claim.admissible.1
  (Claim.fixed_s E384 _ 1 (Claim.complement_384 0).1).trans (if_pos (by decide +kernel))

/-- The ratios τ/p lie between neighbouring powers of two. -/
theorem ratios : (τ E384 : ℝ) / P384.p ∈ Set.Icc (2 ^ (-195 : ℝ)) (2 ^ (-194 : ℝ)) ∧
    (τ E521 : ℝ) / P521.p ∈ Set.Icc (2 ^ (-263 : ℝ)) (2 ^ (-262 : ℝ)) :=
  have mono {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := Real.rpow_le_rpow_of_exponent_le one_le_two h
  ⟨Set.Icc_subset_Icc (mono (by norm_num)) (mono (by norm_num)) Claim.exponents_384.2.1,
    Set.Icc_subset_Icc (mono (by norm_num)) (mono (by norm_num)) Claim.exponents_521.2.1⟩

/-! ## Sums of two maps -/

theorem oddOrder : OddOrder E384 ∧ OddOrder E521 ∧ OddOrder E :=
  have := Claim.admissible.1
  have := Claim.admissible.2
  ⟨Claim.Sums.oddOrder _, Claim.Sums.oddOrder _, Claim.Sums.oddOrder _⟩

theorem total_branch : Represents E (TOTAL E 5) (totalBranch E 5) ∧ totalBranch E 5 ≠ 0 ∧ formB E (1, 5) = TOTAL E 5 ∧
    preimages (totalBranch E) Q ≤ 2 ∧ (totalBranch E 5 + totalBranch E 6).1 = Baseline.totalTwice E 5 6 :=
  have := oddOrder.2.2
  have h := Claim.Sums.total_branch E 5
  ⟨h.1, h.2.1, h.2.2 1 (by decide +kernel), Claim.Sums.total_preimages E Q, Claim.Sums.twice_eq E 5 6⟩

theorem sum_inverse : Exact (TRYSUM E (fun j => (totalBranch E j).1) Q.1) {c | totalBranch E c.1 + totalBranch E c.2 = Q} :=
  have := oddOrder.2.2
  Claim.Sums.inverse E rfl (totalBranch E) Q

theorem swu_collisions : collisions (Rfc9380.map_to_curve_simple_swu (Rfc9380.sqrt_ts_ct Rfc9380.P384.Z ·)
    E384.a E384.b Rfc9380.P384.Z) ≤ 4 * P384.p + 21 := by
  have := oddOrder.1
  have e : E384.a = Rfc9380.P384.A ∧ E384.b = Rfc9380.P384.B := by rw [E384, ← Rfc9380.curves_eq.2.1]; exact ⟨rfl, rfl⟩
  exact Claim.Sums.swu_collisions E384 _ _ (by rw [e.1, e.2]; exact Rfc9380.P384.recommended.criteria)
    (Rfc9380.isSqrt_ts_ct _)

theorem sixth_root : Represents E (SixthRoot.MAP E (0, 5)) (toPoint E (ICART E (3 * 1)) + totalBranch E 5) :=
  have := oddOrder.2.2
  Claim.Sums.sixth_root E rfl (by rw [N_eq]; decide +kernel) 0 5

end HashToGroup.Instances
