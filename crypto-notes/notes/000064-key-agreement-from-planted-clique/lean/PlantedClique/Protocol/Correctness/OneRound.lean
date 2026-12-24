import PlantedClique.Protocol.Reflection
import PlantedClique.Protocol.Estimates

/-!
# One round passes on the value (Proposition 9.6, Step 1)

The message of a round has nearly the mean α ω (A x)ᵀ / ν, and the next value is linear in this message. So the next
value is on average the present one times a factor γ of about 2 / ν³, although the vectors have become `n` times
shorter.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset Matrix

variable (L : Params) {t : ℕ}

/-! ## A secret resembles its noisy copy -/

/-- The inner product of a secret with its noisy copy, per entry. -/
def likeness (new : L.Secret t × (L.Dim t → ℝ)) : ℝ := rowSum new.1 ⬝ᵥ new.2 / (L.n ^ t : ℕ)

/-- Its mean is 1, since the copy has the secret as its mean, and the secret has variance 1. -/
theorem ex_likeness (t : ℕ) : ((L.fresh t).ex fun new => L.likeness new) = 1 := by
  have mean (x : L.Secret t) : ((noisyCopy L.K' (rowSum x)).ex fun c => rowSum x ⬝ᵥ c) = rowSum x ⬝ᵥ rowSum x :=
    (around_noisyCopy fun _ => by crude).ex_dotProduct (rowSum x)
  simp only [likeness, fresh, Law.ex_div_const, Law.ex_bind, Law.ex_map, mean]
  simp [dotProduct, ← sq, Law.ex_sum, ex_rowSum_sq L.K_pos, L.n_pos.ne']

/-- Both vectors are almost always modest. -/
theorem fresh_modest (ht : t ≤ L.R + 1) :
    L.Overwhelming 2 (L.fresh t) fun new => L.Modest (rowSum new.1) ∧ L.Modest new.2 :=
  (L.modest_of_uniform ht (L.fresh_map_fst t)).and (.of_pr_le (L.pr_copy_not_modest ht))

/-- They are always bounded, and so is their inner product. -/
theorem abs_likeness_le (ht : t ≤ L.R + 1) {new} (mem : new ∈ (L.fresh t).support) :
    |L.likeness new| ≤ L.K * √L.K' := by
  simp only [fresh, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨x, -, c, copy, rfl⟩ := mem
  rw [likeness]
  crude [abs_le_of_mem_noisyCopy copy]

theorem Modest.abs_dotProduct_le {L : Params} {x y : L.Dim t → ℝ} (hx : L.Modest x) (hy : L.Modest y) :
    |x ⬝ᵥ y / (L.n ^ t : ℕ)| ≤ (L.ℓ : ℝ) ^ 2 := by
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  calc |x ⬝ᵥ y| ≤ ∑ i, |x i| * |y i| := (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ ≤ ∑ _i : L.Dim t, (L.ℓ : ℝ) * L.ℓ := by grw [hx, hy]
    _ = _ := by simp [sq, mul_comm]

/-! ## The factor γ -/

/-- The paper's γᵢ: the fraction of the value that a round keeps. -/
def roundGain (t : ℕ) : ℝ := ((L.fresh t).ex fun new => gain (L.direction new.2) * L.likeness new) / L.ν ^ 3

/-- For a modest copy the vector ω is short, so α is nearly 2. -/
theorem Modest.abs_gain_sub_le {L : Params} {c : L.Dim t → ℝ} (hc : L.Modest c) :
    |gain (L.direction c) - 2| ≤ 2 * ((L.ℓ : ℝ) ^ 2 / L.ν ^ 2) := by
  have length : L.direction c ⬝ᵥ L.direction c = c ⬝ᵥ c / (L.n ^ t : ℕ) / L.ν ^ 2 := by
    simp only [direction, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  generalize L.direction c = ω at length
  calc |gain ω - 2| = |gain ω * ω ⬝ᵥ ω| := by rw [abs_sub_comm, ← gain_mul ω, mul_one_add, add_sub_cancel_left]
    _ = |gain ω| * (|c ⬝ᵥ c / (L.n ^ t : ℕ)| / L.ν ^ 2) := by rw [abs_mul, length, abs_div, abs_sq]
    _ ≤ _ := by grw [abs_gain_le, hc.abs_dotProduct_le hc]

/-- So γ ν³ is near 2. -/
private theorem abs_ex_gain_mul_sub_le (ht : t ≤ L.R + 1) :
    |((L.fresh t).ex fun new => gain (L.direction new.2) * L.likeness new) - 2| ≤ 1 := by
  have usual (new : L.Secret t × _) (modest : L.Modest (rowSum new.1) ∧ L.Modest new.2) :
      |gain (L.direction new.2) * L.likeness new - 2 * L.likeness new| ≤ 1 / 2 :=
    calc _ = |gain (L.direction new.2) - 2| * |L.likeness new| := by rw [← sub_mul, abs_mul]
      _ ≤ 2 * ((L.ℓ : ℝ) ^ 2 / L.ν ^ 2) * (L.ℓ : ℝ) ^ 2 := by
          grw [modest.2.abs_gain_sub_le, likeness, modest.1.abs_dotProduct_le modest.2]
      _ = 2 / L.ν := by rw [L.ν_eq]; field_simp
      _ ≤ 1 / 2 := by grw [← L.ν_large]; norm_num
  have mean := (L.fresh_modest ht).abs_ex_sub_le one_half_pos.le usual fun new mem => by
    crude [abs_gain_le, L.abs_likeness_le ht mem]
  have small : 2 * (1 / (L.m : ℝ) ^ 70) ≤ 1 := by crude
  rw [Law.ex_const_mul, ex_likeness, mul_one] at mean
  linarith

/-- Hence γ lies between 1 / ν³ and 1. -/
theorem le_roundGain (ht : t ≤ L.R + 1) : 1 / (L.ν : ℝ) ^ 3 ≤ L.roundGain t :=
  div_le_div_of_nonneg_right (by linarith [(abs_le.1 (L.abs_ex_gain_mul_sub_le ht)).1]) (by positivity)

theorem abs_roundGain_le (ht : t ≤ L.R + 1) : |L.roundGain t| ≤ 1 := by
  rw [abs_of_nonneg (le_trans (by positivity) (L.le_roundGain ht))]
  refine div_le_one_of_le₀ ?_ (by positivity)
  linarith [(abs_le.1 (L.abs_ex_gain_mul_sub_le ht)).2, pow_le_pow_left₀ (by norm_num) L.ν_large 3]

/-! ## The mean of the next value -/

/-- The value, as the paper writes it. -/
theorem value_eq_sum (σ : State L.Message L.Secret t) : L.value σ
    = (∑ q, rowSum σ.2.2 q.1 * rowSum σ.2.1 q.2 * sgn (σ.1 q)) / (√(L.n ^ t : ℕ) * √(L.n ^ (t + 1) : ℕ)) := by
  rw [value, scaled, smul_mulVec, dotProduct_smul, ← outer_dotProduct, smul_eq_mul, dotProduct]
  simp only [outer]
  field_simp

/-- It is linear in the message. So if the message has nearly the mean a bᵀ, we know the mean of the value. -/
theorem abs_ex_value_sub_le (ht : t ≤ L.R) {μ : Law (L.Message t)} {a : L.Dim t → ℝ} {b : L.Dim (t + 1) → ℝ}
    (means : ∀ q, |(μ.ex fun B => sgn (B q)) - outer a b q| ≤ L.tiny) (x : L.Secret (t + 1)) (y : L.Secret t) :
    |(μ.ex fun B => L.value (B, x, y)) - rowSum y ⬝ᵥ a * rowSum x ⬝ᵥ b / (√(L.n ^ t : ℕ) * √(L.n ^ (t + 1) : ℕ))|
      ≤ 1 / (L.m : ℝ) ^ 70 := by
  rw [← outer_dotProduct_outer, dotProduct]
  simp only [value_eq_sum, Law.ex_div_const, Law.ex_sum, Law.ex_const_mul, outer.eq_1 (rowSum y), ← sub_div,
    ← sum_sub_distrib, ← mul_sub]
  crude [means]

/-- The message of a round has nearly the mean α ω (A x)ᵀ / ν. -/
theorem abs_ex_tell_sub_le (ht : t < L.R) {A : Matrix (L.Dim (t + 1)) (L.Dim (t + 2)) ℝ} (hA : A.opNorm ≤ 1)
    {x : L.Dim (t + 2) → ℝ} (hx : L.Modest (A *ᵥ x)) (ω : L.Dim t → ℝ) (q : L.Dim t × L.Dim (t + 1)) :
    |((L.tell A x ω).ex fun Z => sgn (Z q)) - outer (gain ω • ω) ((L.ν : ℝ)⁻¹ • A *ᵥ x) q| ≤ L.tiny := by
  -- It is the message for a modest bias plus noise of variance at most 1.
  obtain ⟨N, white, linear⟩ := L.tell_eq hA ω
  have modest : L.Modest (bias A ω *ᵥ x) := fun q => by
    grw [bias_mulVec, outer, abs_mul, hx, abs_apply_le_l2Norm (gain ω • ω), l2Norm_gain_smul_le, one_mul]
  have norm : N.opNorm ≤ 1 := opNorm_le_one_of_add_eq_one ((add_comm _ _).trans white)
  have bounded (e) (mem : e ∈ ((noise L.K _).map (N *ᵥ ·)).support) (q) : |(bias A ω *ᵥ x) q + e q| ≤ √L.K' := by
    obtain ⟨g, drawn, rfl⟩ := Law.mem_support_map.1 mem
    have entries (r) : |N q r| ≤ 1 := (norm_apply_le_opNorm N q r).trans norm
    show |(bias A ω *ᵥ x) q + ∑ r, N q r * g r| ≤ _
    crude [modest, entries, abs_le_of_mem_noise drawn]
  have small := (modest q).trans L.ℓ_le_half_ν
  -- So Lemma 13.4 gives its mean.
  calc _ = |((L.tell A x ω).ex fun Z => sgn (Z q)) - (bias A ω *ᵥ x) q / L.ν| := by
        simp only [bias_mulVec, outer, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, mul_div_assoc]
    _ ≤ 2 * Real.exp (-((L.ν : ℝ) ^ 2 / 16)) := by
        rw [linear]
        exact (around_mulVec_noise norm).abs_ex_message_sub_le bounded (by linarith [L.ν_large]) small
    _ ≤ L.tiny := L.two_mul_exp_le_tiny (by gcongr; exacts [L.ℓ_le_ν, by norm_num])

/-- **Equation (9.1),** with the error m⁻⁷⁰. From a regular state, the next value has the mean γ times the present one.
For us a state is regular if ‖A₀‖ ≤ 1/4 and A₀ x is modest, which asks more than the paper does. -/
theorem abs_ex_next_value_sub_le (ht : t < L.R) {B : L.Message (t + 1)} (hB : (L.scaled B).opNorm ≤ 1 / 4)
    {x : L.Secret (t + 2)} (hx : L.Modest (L.scaled B *ᵥ rowSum x)) (y : L.Secret (t + 1)) :
    |((L.speak t B x).ex fun s => L.value (s.1, y, s.2)) - L.roundGain t * L.value (B, x, y)| ≤ 1 / (L.m : ℝ) ^ 70 := by
  rw [speak, shrink_eq_self hB, roundGain, ← Law.ex_div_const, ← Law.ex_mul_const]
  -- Fix the new secret and its noisy copy. Then we know the mean of the message, and so that of the value.
  refine (L.fresh t).abs_ex_sub_le_const fun new => ?_
  have means := L.abs_ex_tell_sub_le ht (hB.trans (by norm_num)) hx (L.direction new.2)
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) (L.abs_ex_value_sub_le ht.le means y new.1)
  -- The roots of the dimensions cancel.
  generalize gain (L.direction new.2) = α
  rw [likeness]
  nth_rewrite 1 [← Real.sq_sqrt (Nat.cast_nonneg (L.n ^ t))]
  simp only [direction, value, dotProduct_smul, smul_eq_mul]
  field_simp

end PlantedClique.Params
