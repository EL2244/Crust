import PlantedClique.Protocol.Reflection
import PlantedClique.Protocol.Estimates

/-!
# Making Bob's reply independent of Alice's secrets (Lemma 9.5)

Bob reads only the component of Alice's first message along his signal, and that component is nearly uniform. So we may
draw it first, let him reply, and only then let Alice draw her secrets and the rest of her message. We call this the
*blind opening*. There are two steps. Drawing the component separately changes almost nothing, and making it uniform
loses at most a factor 2 in the probability of any event, up to a small error.

The second step differs from part (b) of the lemma. The paper bounds the mean square of the likelihood ratio, on all
edges together. We bound the ratio itself, outside a rare event and on one edge at a time.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Finset Matrix

variable (L : Params)

/-! ## The blind opening -/

/-- The paper's z and ε: the signs that make up what Bob reads. -/
abbrev Cover : Type := L.Secret (L.R + 1) × L.First

/-- The paper's Y₀: the signs that carry Alice's signal. -/
abbrev Carrier : Type := (L.Dim (L.R + 1) × L.Cell) × Fin L.K → Bool

/-- The paper's ξ′, which Bob reads in place of ξ. -/
def overheard (ψ : L.Cell → ℝ) (h : L.Cover) : L.Dim (L.R + 1) → ℝ := (L.s : ℝ) • rowSum h.1 + mat (rowSum h.2) *ᵥ ψ

/-- Bob's signal, scaled to length 1. -/
def unitSignal (ψ : L.Cell → ℝ) : L.Cell → ℝ := (L.s : ℝ)⁻¹ • ψ

/-- The paper's u: the matrix `Y`, with its component along `ψ` replaced by `z`. -/
def splice (ψ : L.Cell → ℝ) (Y : L.Dim (L.R + 1) × L.Cell → ℝ) (z : L.Dim (L.R + 1) → ℝ) :
    L.Dim (L.R + 1) × L.Cell → ℝ :=
  Y + outer (z - mat Y *ᵥ L.unitSignal ψ) (L.unitSignal ψ)

/-- The paper's Y′: Alice's first message, put together from its two parts. -/
def rebuild (ψ : L.Cell → ℝ) (h : L.Cover) (Y₀ : L.Carrier) : Law L.First :=
  resample (1 / (L.m : ℝ) ^ 500) (L.splice ψ (rowSum Y₀) (rowSum h.1)) h.2

/-- The opening in which Bob replies before Alice has drawn her secrets. -/
def blindOpening (φ ψ : L.Cell → ℝ) (θ : ℝ) : Law (L.First × State L.Message L.Secret L.R) :=
  (unif L.Cover).bind fun h => (L.fresh L.R).bind fun bob => (L.reply θ bob.2 (L.overheard ψ h)).bind fun X =>
    (L.fresh (L.R + 1)).bind fun alice => (spread L.K (L.ρ • outer alice.2 φ)).bind fun Y₀ =>
      (L.rebuild ψ h Y₀).map fun Y => (Y, X, alice.1, bob.1)

/-! ## The two openings, given the noisy copies `c` and `d` of the parties' secrets -/

section

variable (φ ψ : L.Cell → ℝ) (θ : ℝ) (c : L.Dim (L.R + 1) → ℝ) (d : L.Dim L.R → ℝ)

/-- The mean of the component that Bob reads. -/
def meanRead : L.Dim (L.R + 1) → ℝ := mat (L.ρ • outer c φ) *ᵥ L.unitSignal ψ

/-- A first message together with Bob's reply to it. -/
def withReply (Y : L.First) : Law (L.First × L.Message L.R) := (L.reply θ d (mat (rowSum Y) *ᵥ ψ)).map (Y, ·)

/-- The paper's pair (Y′, X′), given the signs `z`. -/
def replyFirst (z : L.Secret (L.R + 1)) : Law (L.First × L.Message L.R) :=
  (unif L.First).bind fun ε => (L.reply θ d (L.overheard ψ (z, ε))).bind fun X =>
    (spread L.K (L.ρ • outer c φ)).bind fun Y₀ => (L.rebuild ψ (z, ε) Y₀).map (·, X)

private theorem opening_eq_withReply : L.opening φ ψ θ = (L.fresh (L.R + 1)).bind fun alice =>
    (L.fresh L.R).bind fun bob =>
      ((L.first alice.2 φ).bind (L.withReply ψ θ bob.2)).map fun o => (o.1, o.2, alice.1, bob.1) := by
  simp only [opening, withReply, Law.bind_map, Law.map_map]

private theorem blindOpening_eq_replyFirst : L.blindOpening φ ψ θ = (L.fresh (L.R + 1)).bind fun alice =>
    (L.fresh L.R).bind fun bob =>
      ((unif _).bind (L.replyFirst φ ψ θ alice.2 bob.2)).map fun o => (o.1, o.2, alice.1, bob.1) := by
  simp only [blindOpening, replyFirst, unif_prod, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map]
  simp only [Law.bind_comm _ (L.fresh (L.R + 1)), Law.bind_comm (unif _) (L.fresh L.R)]

end

/-! ## The signal is faint -/

/-- The size of the signal that Bob reads, if |⟨φ, ψ⟩| ≤ ν and |c| ≤ m ℓ. The powers of `m` cancel, and the factor n⁻⁶
in ρ pays for those of ν. -/
private theorem read_size_le : L.ρ * ((L.s : ℝ)⁻¹ * L.ν * (L.m * L.ℓ)) ≤ 1 / (4 * L.ℓ) := by
  have losses : 16 * (L.ν : ℝ) ^ (L.p + 3) ≤ (L.n : ℝ) ^ 12 :=
    calc _ ≤ (L.ν : ℝ) ^ (L.p + 3 + 1) := by rw [pow_succ' _ (L.p + 3)]; gcongr; linarith [L.ν_large]
      _ ≤ _ := by exact_mod_cast (L.ν_pow_le (by nlinarith only [L.le_p])).trans (Nat.le_self_pow (by decide) _)
  refine (le_div_iff₀ (by positivity)).2 (le_of_sq_le_sq ?_ zero_le_one)
  calc _ = L.ρ ^ 2 * (16 * (L.ν : ℝ) ^ (L.p + 3) * L.m) := by
        rw [← L.s_sq_mul]; push_cast; rw [L.ν_eq]; field_simp; ring
    _ ≤ L.ρ ^ 2 * ((L.n : ℝ) ^ 12 * L.m) := by gcongr
    _ = 1 ^ 2 := by rw [L.ρ_sq_mul, one_pow]

namespace Typical

variable {L} {φ ψ : L.Cell → ℝ} {θ : ℝ} {c : L.Dim (L.R + 1) → ℝ} {d : L.Dim L.R → ℝ}

/-- The signal that reaches Bob is short, although Alice's secret has m² entries. -/
theorem l2Norm_meanRead_le (h : L.Typical φ ψ θ) (hc : L.Modest c) : l2Norm (L.meanRead φ ψ c) ≤ 1 / (4 * L.ℓ) := by
  have short : l2Norm c ≤ L.m * L.ℓ := by
    simpa [L.n_pow_R_add_one] using l2Norm_le_sqrt_card_mul (v := c) L.ℓ.cast_nonneg hc
  calc l2Norm (L.meanRead φ ψ c) = L.ρ * ((L.s : ℝ)⁻¹ * |φ ⬝ᵥ ψ| * l2Norm c) := by
        rw [meanRead, mat_smul_outer_mulVec, unitSignal, dotProduct_smul]
        simp only [l2Norm_real_smul, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast, abs_of_pos L.ρ_pos, mul_assoc]
    _ ≤ L.ρ * ((L.s : ℝ)⁻¹ * L.ν * (L.m * L.ℓ)) := by grw [h.overlap, short]
    _ ≤ 1 / (4 * L.ℓ) := L.read_size_le

theorem abs_meanRead_le (h : L.Typical φ ψ θ) (hc : L.Modest c) (i : L.Dim (L.R + 1)) : |L.meanRead φ ψ c i| ≤ 1 :=
  (abs_apply_le_l2Norm _ i).trans <|
    (h.l2Norm_meanRead_le hc).trans (div_le_one_of_le₀ (by linarith [L.ℓ_large]) (by positivity))

/-- The mean of Alice's first message has small entries. -/
theorem abs_first_mean_le (h : L.Typical φ ψ θ) (hc : L.Modest c) (q : L.Dim (L.R + 1) × L.Cell) :
    |(L.ρ • outer c φ) q| ≤ 1 := by
  have signal : |φ q.2| ≤ L.s := (h.alice q.2).trans (Nat.one_le_cast.2 L.s_pos)
  have secret : |c q.1| ≤ (L.n : ℝ) ^ 6 := (hc q.1).trans (mod_cast L.ℓ_le_n.trans (Nat.le_self_pow (by decide) _))
  calc _ = L.ρ * |φ q.2| * |c q.1| := by
        rw [Pi.smul_apply, smul_eq_mul, outer, abs_mul, abs_mul, abs_of_pos L.ρ_pos]; ring
    _ ≤ L.ρ * L.s * (L.n : ℝ) ^ 6 := by gcongr
    _ ≤ 1 := L.ρ_mul_s_le

/-! ## Drawing the component along ψ separately -/

/-- Splicing is the reflection of the rounds, for a unit vector ω. So it is a linear map with orthonormal rows. -/
theorem splice_orthonormal (h : L.Typical φ ψ θ) :
    ∃ P : Matrix _ _ ℝ, P * Pᵀ = 1 ∧ ∀ z Y, P *ᵥ Sum.elim z Y = L.splice ψ Y z := by
  have unit : L.unitSignal ψ ⬝ᵥ L.unitSignal ψ = 1 := by
    simp only [unitSignal, smul_dotProduct, dotProduct_smul, h.length, smul_eq_mul]
    field_simp
  refine ⟨fromCols (reflectVector _ (L.unitSignal ψ)) (reflectNoise _ (L.unitSignal ψ)), ?_, fun z Y => ?_⟩
  · rw [transpose_fromCols, fromCols_mul_fromRows, reflect_orthonormal]
  · have reflected := reflect_eq Y z (L.unitSignal ψ)
    rw [reflect, gain, unit, one_add_one_eq_two, div_self two_ne_zero, one_smul] at reflected
    rw [fromCols_mulVec_sumElim]
    exact funext fun q => (congrFun₂ reflected q.1 q.2).symm

/-- So splicing two independent noisy copies, of the mean and of its component, gives nearly Alice's first message. -/
theorem close_spliced (h : L.Typical φ ψ θ) (hc : L.Modest c) :
    Close (1 / (L.m : ℝ) ^ 70) (L.first c φ)
      ((spread L.K (L.meanRead φ ψ c)).bind fun z => (spread L.K (L.ρ • outer c φ)).bind fun Y₀ =>
        spread L.K' (L.splice ψ (rowSum Y₀) (rowSum z))) := by
  obtain ⟨P, orthonormal, spliced⟩ := h.splice_orthonormal
  have mean : L.splice ψ (L.ρ • outer c φ) (L.meanRead φ ψ c) = L.ρ • outer c φ :=
    funext fun q => by simp [splice, meanRead, outer]
  have close := L.close_of_same_covariance (P' := (1 : Matrix _ (L.Dim (L.R + 1) × L.Cell) ℝ))
    (orthonormal.trans (by simp)) ((opNorm_le_one_of_orthonormal orthonormal).trans one_le_two) (by crude)
    (u := Sum.elim (L.meanRead φ ψ c) (L.ρ • outer c φ)) (Sum.forall.2 ⟨h.abs_meanRead_le hc, h.abs_first_mean_le hc⟩)
  simp only [noisyCopy_sumElim, Law.bind_bind, Law.map_bind, spliced, mean, one_mulVec] at close
  exact close.symm

/-- Bob gives nearly the same reply to two matrices that are nearly the same. -/
theorem close_reply (h : L.Typical φ ψ θ) (hd : L.Modest d) (Y Y' : L.Dim (L.R + 1) × L.Cell → ℝ) :
    Close ((L.m : ℝ) ^ 5 * ∑ q, |Y q - Y' q|) (L.reply θ d (mat Y *ᵥ ψ)) (L.reply θ d (mat Y' *ᵥ ψ)) := by
  have read (i : L.Dim (L.R + 1)) : |(mat Y *ᵥ ψ) i - (mat Y' *ᵥ ψ) i| ≤ ∑ q, |Y q - Y' q| :=
    calc _ = |∑ cell, (Y (i, cell) - Y' (i, cell)) * ψ cell| := by simp only [sub_mul, sum_sub_distrib]; rfl
      _ ≤ ∑ cell, |Y (i, cell) - Y' (i, cell)| * |ψ cell| := by grw [abs_sum_le_sum_abs]; simp
      _ ≤ ∑ cell, |Y (i, cell) - Y' (i, cell)| := by grw [h.bob]; simp
      _ = ∑ q ∈ {i} ×ˢ univ, |Y q - Y' q| := by rw [sum_product, sum_singleton]
      _ ≤ ∑ q, |Y q - Y' q| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  refine (close_signs _ _).mono ?_
  calc _ ≤ ∑ q : L.Dim L.R × L.Dim (L.R + 1), |L.replyScale θ * d q.1| / 2 * ∑ q, |Y q - Y' q| := by
        refine sum_le_sum fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, outer, ← mul_assoc, ← mul_sub]
        grw [abs_mul, mul_div_right_comm, read]
    _ ≤ _ := by
        rw [← sum_mul, replyScale]
        gcongr ?_ * _
        crude [h.strength, hd]

/-- So by Lemma 13.3, he may read `u` plus independent noise in place of a noisy copy of `u`. -/
theorem close_resampled (h : L.Typical φ ψ θ) (hd : L.Modest d) {u : L.Dim (L.R + 1) × L.Cell → ℝ}
    (small : ∀ q, |u q| ≤ 1 / (L.m : ℝ) ^ 500 * √L.K') :
    Close (1 / (L.m : ℝ) ^ 70) ((spread L.K' u).bind (L.withReply ψ θ d))
      ((unif L.First).bind fun ε => (resample (1 / (L.m : ℝ) ^ 500) u ε).bind fun Y =>
        (L.reply θ d (mat (u + rowSum ε) *ᵥ ψ)).map (Y, ·)) := by
  have nonneg : 0 ≤ 1 / (L.m : ℝ) ^ 500 := by positivity
  -- On average the two matrices differ very little in each entry.
  have error (q) : |(unif L.First).ex fun ε => (resample (1 / (L.m : ℝ) ^ 500) u ε).ex fun Y =>
      (|rowSum Y q - (u + rowSum ε) q|)| ≤ 1 / (L.m : ℝ) ^ 200 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    grw [Law.ex_sq_le, Law.ex_sq_le]
    simp only [sq_abs, Pi.add_apply, sub_add_eq_sub_sub_swap]
    exact (ex_resample_sq_le L.K'_pos nonneg (by crude) small q).trans (by crude)
  rw [← unif_bind_resample nonneg (by crude) small, Law.bind_bind]
  refine (Close.bind_ex _ fun ε => Close.bind_ex _ fun Y => (h.close_reply hd (rowSum Y) (u + rowSum ε)).map _).mono ?_
  simp only [Law.ex_sum, Law.ex_const_mul]
  crude [error]

/-- **Lemma 9.5(a),** for modest `c` and `d`. The signs `z` that Bob reads may be drawn first. They still carry a little
signal. -/
theorem close_replyFirst (h : L.Typical φ ψ θ) (hc : L.Modest c) (hd : L.Modest d) :
    Close (1 / (L.m : ℝ) ^ 60) ((L.first c φ).bind (L.withReply ψ θ d))
      ((spread L.K (L.meanRead φ ψ c)).bind (L.replyFirst φ ψ θ c d)) := by
  -- In the spliced matrix Bob reads only `z`.
  have read (Y z ε) : mat (L.splice ψ Y (rowSum z) + rowSum ε) *ᵥ ψ = L.overheard ψ (z, ε) := by
    rw [splice, mat_add, mat_add, add_mulVec, add_mulVec, mat_outer_mulVec, unitSignal, smul_dotProduct, h.length]
    simp [overheard, mulVec_smul, sq, smul_sub, L.s_pos.ne']
  have small (Y₀ : L.Carrier) (z : L.Secret (L.R + 1)) (q) :
      |L.splice ψ (rowSum Y₀) (rowSum z) q| ≤ 1 / (L.m : ℝ) ^ 500 * √L.K' := by
    simp only [splice, unitSignal, Pi.add_apply, outer, Pi.sub_apply, mulVec, dotProduct, mat, of_apply, Pi.smul_apply,
      smul_eq_mul]
    crude [h.bob]
  -- First splice. Then fix `z` and `Y₀`, and resample.
  refine (((h.close_spliced hc).bind_left _).trans (δ := 1 / (L.m : ℝ) ^ 70) ?_).mono (by crude)
  simp only [Law.bind_bind]
  refine Close.bind _ fun z => ?_
  simp only [replyFirst, Law.bind_comm _ (spread L.K (L.ρ • outer c φ))]
  refine Close.bind _ fun Y₀ => ?_
  simpa only [read, rebuild, Law.map, Law.bind_comm (resample _ _ _)] using h.close_resampled hd (small Y₀ z)

/-! ## Making that component uniform -/

/-- Passing to the blind opening costs the same factor as making the signs `z` uniform. -/
theorem below_blind (h : L.Typical φ ψ θ) {cost : ℝ} (nonneg : 0 ≤ cost)
    (uniform : ∀ c, L.Modest c → Below cost L.tiny (spread L.K (L.meanRead φ ψ c)) (unif _)) :
    Below cost (1 / (L.m : ℝ) ^ 55) (L.opening φ ψ θ) (L.blindOpening φ ψ θ) := by
  have given {c d} (hc : L.Modest c) (hd : L.Modest d) : Below cost (1 / (L.m : ℝ) ^ 59)
      ((L.first c φ).bind (L.withReply ψ θ d)) ((unif _).bind (L.replyFirst φ ψ θ c d)) :=
    (Below.close_trans (h.close_replyFirst hc hd) ((uniform c hc).bind_left _)).mono le_rfl (by crude)
  -- Alice's noisy copy is almost always modest, and so is Bob's.
  rw [opening_eq_withReply, blindOpening_eq_replyFirst]
  refine L.below_of_modest_copy le_rfl nonneg (δ := 1 / (L.m : ℝ) ^ 57) (by positivity) (by crude) fun alice hc => ?_
  exact L.below_of_modest_copy L.R.le_succ nonneg (δ := 1 / (L.m : ℝ) ^ 59) (by positivity) (by crude) fun bob hd =>
    (given hc hd).map _

end Typical

variable {φ ψ : L.Cell → ℝ} {θ : ℝ}

/-- **Lemma 9.5(a),** for a null run. There the signs `z` are uniform anyway, so the openings are nearly the same. -/
theorem opening_close_blind (h : L.Typical 0 ψ θ) :
    Close (1 / (L.m : ℝ) ^ 55) (L.opening 0 ψ θ) (L.blindOpening 0 ψ θ) := by
  refine (h.below_blind zero_le_one fun c _ => ?_).close
  rw [meanRead, mat_smul_outer_mulVec, zero_dotProduct, mul_zero, zero_smul, spread_zero]
  exact (Below.refl _).mono le_rfl L.tiny_pos.le

/-- Our form of **Lemma 9.5(b).** In a real run, no event is more than about twice as likely as after the blind
opening. -/
theorem opening_below_blind (h : L.Typical φ ψ θ) :
    Below 2 (1 / (L.m : ℝ) ^ 55) (L.opening φ ψ θ) (L.blindOpening φ ψ θ) := by
  refine h.below_blind zero_le_two fun c hc => ?_
  have short := (l2Norm_spread L.K_pos _).trans_le (h.l2Norm_meanRead_le hc)
  exact (signs_below_unif (by linarith [L.ℓ_large]) short).mono le_rfl
    (L.two_mul_exp_le_tiny (by linarith [sq_nonneg (L.ℓ : ℝ)]))

omit L in
/-- What we need of **Lemma 9.5(c).** Given what Bob reads, a small circuit forms the first message from the signs that
carry the signal. The independence that the lemma claims is built into `blindOpening`. -/
theorem randomCirc_rebuild : ∃ c : ℕ, ∀ (L : Params) ψ h, RandomCirc (L.m ^ c) (L.rebuild ψ h) := by
  apply Exists.intro
  intro L ψ h
  have base : 2 ≤ L.m := L.two_le_n.trans L.n_le_m
  have signs : L.K ≤ L.m ^ 200 := by rw [K]
  unfold rebuild
  simp only [resample, splice, Pi.add_apply, outer, Pi.sub_apply, mulVec, dotProduct, mat, of_apply, rowSum]
  easy

end PlantedClique.Params
