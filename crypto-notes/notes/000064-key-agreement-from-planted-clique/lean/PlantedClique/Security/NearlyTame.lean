import PlantedClique.Security.TameVectors
import PlantedClique.Protocol.Reversal
import PlantedClique.Signs.Resampling

/-!
# One step back through the rounds (Steps 2 and 3 in the proof of Lemma 11.2)

A reversed round writes the speaker's old vector as a linear image of the new one, plus noise. The map stretches by at
most √n while the dimension grows by n². So if the new vector is as tame as noise of its dimension, the old one is too.

Two things are not quite linear. The map depends on the length of the new vector, which a reduction can guess. And a
noisy copy is a vector plus noise only up to a small error, which we carry along.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I Ω : Type} [Fintype I] {j t K : ℕ} {Λ Λ' : ℝ}

/-- The length of a noisy copy has only polynomially many values. -/
theorem exists_few_lengths (I : Type) [Fintype I] (K : ℕ) : ∃ lengths : Finset ℝ,
    #lengths ≤ Fintype.card I * K ^ 2 + 1 ∧ ∀ y : I × Fin K → Bool, l2Norm (rowSum y) ∈ lengths := by
  refine ⟨(range (Fintype.card I * K ^ 2 + 1)).image fun k : ℕ => √(k / K), card_image_le.trans (card_range _).le,
    fun y => ?_⟩
  -- Each entry is an integer of size at most K, divided by √K.
  have entry (i : I) : ∃ a ≤ K, rowSum y i ^ 2 = (a : ℝ) ^ 2 / K := by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, ∑ r, sgn (y (i, r)) = z := ⟨∑ r, if y (i, r) then 1 else -1, by simp [sgn]⟩
    have short : |(z : ℝ)| ≤ K := hz ▸ (abs_sum_le_sum_abs _ _).trans (by simp)
    refine ⟨z.natAbs, by simpa [← Nat.cast_le (α := ℝ), Nat.cast_natAbs] using short, ?_⟩
    rw [rowSum, hz, div_pow, Fintype.card_fin, Real.sq_sqrt K.cast_nonneg, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  choose a short square using entry
  refine mem_image.2 ⟨∑ i, a i ^ 2, mem_range_succ_iff.2 ?_, ?_⟩
  · exact sum_le_card_nsmul _ _ _ fun i _ => Nat.pow_le_pow_left (short i) 2
  · rw [← Real.sqrt_sq (l2Norm_nonneg (rowSum y)), l2Norm_sq_real]
    simp only [square, Nat.cast_sum, Nat.cast_pow, sum_div]

/-- By Lemma 13.3, a noisy copy of `u` can be coupled with noise so that their difference is nearly `u`. -/
theorem exists_coupling_with_noise {u : I → ℝ} {δ ε : ℝ} (hK : 0 < K) (low : 0 ≤ δ) (high : δ ≤ 1)
    (small : ∀ i, |u i| ≤ δ * √K) (nonneg : 0 ≤ ε) (error : ∑ _i : I, 2 * δ ≤ ε ^ 2) :
    ∃ π : Law ((I × Fin K → Bool) × (I → ℝ)), π.map (rowSum ·.1) = noisyCopy K u ∧ π.map (·.2) = noise K I ∧
      (π.ex fun c => l2Norm (rowSum c.1 - c.2 - u)) ≤ ε := by
  refine ⟨(unif (I × Fin K → Bool)).bind fun g => (resample δ u g).map (·, rowSum g), ?_, ?_, ?_⟩
  · rw [noisyCopy, ← unif_bind_resample low high small]
    rfl
  · simp only [noise, Law.bind_map, Law.map_map, Law.map_const, Law.bind_pure_comp]
  · refine le_of_sq_le_sq ((Law.ex_sq_le _ _).trans ?_) nonneg
    simp only [l2Norm_sq_real, Law.ex_sum]
    exact (sum_le_sum fun i _ => ex_resample_sq_le hK low high small i).trans error

namespace Params

variable (L : Params)

/-- A vector with the law `κ` consists of sums of `K'` signs, as a noisy copy does, and it can be coupled with a tame
*neighbor* from which it hardly differs. -/
def NearlyTame (j : ℕ) (Λ : ℝ) (κ : Law (I → ℝ)) : Prop :=
  ∃ π : Law ((I × Fin L.K' → Bool) × (I → ℝ)), κ = π.map (rowSum ·.1) ∧ L.Tame j Λ (π.map (·.2)) ∧
    (π.ex fun ω => l2Norm (rowSum ω.1 - ω.2)) ≤ Λ / L.m ^ 200

/-- If `x` hardly differs from a tame vector `u`, then a noisy copy of `x` hardly differs from `u` plus noise. -/
theorem nearlyTame_noisyCopy (ht : t ≤ L.R + 1) (π : Law Ω) (x u : Ω → L.Dim t → ℝ) (tame : L.Tame j Λ (π.map u))
    (near : (π.ex fun ω => l2Norm (x ω - u ω)) ≤ Λ / L.m ^ 200) (bounded : ∀ ω i, |x ω i| ≤ (L.m : ℝ) ^ 200) :
    L.NearlyTame (j + (t + 1)) (Λ + √(√L.n) ^ t) (π.bind fun ω => noisyCopy L.K' (x ω)) := by
  -- Couple the copy of `x ω` with noise, so that on average it is within m⁻²⁰⁰ of `x ω` plus that noise.
  choose coupled copy pure_noise added using fun ω =>
    exists_coupling_with_noise (u := x ω) (δ := 1 / (L.m : ℝ) ^ 500) (ε := 1 / (L.m : ℝ) ^ 200) L.K'_pos
      (by positivity) (by crude) (fun i => (bounded ω i).trans (by crude)) (by positivity) (by crude)
  -- The new tame vector is `u ω` plus the same noise.
  refine ⟨π.bind fun ω => (coupled ω).map fun c => (c.1, u ω + c.2), ?_,
    (tame.add (L.tame_noise_of_power (K := L.K') ht 1998 (by rw [K']))).congr ?_, ?_⟩
  · simp only [← copy, Law.bind_map, Law.map_map]
  · rw [Law.bind_map, Law.map_bind]
    exact π.bind_congr fun ω => by rw [← pure_noise ω, Law.map_map, Law.map_map]
  -- The two errors add up.
  calc _ ≤ π.ex fun ω => (coupled ω).ex fun c => l2Norm (x ω - u ω) + l2Norm (rowSum c.1 - c.2 - x ω) :=
        π.ex_mono fun ω => (coupled ω).ex_mono fun c =>
          le_of_eq_of_le (congrArg l2Norm (by dsimp only; abel)) (l2Norm_add_le _ _)
    _ ≤ Λ / L.m ^ 200 + 1 / L.m ^ 200 := by
        simpa only [Law.ex_add, Law.ex_const] using add_le_add near (π.ex_le_const added)
    _ ≤ _ := by rw [← add_div]; gcongr; exact one_le_pow₀ L.one_le_fourth_root

variable {L}

theorem NearlyTame.mono {κ : Law (I → ℝ)} {j' : ℕ} (h : L.NearlyTame j Λ κ) (more : j ≤ j') (le : Λ ≤ Λ') :
    L.NearlyTame j' Λ' κ :=
  let ⟨π, copy, tame, near⟩ := h
  ⟨π, copy, tame.mono more le, near.trans (by gcongr)⟩

/-- Apply a linear map to a nearly tame vector `c`, add a linear image of noise, and take a noisy copy. The result is
nearly tame, even though both maps depend on the length of `c`. -/
theorem NearlyTame.step {t' : ℕ} {κ : Law (L.Dim t' → ℝ)} (h : L.NearlyTame j Λ κ) (nonneg : 0 ≤ Λ) (ht : t ≤ L.R + 1)
    (ht' : t' ≤ L.R + 1) {a : ℝ} {A : ℝ → Matrix (L.Dim t) (L.Dim t') ℝ} {Q : ℝ → Matrix (L.Dim t) (L.Dim t) ℝ}
    (hA : ∀ r, (A r).opNorm ≤ a) (hQ : ∀ r, (Q r).opNorm ≤ 1)
    (bounded : ∀ c, l2Norm (A (l2Norm c) *ᵥ c) ≤ (L.m : ℝ) ^ 4) :
    L.NearlyTame (j + 5000 * L.p) (a * Λ + 2 * √(√L.n) ^ t) (κ.bind fun c => (noise L.K (L.Dim t)).bind fun g =>
      noisyCopy L.K' (A (l2Norm c) *ᵥ c + Q (l2Norm c) *ᵥ g)) := by
  obtain ⟨π, rfl, tame, near⟩ := h
  have a_nonneg : 0 ≤ a := (opNorm_nonneg _).trans (hA 0)
  let image (r : ℝ) (u : L.Dim t' → ℝ) (g : L.Secret t) := A r *ᵥ u + Q r *ᵥ rowSum g
  -- Apply the maps to the tame neighbor of `c`. For a fixed `r`, that gives a sum of two independent tame vectors.
  have each_guess (r : ℝ) : L.Tame (j + (t + 1)) (a * Λ + 1 * √(√L.n) ^ t) (π.bind fun ω => law (image r ω.2)) :=
    (tame.mulVec (hA r)).add ((L.tame_noise_of_power ht 198 (by rw [Params.K])).mulVec (hQ r))
  -- And a reduction can guess the true length of `c`.
  obtain ⟨lengths, few, mem⟩ := exists_few_lengths (L.Dim t') L.K'
  let length (ω : (L.Dim t' × Fin L.K' → Bool) × (L.Dim t' → ℝ)) := l2Norm (rowSum ω.1)
  have guessed := Tame.guess π length (few.trans (L.lengths_lt ht')) (mem ·.1) (by positivity) each_guess
  -- The images of `c` and of its neighbor are at most `a` times as far apart as they were.
  have still_near : (π.ex fun ω => (unif (L.Secret t)).ex fun g =>
      l2Norm (image (length ω) (rowSum ω.1) g - image (length ω) ω.2 g)) ≤ (a * Λ + 1 * √(√L.n) ^ t) / L.m ^ 200 := by
    simp only [image, add_sub_add_right_eq_sub, ← mulVec_sub, Law.ex_const]
    calc _ ≤ π.ex fun ω => a * l2Norm (rowSum ω.1 - ω.2) := π.ex_mono fun ω => l2Norm_mulVec_le_of_opNorm_le (hA _) _
      _ ≤ a * (Λ / L.m ^ 200) := by rw [Law.ex_const_mul]; gcongr
      _ ≤ _ := by rw [← mul_div_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity)
  -- The image of `c` is never too large to be copied.
  have entries (c : L.Dim t' → ℝ) (g : L.Secret t) (i : L.Dim t) : |image (l2Norm c) c g i| ≤ (L.m : ℝ) ^ 200 :=
    calc _ ≤ l2Norm (A (l2Norm c) *ᵥ c) + l2Norm (Q (l2Norm c) *ᵥ rowSum g) :=
          (abs_apply_le_l2Norm _ i).trans (l2Norm_add_le _ _)
      _ ≤ L.m ^ 4 + ∑ i, |rowSum g i| :=
          add_le_add (bounded c) ((opNorm_le_one_iff.1 (hQ _) _).trans (l2Norm_le_sum_norm _))
      _ ≤ _ := by crude
  exact (L.nearlyTame_noisyCopy ht (π.prod (unif (L.Secret t))) (fun (ω, g) => image (length ω) (rowSum ω.1) g)
    (fun (ω, g) => image (length ω) ω.2 g) guessed still_near fun _ => entries _ _).mono
    (by have := L.R_add_one; have := L.le_p; omega) (by linarith)

/-! ## The invariant of the rounds -/

variable (L) in
/-- The law `κ`, in dimension `n ^ t`, is nearly tame with a norm of about `n ^ (t / 4 + 1 / 2)`. That is only √n times
the norm of noise, however large the dimension is. -/
def AsTameAsNoise (κ : Law (L.Dim t → ℝ)) : Prop :=
  L.NearlyTame ((t + 1) * (5000 * L.p)) ((t + 2) * √(√L.n) ^ (t + 2)) κ

/-- In dimension at most `n`, this holds even for the noisy copy of a known vector, since a modest vector is short. -/
theorem Modest.asTameAsNoise {x : L.Dim t → ℝ} (modest : L.Modest x) (short : t ≤ 1) :
    L.AsTameAsNoise (noisyCopy L.K' x) := by
  have dimension : √(Fintype.card (L.Dim t)) ≤ √(√L.n) ^ (t + 1) := by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    exacts [by simpa using L.one_le_fourth_root, by simp]
  have length : l2Norm x ≤ √(√L.n) ^ (t + 2) := by
    grw [l2Norm_le_sqrt_card_mul L.ℓ.cast_nonneg modest, dimension, L.ℓ_le_fourth_root, ← pow_succ]
  have copy : L.NearlyTame (0 + (t + 1)) (l2Norm x + √(√L.n) ^ t) (noisyCopy L.K' x) :=
    L.nearlyTame_noisyCopy (by omega) (.pure x) (fun _ => x) id (.pure x) (by simp; positivity)
      fun _ i => (modest i).trans (by crude)
  refine copy.mono (by nlinarith only [L.le_p]) ?_
  calc _ ≤ 2 * √(√L.n) ^ (t + 2) := by linarith [pow_le_pow_right₀ L.one_le_fourth_root (t.le_add_right 2)]
    _ ≤ _ := by gcongr; simp

variable (L) in
/-- The noisy copy of the speaker's old vector, as Lemma 9.4(a) draws it from the noise `G` and the new vector `c`. -/
def oldCopy (A : Matrix (L.Dim (t + 1)) (L.Dim (t + 2)) ℝ) (G : Matrix (L.Dim t) (L.Dim (t + 1)) ℝ) (c : L.Dim t → ℝ) :
    Law (L.Dim (t + 2) → ℝ) :=
  let ω := L.direction c
  (noise L.K _).bind fun g => noisyCopy L.K' (Aᵀ *ᵥ Gᵀ *ᵥ (gain ω • ω) + residual A (ω ⬝ᵥ ω) *ᵥ g)

/-- Let the norm of `G` be as small as it usually is. If the new vector is as tame as noise, then so is the old one. -/
theorem AsTameAsNoise.oldCopy {κ : Law (L.Dim t → ℝ)} (h : L.AsTameAsNoise κ) (ht : t + 2 ≤ L.R + 1)
    {A : Matrix (L.Dim (t + 1)) (L.Dim (t + 2)) ℝ} (hA : A.opNorm ≤ 1 / 2) {G : Matrix (L.Dim t) (L.Dim (t + 1)) ℝ}
    (hG : G.opNorm ≤ L.ν * √(L.n ^ (t + 1) : ℕ)) : L.AsTameAsNoise (κ.bind (L.oldCopy A G)) := by
  -- The vector ω is c / d, and the norm of G is at most d √n.
  obtain ⟨d, pos, hd⟩ : ∃ d > 0, d = L.ν * √(L.n ^ t : ℕ) := ⟨_, by positivity, rfl⟩
  have length (c : L.Dim t → ℝ) : L.direction c ⬝ᵥ L.direction c = (l2Norm c / d) ^ 2 := by
    rw [dotProduct_self_eq_l2Norm_sq, direction, ← hd, l2Norm_real_smul, abs_of_pos (inv_pos.2 pos), inv_mul_eq_div]
  have product : (Aᵀ * Gᵀ).opNorm ≤ 1 / 2 * (d * √L.n) := opNorm_mul_le_of_le (by simpa using hA) <| by
    rwa [opNorm_transpose, hd, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
  -- So, given the length `r` of `c`, the vector α Aᵀ Gᵀ ω is the image of `c` under a matrix of norm at most √n.
  let back (r : ℝ) := (2 / (1 + (r / d) ^ 2) * d⁻¹) • (Aᵀ * Gᵀ)
  have linear (c : L.Dim t → ℝ) : back (l2Norm c) *ᵥ c = (Aᵀ * Gᵀ) *ᵥ (gain (L.direction c) • L.direction c) := by
    rw [gain, length, direction, ← hd, smul_smul, mulVec_smul, smul_mulVec]
  have stretch (r : ℝ) : (back r).opNorm ≤ √L.n := by
    rw [opNorm_real_smul, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 / 1 * d⁻¹ * (1 / 2 * (d * √L.n)) := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by field_simp
  -- That image is never huge, because α ω has length at most 1.
  have bounded (c : L.Dim t → ℝ) : l2Norm (back (l2Norm c) *ᵥ c) ≤ (L.m : ℝ) ^ 4 :=
    calc _ ≤ (Aᵀ * Gᵀ).opNorm := by grw [linear, l2Norm_mulVec_le, l2Norm_gain_smul_le, mul_one]
      _ ≤ G.opNorm := (opNorm_mul_le_right (by rw [opNorm_transpose]; linarith) _).trans (opNorm_transpose G).le
      _ ≤ _ := hG.trans (by crude [L.abs_sqrt_le_m (L.n_pow_le (t := t + 1) (by omega))])
  have old := NearlyTame.step h (by positivity) ht (by omega) stretch
    (fun r => opNorm_residual_le (A := A) (by linarith) ((r / d) ^ 2)) bounded
  simp only [linear, ← length, ← mulVec_mulVec] at old
  exact old.mono (by nlinarith only) (L.old_norm_le t)

end Params

end PlantedClique
