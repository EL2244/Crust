import PlantedClique.TensorPca.Security.AliceSign

/-!
# The last line at one node

These are the estimates at one node that Step 2 of Proposition 14.14 needs. The tilt of Bob's reply pulls the last line
`e` toward `ξ`, so that `γ = ⟨e, ξ⟩` is `θ √M β` up to an error of about `√n`. Alice's last number `α` is not much above
`M ^ (-1/4)`. Hence `α γ` is very close to `θ w`, where `w = √M α β`.

The paper bounds every moment of the error. We need only its mean square, because the nodes are independent.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {k n t : ℕ} {s : ℝ}

/-- The product `w = √M α β` of the last numbers. -/
abbrev Core.w (ω : Core n t) : ℝ := √((n : ℝ) ^ (t + 1)) * (ω.α * ω.β)

/-- It is at most 1 on average. -/
theorem meanLE_w [NeZero n] : (core n t s).MeanLE (fun ω => ω.w) 1 :=
  .bind_const (ae_reply.mono fun _ ⟨hd, hF⟩ => .map (talk_product hF hd))

/-- The part of the last line across Bob's direction has a small inner product with any fixed vector `v`. -/
private theorem talk_across [NeZero n] (hn : 2 ≤ n) {F : Wide n t} {d : Vec n t} (hF : F * Fᵀ = 1) (hd : l2Norm d = 1)
    (v : Vec n t) : (talk F d).MeanLE (fun (Us, _) => (Us.line ⬝ᵥ v - d ⬝ᵥ Us.line * d ⬝ᵥ v) ^ 2)
      (2 / (n : ℝ) ^ t * l2Norm v ^ 2) := by
  -- The inner product is at most `2 |v|`, so its mean square exists.
  have crude {e : Vec n t} (he : l2Norm e = 1) : |(e ⬝ᵥ v - d ⬝ᵥ e * d ⬝ᵥ v) ^ 2| ≤ (l2Norm v + l2Norm v) ^ 2 := by
    grw [abs_pow, abs_sub, abs_mul, abs_dotProduct_le e, abs_dotProduct_le d e, abs_dotProduct_le d v]
    simp [he, hd]
  have bounded := Random.MeanLE.of_bounded <|
    (ae_talk hF hd).mono fun _ ⟨_, orthonormal, _⟩ => crude orthonormal.l2Norm_line
  -- Its size comes from the symmetry of the turns.
  have messages : ((sphere _).bind fun c => turns (F *ᵥ c) d) = (talk F d).map Prod.fst := by rw [talk]; flatten; simp
  have symmetry := ex_line_across_sq_le hn hF hd v
  rw [messages, Random.ex_map _, dotProduct_self_eq_l2Norm_sq, mul_div_right_comm] at symmetry
  exact .of_nonneg bounded.integrable (fun _ => sq_nonneg _) symmetry

/-- The number `γ` is `θ √M β`, up to an error of `O(√n)`. -/
theorem Tilts.γ_near [NeZero n] (tilts : Tilts k n) (hn : 2 ≤ n) :
    (oneCore k n).MeanLE (fun ω => (ω.γ - bobGain k n * sqrtM k n * ω.β) ^ 2) (6 * n) := by
  have one := one_le_cast n
  -- The part of the last line along Bob's direction contributes `β` times the tilt.
  have parallel : (oneCore k n).MeanLE (fun ω => (tilt (ω.ξ, ω.d, ω.X) - bobGain k n * sqrtM k n) ^ 2) n :=
    meanLE_core tilts.variance
  -- The part across it meets a vector of squared length `M` in a space of dimension `M / n`.
  have across : (oneCore k n).MeanLE (fun ω => (ω.γ - ω.β * tilt (ω.ξ, ω.d, ω.X)) ^ 2) (2 * n) := by
    simp only [Core.γ, Core.subspaces, Bases.line_cons, adjoint_dotProduct]
    refine ((reply_length.const_mul (c := 2 / (n : ℝ) ^ turnCount k) (by positivity)).bind ?_).mono
      (le_of_eq (by field_simp; ring))
    filter_upwards [ae_reply] with (ξ, d, X) ⟨hd, hF⟩
    exact .map ((talk_across hn hF hd (polar X *ᵥ ξ)).mono (by gcongr; exact l2Norm_polar_mulVec_le X ξ))
  refine (((across.add parallel).const_mul zero_le_two).of_le ?_).mono (le_of_eq (by ring))
  filter_upwards [ae_regular] with ω regular
  rw [abs_sq]
  generalize tilt (ω.ξ, ω.d, ω.X) = x, bobGain k n * sqrtM k n = Q
  linarith [sq_nonneg (ω.γ - ω.β * x - ω.β * (x - Q)),
    mul_le_of_le_one_left (sq_nonneg (x - Q)) ((sq_le_one_iff_abs_le_one _).2 regular.abs_β_le)]

/-- Alice's direction nearly always stays hidden, and then `M ^ (1/4) |α|` is at most `√n`. -/
theorem last_number_small (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    (oneCore k n).MeanLE (fun ω => (threshold (side k n) * ω.α) ^ 2) (n + 1) := by
  filter_upwards [core_hides (turnCount k) (45 * k ^ 2), eventually_neZero] with n rarely_exposed _
  have pos := threshold_pos (side k n)
  have always {ω : Core n (turnCount k)} (regular : ω.Regular) : |(threshold (side k n) * ω.α) ^ 2| ≤ sqrtM k n := by
    rw [abs_sq, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 regular.abs_α_le)
  have usually {ω : Core n (turnCount k)} (hides : Hides ω.subspaces ω.c) : |(threshold (side k n) * ω.α) ^ 2| ≤ n := by
    have small := hides.abs_dotProduct_line_le
    rw [← ω.α_eq, ← threshold_side, le_div_iff₀' pos] at small
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) small 2
  refine ((Random.MeanLE.const n.cast_nonneg).of_rare (rarely_exposed _) (sqrtM_pos k n).le <|
    ae_regular.mono fun ω regular => ⟨always regular, fun hides => usually (not_not.1 hides)⟩).mono ?_
  rw [← sqrtM_eq, mul_one_div_cancel (sqrtM_pos k n).ne']

/-- The factor that one node contributes to the errors of Step 2. Its last term says how close `α γ` is to `θ w`. -/
def nodeSize (k n : ℕ) (ω : Core n (turnCount k)) : ℝ :=
  |threshold (side k n) * ω.α| + (|bobGain k n * ω.w| + threshold (side k n) * |ω.α * ω.γ - bobGain k n * ω.w|)

/-- On average this factor is `O(n)`. -/
theorem meanLE_nodeSize (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, (oneCore k n).MeanLE (nodeSize k n) (6 * n) := by
  filter_upwards [reply_tilts k, last_number_small k, eventually_ge_atTop 2] with n tilts alice hn
  have : NeZero n := ⟨by omega⟩
  have two : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have first : (oneCore k n).MeanLE (fun ω => threshold (side k n) * ω.α) n :=
    .of_sq (alice.mono (by nlinarith only [two])) (by linarith)
  have second : (oneCore k n).MeanLE (fun ω => bobGain k n * ω.w) 1 :=
    (meanLE_w.const_mul tilts.nonneg).mono (by linarith [tilts.high, bobStrength_le_one k n])
  -- The last term is the product of `M ^ (1/4) α` and the error of `γ`, so it is at most the mean of their squares.
  have third : (oneCore k n).MeanLE (fun ω => threshold (side k n) * |ω.α * ω.γ - bobGain k n * ω.w|) (4 * n) := by
    have squares := (alice.add (tilts.γ_near hn)).const_mul one_half_pos.le
    refine (squares.of_le (ae_of_all _ fun ω => ?_)).mono (by linarith)
    have product (x y : ℝ) : |x * y| ≤ 1 / 2 * (x ^ 2 + y ^ 2) := by
      linarith [two_mul_le_add_sq |x| |y|, abs_mul x y, sq_abs x, sq_abs y]
    rw [abs_mul, abs_abs, ← abs_mul, Core.w, sqrt_rows]
    exact le_of_eq_of_le (congrArg abs (by ring)) (product _ _)
  exact (first.abs.add (second.abs.add third)).mono (by linarith)

end PlantedClique.Pca
