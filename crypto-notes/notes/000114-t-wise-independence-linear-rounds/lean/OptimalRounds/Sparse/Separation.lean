import OptimalRounds.Sparse.Separation.Stages
import OptimalRounds.Sparse.SmallNorm

/-!
# Separation distance after `O(t + log m)` rounds (Section 13)

The bound on the norm has a delay of `log m` rounds for every `m` bits of entropy. Here the delay occurs once. After
it, the states are far apart, and we discard the rare keys that bring two of them close again. The stages of
`Separation/` then supply all but a fraction `1 / log m` of the entropy in `O(t + log m)` rounds. For that last fraction
the bound on the norm is fast enough.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Filter Function AESIndependence
open Real (exp)

variable {a b Γ : ℕ}

/-- **Steps 1 to 3.** From any distinct inputs, and backward from any distinct outputs, `O(t + log m)` rounds supply all
but `O(m + t m / log m)` of the entropy. -/
theorem reaches_most_entropy (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) (Δ₀ : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ D in atTop, ∀ κ, ∃ C : ℝ, 0 < C ∧ ForLarge fun m t => ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → σ.graph.MultiscaleSparsity Δ₀ → σ.graph.EdgeExpansion (a ^ 3 * D) κ →
      BothWays σ.round fun R => ∀ x : Tuple _ b t, Injective x →
        ∃ r : ℕ, r ≤ C * (t + Nat.log 2 m) ∧ Reaches R x (θ ^ m) r (C * (m + t * m / Nat.log 2 m)) := by
  obtain ⟨θ, delay, θ_pos, θ_lt, generic⟩ := mostly_generic ha hb hΓ
  obtain ⟨Δ, hΔ, gains⟩ := steps_gain ha hb hΓ Δ₀
  refine ⟨θ, θ_pos, θ_lt, ?_⟩
  filter_upwards [generic, gains] with D generic gains κ
  obtain ⟨γ, γ_pos, h₀, gains⟩ := gains κ
  obtain ⟨C, C_pos, stages⟩ := schedule (B := a * b) (Δ := Δ) (by positivity) γ_pos (by omega) h₀
  refine ⟨C + delay, by positivity,
    ((generic.and gains).and (forLarge_of_eventually (exists_last_stage hΔ h₀))).mono ?_⟩
  rintro m t ⟨⟨generic, gains⟩, last, late, few_stages, far, room⟩ σ sparse multiscale expands
  refine ((generic σ sparse).and (gains σ sparse multiscale expands)).mono fun R ⟨generic, gains⟩ x hx => ?_
  have loss : 0 ≤ θ ^ m := by positivity
  obtain ⟨r, few, reached⟩ := stages (fun r => Reaches R x (θ ^ m) (delay * Nat.log 2 m + r)) m t last late
    (fun _ _ _ => Reaches.mono) ((reaches_start loss).mono (le_of_eq (by rw [σ.graph.card_pos]; push_cast; ring)))
    fun h ge lt r δ before => by
      have le := Nat.pow_le_pow_right (by omega : 0 < Δ) lt.le
      rw [← add_assoc _ r]
      exact before.next (gains h ge ((Nat.mul_le_mul le le).trans room)) generic hx loss (Nat.le_add_right _ _)
  have log_pos : 0 < Nat.log 2 m := (Nat.pow_pos (by omega)).trans_le few_stages
  replace few_stages : (last : ℝ) ^ 2 ≤ Nat.log 2 m := by exact_mod_cast few_stages
  replace far : (Nat.log 2 m : ℝ) ≤ Δ ^ last := by exact_mod_cast far
  refine ⟨_, ?_, reached.mono ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_left few_stages C_pos.le, (by positivity : (0 : ℝ) ≤ delay * t)]
  · gcongr ?_ * (_ + _ / ?_)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- **Theorem 11.2(b)**, for a column graph with the three properties. -/
theorem small_separation (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) (Δ₀ : ℕ) :
    ∀ᶠ D in atTop, ∀ κ, ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧ ForLarge fun m t => ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → σ.graph.MultiscaleSparsity Δ₀ → σ.graph.EdgeExpansion (a ^ 3 * D) κ →
      ∀ r : ℕ, C * (t + Nat.log 2 m) ≤ r → SeparationAtMost (iterated σ.round r) t (θ ^ m) := by
  obtain ⟨μ, μ_pos, μ_lt, halves⟩ := reaches_most_entropy ha hb hΓ Δ₀
  filter_upwards [halves, small_norm ha hb hΓ] with D halves norm κ
  obtain ⟨C, C_pos, halves⟩ := halves κ
  obtain ⟨block, norm⟩ := norm κ
  obtain ⟨w, one_lt, small⟩ := exists_pow_mul_lt_one μ_pos μ_lt one_ne_zero
  rw [pow_one] at small
  obtain ⟨θ, θ_gt, θ_lt⟩ := exists_between (max_lt small one_half_lt_one)
  rw [max_lt_iff] at θ_gt
  have large := (eventually_ge_atTop 2).and <| (eventually_natCast_le_pow one_lt).and <|
    (eventually_mul_pow_le (by positivity) θ_gt.1 (8 * C)).and (eventually_mul_pow_le one_half_pos θ_gt.2 2)
  refine ⟨2 * C + block * (4 * C + 2), θ, one_half_pos.trans θ_gt.2, θ_lt,
    ((halves.and norm).and ((forLarge_le one_lt).and (forLarge_of_eventually large))).mono ?_⟩
  rintro m t ⟨⟨halves, norm⟩, ⟨-, t_le⟩, two_le, m_le, loss_small, rest_small⟩ σ sparse multiscale expands r enough
  refine separationAtMost_iff.2 fun x y hx hy => ?_
  obtain ⟨r₁, few₁, forward⟩ := (halves σ sparse multiscale expands).forward x hx
  obtain ⟨r₂, few₂, backward⟩ := (halves σ sparse multiscale expands).backward y hy
  have log_pos : (0 : ℝ) < Nat.log 2 m := Nat.cast_pos.2 (Nat.log_pos one_lt_two two_le)
  -- Between the halves there is room for `k + 1` blocks of norm `2⁻ᵐ`, and `k` of them supply what is missing.
  obtain ⟨k, le_k, k_le⟩ : ∃ k : ℕ, 4 * C * (1 + t / Nat.log 2 m) ≤ k ∧ k ≤ 4 * C * (1 + t / Nat.log 2 m) + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have room : r₁ + block * Nat.log 2 m * (k + 1) + r₂ ≤ r := by
    have blocks : block * Nat.log 2 m * (k : ℝ) ≤ block * (4 * C * (t + Nat.log 2 m) + Nat.log 2 m) :=
      (mul_le_mul_of_nonneg_left k_le (by positivity)).trans_eq (by field_simp; ring)
    refine (Nat.cast_le (α := ℝ)).1 ?_
    push_cast
    linarith [(by positivity : (0 : ℝ) ≤ block * t)]
  obtain ⟨middle, rfl⟩ : ∃ middle, r = r₁ + middle + r₂ := ⟨r - r₁ - r₂, by omega⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p₀_nonneg) (forward.meet backward
    (shrinksBias_repeat (k := k + 1) (norm σ sparse expands) (by positivity) (by omega)) (by positivity) hx hy)
  have discarded : (r₁ + r₂) * μ ^ m ≤ 4 * C * (w * μ) ^ m := by
    have log_le : (Nat.log 2 m : ℝ) ≤ w ^ m := (Nat.cast_le.2 (Nat.log_le_self 2 m)).trans m_le
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (add_le_add t_le log_le) C_pos.le]
  have supplied : ((1 / 2) ^ m) ^ k * exp (C * (m + t * m / Nat.log 2 m)) ^ 2 ≤ 1 := by
    have half : 1 / 2 ≤ exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    calc _ ≤ (exp (-1 / 2) ^ m) ^ k * exp (C * (m + t * m / Nat.log 2 m)) ^ 2 := by gcongr (?_ ^ _) ^ _ * _
      _ ≤ 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
        push_cast
        linear_combination mul_le_mul_of_nonneg_right le_k (Nat.cast_nonneg (α := ℝ) m) / 2
  rw [pow_succ _ k]
  linarith [mul_le_mul_of_nonneg_right supplied (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)]

end OptimalRounds.Sparse
