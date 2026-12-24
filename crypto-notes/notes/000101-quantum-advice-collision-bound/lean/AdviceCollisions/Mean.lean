import AdviceCollisions.Mean.Circle
import AdviceCollisions.Mean.Expansion
import AdviceCollisions.Mean.Levels
import AdviceCollisions.Mean.Zero

/-!
# Bounding the mean of the amplitude (Sections 3.4 and 6)

Put the rate of collisions on a dial. The mean `Λ_ξ(φ)` of an amplitude is an entire function of the setting `ξ`, and `ξ = 1` is
the real experiment (`Symbols`, `Keeping`). Then:

1. If `φ` needs `k` collisions, this function has a zero of order `k` at `ξ = 0` (`Zero`).
2. If the algorithm has little memory, the function is at most `2 ^ O(k)` on a large circle. The method of the memory paper shows
   this for a second dial, with independent clusters of several sizes. `Λ_ξ` is such a mixture with complex weights, at the setting
   `θ² = ξ / N` (`Extrapolation`, `Circle`).

Schwarz's lemma does the rest. `Marks` carries the result over to the paper's law, which has two kinds of blank.

On the second dial the real experiment is `θ = 0`. Its estimate takes Sections 6.1 to 6.4:

- `MixedMean` and `Dial` define it, and explain the words that come from the memory paper.
- `Expansion` and `Short` bound a short computation, by counting terms.
- `Moments`, `Product`, `LargeClusters` and `Surroundings` bound the product of the states before and after a segment.
- `Segment` uses the bound on the memory, and `Levels` is the induction.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum CollisionMemory
variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [Nonempty V] {M N S T h ℓ k : ℕ}

/-- An amplitude of an algorithm with `T` queries has degree `T`. -/
theorem IsAmplitude.degree {Γ : Type} [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] {D : ℕ} {φ : (X → Γ) → ℂ}
    (amplitude : IsAmplitude T D φ) (a : X → Γ) (occurs : hat φ a ≠ 0) (y : Γ) : (exposed a y).card ≤ T := by
  obtain ⟨E, _, G, u, state, -, eq⟩ := amplitude
  have coefficient : hat φ = fun a => braket u (Surroundings.hatKet G a) := hat_eq fun g => by
    simp only [eq, braket_def, sum_mul, mul_assoc, Surroundings.hatKet]
    rw [sum_comm]
    simp only [← mul_sum, sum_hat_mul]
  exact card_exposed_le state (fun zero => occurs (by simp [coefficient, zero, braket_def])) y

/-- With `K = ⌈(T/S) ^ (1/h)⌉` segments in each level, `h` levels reach `T` queries. -/
theorem Sizes.exists_levels (sizes : Sizes M N S T h ℓ k) (hℓ : 1 ≤ ℓ) :
    ∃ K, 1 ≤ K ∧ T ≤ K ^ h * S ∧ T ≤ Θ S K ℓ h ^ 2 ∧ 6 * 2 ^ 17 * (2 * S * ℓ * Θ S K ℓ h) ^ 2 ≤ W S T h ℓ := by
  have S_pos : (0 : ℝ) < S := Nat.cast_pos.2 sizes.one_le_S
  have ℓ_ge : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
  have ratio : (1 : ℝ) ≤ T / S := (one_le_div S_pos).2 (Nat.cast_le.2 sizes.S_le_T)
  have x_ge : 1 ≤ (T / S : ℝ) ^ (1 / h : ℝ) := Real.one_le_rpow ratio (by positivity)
  have root : ((T / S : ℝ) ^ (1 / h : ℝ)) ^ h * S = T := by
    rw [one_div, Real.rpow_inv_natCast_pow (by linarith) (Nat.pos_iff_ne_zero.1 sizes.one_le_h), div_mul_cancel₀ _ S_pos.ne']
  rw [W]
  generalize (T / S : ℝ) ^ (1 / h : ℝ) = x at root x_ge
  have le_K := Nat.le_ceil x
  have K_le : ⌈x⌉₊ ≤ 2 * x := Nat.ceil_le_two_mul (by linarith)
  generalize ⌈x⌉₊ = K at le_K K_le
  have K_ge := x_ge.trans le_K
  have reaches : (T : ℝ) ≤ K ^ h * S := by rw [← root]; gcongr
  have square : Θ S K ℓ h ^ 2 = (22 * ℓ ^ 2 * K) ^ 2 * ((512 * K * ℓ) ^ h) ^ 2 * S := by
    rw [Θ, mul_right_comm, mul_pow, Real.sq_sqrt S_pos.le, mul_pow]
  refine ⟨K, by exact_mod_cast K_ge, by exact_mod_cast reaches, reaches.trans ?_, ?_⟩
  · calc (K : ℝ) ^ h * S ≤ (1 * 1 ^ 2 * 1) ^ 2 * ((1 * K * 1) ^ h) ^ 2 * S := by
          simpa using mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (n := h) K_ge) two_ne_zero) S_pos.le
      _ ≤ _ := by rw [square]; gcongr <;> norm_num
  · rw [mul_pow _ (Θ S K ℓ h), square]
    calc _ ≤ 1024 ^ 6 / 44 ^ 2 * ((2 * S * ℓ) ^ 2 * ((22 * ℓ ^ 2 * K) ^ 2 * ((512 * (2 * x) * ℓ) ^ h) ^ 2 * S)) := by
          gcongr
          norm_num
      _ = _ := by
          rw [← root, show 512 * (2 * x) * ℓ = 1024 * ℓ * x by ring, mul_pow _ x, pow_add, pow_mul']
          generalize (1024 * ℓ : ℝ) ^ h = loss
          ring

/-- **Lemma 6.16.** There is a radius `ξ₀ ≥ 2¹⁷ k² N / W` such that the mean of an amplitude is at most `(2¹⁷) ^ k` on that circle,
unless the circle is small. The paper has `4 ^ k`, but `W` has room for the larger constant. -/
theorem exists_circle {φ : (X → Symbol V) → ℂ} (sizes : Sizes (Fintype.card X) (Fintype.card V) S T h ℓ k)
    (amplitude : IsAmplitude T (2 ^ S) φ) : ∃ ξ₀ > 0, 2 ^ 17 / ξ₀ ≤ W S T h ℓ / (k ^ 2 * Fintype.card V) ∧
      (30 ≤ ξ₀ → ∀ ξ, ‖ξ‖ = ξ₀ → ‖dialMean (symbols V) ξ φ‖ ≤ (2 ^ 17) ^ k) := by
  obtain ⟨M_ge, N_ge, hS, S_le, hh, log_le, hk, k_le⟩ := id sizes
  have below {m n : ℕ} (hm : m ≤ Fintype.card X) (hn : n ≤ Fintype.card V) : 8 * m * n * 1 ≤ 2 ^ ℓ :=
    le_trans (by gcongr; omega) log_le
  have hℓ : 8 ≤ ℓ := (Nat.pow_le_pow_iff_right one_lt_two).1 (below M_ge N_ge)
  obtain ⟨K, hK, reaches, T_le, le_W⟩ := sizes.exists_levels (by omega)
  have N_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have S_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have ℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
  have k_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have Θ_pos : 0 < Θ S K ℓ h := by have : (0 : ℝ) < K := Nat.cast_pos.2 hK; unfold Θ; positivity
  -- The radius for `θ`.
  obtain ⟨ρ, ρ_pos, hρ⟩ : ∃ ρ > 0, 2 * S * ℓ * (ρ * Θ S K ℓ h) = k := ⟨k / (2 * S * ℓ * Θ S K ℓ h), by positivity, by field_simp⟩
  have inside : ρ * Θ S K ℓ h ≤ 1 :=
    le_of_mul_le_mul_left (a := (2 * S * ℓ : ℝ)) (by rw [hρ, mul_one]; exact_mod_cast k_le) (by positivity)
  have inside_sq : ρ ^ 2 * Θ S K ℓ h ^ 2 ≤ 1 := mul_pow ρ _ 2 ▸ pow_le_one₀ (by positivity) inside
  refine ⟨Fintype.card V * ρ ^ 2 / 6, by positivity, ?_, fun large ξ on => ?_⟩
  · refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right le_W (mul_nonneg (sq_nonneg _) N_pos.le))
    rw [← hρ]
    field_simp
  have setting : ‖ξ‖ / Fintype.card V = ρ ^ 2 / 6 := by rw [on]; field_simp
  have small : Θ S K ℓ h ≤ 2 ^ ℓ := by
    have N_le : (8 * 2 * Fintype.card V * 1 : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast below M_ge le_rfl
    have N_ge : (16 : ℝ) ≤ Fintype.card V := by exact_mod_cast N_ge
    linarith [mul_le_mul_of_nonneg_right large (sq_nonneg (Θ S K ℓ h)), mul_le_mul_of_nonneg_left inside_sq N_pos.le,
      sq_nonneg (Θ S K ℓ h - 1)]
  -- The memory estimate, for real weights.
  have bounded : BoundedOnMixtures (symbols V) φ (6 * (‖ξ‖ / Fintype.card V)) ((2 ^ 17) ^ k) := by
    intro Kind _ p s radius
    obtain ⟨θ, rfl⟩ : ∃ θ, θ ^ 2 = s := IsAlgClosed.exists_pow_nat_eq s two_pos
    obtain rfl : ‖θ‖ = ρ := (sq_eq_sq₀ (norm_nonneg θ) ρ_pos.le).1 (by rw [← norm_pow]; linarith)
    refine (norm_mixedMean_le (fun y => (rate_symbols_le y).trans_eq ?_) p hS hK hℓ hh (le_of_eq_of_le ?_ (below le_rfl le_rfl))
      small (amplitude.mono reaches le_rfl) inside).trans ?_
    · rw [Fintype.card_fin, Nat.cast_add, ← two_mul, ← div_div, div_self two_ne_zero]
    · rw [Fintype.card_fin]
      ring
    calc _ ≤ Real.exp ((17 * k : ℕ) * (1 / 2)) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ ≤ _ := by
        rw [Real.exp_nat_mul, ← pow_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le
          ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)) _
  refine bounded.norm_dialMean_le N_pos rate_symbols_le amplitude.degree (on ▸ large) ?_
  rw [setting]
  linarith [mul_le_mul_of_nonneg_left T_le (sq_nonneg ρ)]

/-- Uniform symbols show independent positions, each blank with probability `1/2`. -/
theorem mean_eq_dialMean [DecidableEq V] (φ : (X → Option V) → ℂ) :
    ∑ f, ((blankWith V (1 / 2)).iid X).mass f * φ f = dialMean (symbols V) 1 fun g => φ fun j => shown (g j) := by
  have real (ψ : (X → Option V) → ℝ) : ∑ f, ((blankWith V (1 / 2)).iid X).mass f * ψ f =
      (∑ g : X → Symbol V, ψ fun j => shown (g j)) / Fintype.card (X → Symbol V) := by
    rw [← ex_unif, ← Law.ex_eq_sum_mass, ← law_shown, Law.iid, ← law_pi_eq_pi fun _ : X => shown (V := V), ex_law]
  rw [dialMean_one, ← Complex.ofReal_natCast]
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.div_ofReal_re] using real fun f => (φ f).re
  · simpa only [Complex.im_sum, Complex.im_ofReal_mul, Complex.div_ofReal_im] using real fun f => (φ f).im

variable [DecidableEq V] {φ : (X → Option V) → ℂ}

/-- **Proposition 5.2.** An amplitude of an algorithm with little memory, which vanishes unless the input has `k` collisions, has
a small mean. -/
theorem norm_mean_le (sizes : Sizes (Fintype.card X) (Fintype.card V) S T h ℓ k) (amplitude : IsAmplitude T (2 ^ S) φ)
    (needs : ∀ f, collisionNumber f < k → φ f = 0) :
    ‖∑ f, ((blankWith V (1 / 2)).iid X).mass f * φ f‖ ≤ (W S T h ℓ / (k ^ 2 * Fintype.card V)) ^ k := by
  obtain ⟨ξ₀, pos, radius, circle⟩ := exists_circle sizes (amplitude.substitute id fun _ => shown (V := V))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) radius k)
  rcases le_total 30 ξ₀ with large | small
  · rw [mean_eq_dialMean, div_pow]
    exact norm_at_one_le (differentiable_dialMean _ _) (isBigO_dialMean needs) (by linarith) (circle large)
  -- If the circle is small, the claim is trivial.
  calc _ ≤ ∑ f, ((blankWith V (1 / 2)).iid X).mass f := norm_sum_le_of_le _ fun f _ => by
        rw [norm_mul, Complex.norm_of_nonneg (Law.mass_nonneg _ f)]
        exact mul_le_of_le_one_right (Law.mass_nonneg _ f) (amplitude.norm_le_one f)
    _ = 1 := Law.sum_mass _
    _ ≤ _ := one_le_pow₀ ((one_le_div pos).2 (by linarith))

/-- The form in which the reduction uses it. -/
theorem ex_re_le (sizes : Sizes (Fintype.card X) (Fintype.card V) S T h ℓ k) (amplitude : IsAmplitude T (2 ^ S) φ)
    (needs : ∀ f, collisionNumber f < k → φ f = 0) :
    (((blankWith V (1 / 2)).iid X).ex fun f => (φ f).re) ≤ (W S T h ℓ / (k ^ 2 * Fintype.card V)) ^ k := by
  refine le_of_eq_of_le ?_ ((Complex.re_le_norm _).trans (norm_mean_le sizes amplitude needs))
  simp only [Law.ex_eq_sum_mass, Complex.re_sum, Complex.re_ofReal_mul]

end AdviceCollisions
