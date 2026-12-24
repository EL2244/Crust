import OptimalRounds.General.Queries
import OptimalRounds.General.Relabel
import OptimalRounds.Sparse.RandomGraph.Expansion
import OptimalRounds.Sparse.RandomGraph.Sparsity
import OptimalRounds.Sparse.Separation
import OptimalRounds.Statements
import Shared.LinearAlgebra.Logb

/-!
# The sparse cipher (Theorem 11.2)

The proof has three parts.

* `Sparse/RandomGraph/`: for most word permutations, the column graph is locally sparse and expands.
* `Sparse/SmallNorm.lean`: for such a graph, `O(log m)` rounds have norm `2⁻ᵐ`.
* `Sparse/Separation.lean`: and `O(t + log m)` rounds have an exponentially small separation distance.

This file puts them together, and absorbs all their constants into one.
-/

noncomputable section
namespace OptimalRounds
open Equiv Filter AESIndependence Sparse
open Real (logb)

namespace Sparse

variable {a b : ℕ}

/-- The theorem, with a separate constant for each purpose. -/
theorem most_permutations_mix (ha : 4 ≤ a) (hb : 3 ≤ b) :
    ∃ (exceptions rounds w θ : ℝ) (block : ℕ), 1 < w ∧ 0 < θ ∧ θ < 1 ∧ ∀ᶠ m : ℕ in atTop,
      ForAllBut (exceptions / m) fun ϖ : Perm (Fin m × Fin a) =>
        ∀ (S : Perm (Word b)) M, Generation S → (∀ c, IsMDS (M c)) → ∀ t : ℕ, 0 < t → t ≤ w ^ m →
          ShrinksBias (sparseCipher S M ϖ (block * Nat.log 2 m)) t ((1 / 2) ^ m) ∧
          ∀ r : ℕ, rounds * (t + Nat.log 2 m) ≤ r → SeparationAtMost (sparseCipher S M ϖ r) t (θ ^ m) := by
  have a_pos : 0 < a := by omega
  obtain ⟨Γ, hΓ, C₁, sparse⟩ := random_localSparsity a_pos
  obtain ⟨Δ₀, -, multiscale⟩ := random_multiscaleSparsity a_pos
  obtain ⟨D, D_pos, norm, separation⟩ :=
    ((eventually_gt_atTop 0).and ((small_norm ha hb hΓ).and (small_separation ha hb hΓ Δ₀))).exists
  obtain ⟨κ, -, C₂, expands⟩ := random_edgeExpansion ha (D := a ^ 3 * D) (by positivity)
  obtain ⟨block, norm⟩ := norm κ
  obtain ⟨rounds, θ, θ_pos, θ_lt, separation⟩ := separation κ
  obtain ⟨w, one_lt, both⟩ := norm.and separation
  refine ⟨C₁ + (2 + C₂), rounds, w, θ, block, one_lt, θ_pos, θ_lt, ?_⟩
  filter_upwards [both, eventually_gt_atTop 0] with m both m_pos
  refine (ForAllBut.and (sparse m m_pos) (ForAllBut.and (multiscale m m_pos) (expands m m_pos))).mono
    (by rw [add_div, add_div]) fun ϖ ⟨sparse, multiscale, expands⟩ S M hS hM t t_pos ht => ?_
  let σ : Design m a b := ⟨S, M, ϖ, hS, hM⟩
  let byPosition : (Fin m → Fin a → Word b) ≃+ State (Fin m × Fin a) b := ⟨(Equiv.curry _ _ _).symm, fun _ _ => rfl⟩
  obtain ⟨norm, separation⟩ := both t t_pos ht
  exact ⟨shrinksBias_relabel (R' := σ.round) byPosition (fun _ => rfl) (norm σ sparse expands), fun r enough =>
    separation_relabel (R' := σ.round) byPosition (fun _ => rfl) (separation σ sparse multiscale expands r enough)⟩

theorem eventually_two_rpow_le (a : ℕ) {w : ℝ} (hw : 1 < w) : ∀ᶠ C : ℝ in atTop, ∀ m : ℕ, 2 ^ (m * a / C) ≤ w ^ m := by
  have log_pos := Real.logb_pos one_lt_two hw
  filter_upwards [eventually_ge_atTop (a / logb 2 w), eventually_gt_atTop 0] with C large pos m
  rw [← Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.logb_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_comm₀ log_pos pos).1 large) (Nat.cast_nonneg m)

theorem half_pow_pow (m j : ℕ) : ((1 / 2 : ℝ) ^ m) ^ j = 2 ^ (-(m * j) : ℝ) := by
  rw [Real.rpow_neg zero_le_two, ← Nat.cast_mul, Real.rpow_natCast, ← pow_mul, one_div, inv_pow]

theorem card_block (m a b : ℕ) : Fintype.card (Fin m → Fin a → Word b) = 2 ^ (m * a * b) :=
  (Fintype.card_congr (Equiv.curry _ _ _).symm).trans (card_state m a b)

end Sparse

/-- **Theorem 11.2.** -/
theorem sparse_rounds : SparseRounds := by
  intro a b ha hb
  obtain ⟨exceptions, rounds, w, θ, block, one_lt, θ_pos, θ_lt, most⟩ := most_permutations_mix ha hb
  obtain ⟨m₀, most⟩ := eventually_atTop.1 most
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (m₀ * a : ℝ), eventually_ge_atTop (exceptions * a),
    eventually_ge_atTop rounds, eventually_ge_atTop (block * a : ℝ), eventually_ge_atTop (block * (a * b + 1) : ℝ),
    eventually_two_rpow_le a one_lt, eventually_two_rpow_le a one_lt_two,
    eventually_two_rpow_le a ((one_lt_inv₀ θ_pos).2 θ_lt)]
    with C C_pos C_small C_exceptions C_rounds C_norm C_pointwise range_w range_two error
  refine ⟨C_pos, fun m m_pos => ?_⟩
  have a_pos : 0 < a := by omega
  have b_pos : 0 < b := by omega
  obtain small | large := le_total m m₀
  · exact forAllBut_of_one_le ((one_le_div (by positivity)).2 (le_trans (by gcongr) C_small))
  refine (most m large).mono ?_ fun ϖ good S M hS hM t r two_le ht => ?_
  · rw [← mul_div_mul_right exceptions m (Nat.cast_ne_zero.2 a_pos.ne')]
    gcongr
  obtain ⟨norm, separation⟩ := good S M hS hM t (by omega) (ht.trans (range_w m))
  have log_le : Nat.log 2 m ≤ logb 2 (m * a) := (Real.natLog_two_le_logb m).trans
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right m a_pos))
  have repeated {j : ℕ} {c : ℝ} (few : block * j ≤ c) (enough : c * logb 2 (m * a) ≤ r) :
      ShrinksBias (sparseCipher S M ϖ r) t (2 ^ (-(m * j) : ℝ)) := by
    refine half_pow_pow m j ▸ shrinksBias_repeat norm (by positivity) ?_
    rw [mul_right_comm]
    exact_mod_cast (mul_le_mul few log_le (by positivity) (le_trans (by positivity) few)).trans enough
  refine ⟨repeated C_norm, fun s s_pos enough => ?_, fun enough => ?_⟩
  · -- Repeat the block until the norm is below `2 ^ (-(n t + s))`.
    have one_le : 1 ≤ t + s / (m * a * b) := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) (by positivity)
    refine pointwise_of_norm_iterated (card_block m a b) (by omega)
      (repeated (j := ⌈a * b * (t + s / (m * a * b))⌉₊) ?_ enough) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right C_pointwise (by positivity))
      rw [mul_assoc (block : ℝ)]
      exact mul_le_mul_of_nonneg_left ((Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)) (by positivity)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m))
      rw [show m * (a * b * (t + s / (m * a * b))) = m * a * b * t + s by field_simp]
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ m * a * b)]
  · have close : SeparationAtMost (sparseCipher S M ϖ r) t (2 ^ (-(m * a) / C)) := by
      refine (separation r (le_trans (by gcongr) enough)).mono ?_
      rw [neg_div, Real.rpow_neg zero_le_two, le_inv_comm₀ (by positivity) (by positivity), ← inv_pow]
      exact error m
    refine ⟨close, close.resistsQueries (isRandomPerm_withRandomKeys _ _) ?_⟩
    rw [card_block, ← card_state]
    exact le_trans (by exact_mod_cast ht.trans (range_two m)) (two_pow_le_card_state a_pos b_pos m)

end OptimalRounds
