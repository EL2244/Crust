import AdviceCollisions.Mean.Surroundings
import CollisionMemory.Dial.Segment
import CollisionMemory.Levels.Bounds
import CollisionMemory.Model.Cutting

/-!
# What one segment adds (Lemma 6.13, Steps 1 to 4)

This is the only place that uses the bound on the memory. Off the real axis, we bound the matrix element of a segment by a sum over
all `2 ^ S` states in which it can find the memory. On the real axis the segment is an isometry. The memory paper shows that the
segment then adds only the *logarithm* of that sum to the growth rate of the Taylor coefficients, and so `2 ^ S` becomes `S`.

The paper's radius `ρ` is `1 / R` here, and its bound `2 ^ κ` is `exp κ`, with `κ = 2 S ℓ`. For all states with given queries
and space, `SizeBound` bounds the logarithm of the size, and `CoeffBound` bounds the Taylor coefficients.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum CollisionMemory
variable {X Γ Kind L O E : Type} [Fintype X] {S ℓ t d D : ℕ} {R : ℝ}

/-- **Definition 6.11.** Every state with `t` queries and space `S` has size at most `exp κ` on the disk of radius `1 / R`. -/
def Admissible (dial : Dial (X → Γ)) (S ℓ t : ℕ) (R : ℝ) : Prop := ∀ θ : ℂ, ‖θ‖ * R ≤ 1 → dial.SizeBound t S θ (2 * S * ℓ)

/-- The radius `1 / R` suits computations with `d` queries to `M` positions. The last condition is the one that matters: it keeps
the surroundings of a segment below `exp O(S)`. -/
structure Suitable (M S ℓ d : ℕ) (R : ℝ) : Prop where
  one_le_S : 1 ≤ S
  eight_le_ℓ : 8 ≤ ℓ
  M_le : M ≤ 2 ^ ℓ
  one_le_d : 1 ≤ d
  one_le_R : 1 ≤ R
  R_le : R ≤ 2 ^ ℓ
  Δ_le : Δ d ≤ √S * R

/-- Bernstein's inequality is stated for an ellipse. This one lies between the circles of radius `1 / (2 R)` and `1 / R`. -/
theorem norm_of_mem_ellipse (R_pos : 0 < R) {θ : ℂ} (h : θ ∈ ellipse (4 / 5 / R) 2) : 1 / 2 ≤ ‖θ‖ * R ∧ ‖θ‖ * R ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := h
  have upper := norm_add_le z z⁻¹
  have lower := norm_le_add_norm_add z z⁻¹
  rw [norm_inv, hz] at upper lower
  rw [norm_mul, Complex.norm_of_nonneg (by positivity), mul_right_comm, div_mul_cancel₀ _ R_pos.ne', norm_div, Complex.norm_ofNat]
  constructor <;> linarith

theorem slopeRate_le (R_pos : 0 < R) : slopeRate (4 / 5 / R) 2 ≤ 2 * R := by
  rw [slopeRate, div_mul_eq_mul_div, div_div_eq_mul_div, div_le_iff₀ (by linarith [Real.log_two_gt_d9])]
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le R_pos.le]

theorem two_pow_le_exp_natCast (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n :=
  (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le n).trans_eq (Real.exp_one_pow n)

namespace Mixture
variable [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype Kind] [Fintype L] [Fintype O] [Fintype E]
  (p : Mixture Γ Kind) {c : Clusters Γ}

/-- **The sum over the memory** (Step 3). -/
theorem sum_over_memory (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (suitable : Suitable (Fintype.card X) S ℓ d R)
    (memory : Fintype.card L ≤ 2 ^ S) {G' : (X → Γ) → Ket (O × E)} {U : (X → Γ) → Matrix O L ℂ} {G : (X → Γ) → Ket (L × E)}
    (after : QueryState d D G') (before : QueryState d D G) {β θ α : ℂ}
    (segment : ∀ l, (p.dial X c).size (fun g o => U g o l) θ ≤ Real.exp (2 * S * ℓ)) (le_θ : 1 / 2 ≤ ‖θ‖ * R) (θ_le : ‖θ‖ * R ≤ 1)
    (hβ : ‖β‖ = Real.exp (-(7 * ℓ))) (hα : ‖α‖ = Real.exp (-(7 * ℓ))) :
    ‖(p.dial X c).matrixElement G' U G β θ α‖ ≤ Real.exp (6 * S * ℓ) := by
  obtain ⟨hS, hℓ, positions, hd, one_le, R_le, Δ_le⟩ := suitable
  have sizes : √(∑ l, (p.dial X c).size (fun g o => U g o l) θ ^ 2) ≤ Real.exp (S / 2 + 2 * S * ℓ) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    calc _ ≤ ∑ _l : L, Real.exp (2 * S * ℓ) ^ 2 := sum_le_sum fun l _ => pow_le_pow_left₀ (Dial.size_nonneg _ _ _) (segment l) 2
      _ ≤ Real.exp S * Real.exp (2 * S * ℓ) ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast memory) (two_pow_le_exp_natCast S)) (sq_nonneg _)
      _ = _ := by
          simp only [sq, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
  have large : (2 : ℝ) ^ 8 ≤ 2 ^ ℓ := pow_le_pow_right₀ one_le_two hℓ
  have tiny {x : ℝ} (le : x ≤ (2 ^ 8) ^ 5 * (2 ^ ℓ) ^ 2) : Real.exp (-(7 * ℓ)) * x ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos _), ← Nat.cast_ofNat, Real.exp_nat_mul, pow_add _ 5 2]
    have := two_pow_le_exp_natCast ℓ
    exact le.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (large.trans this) 5) (pow_le_pow_left₀ (by positivity) this 2)
      (by positivity) (by positivity))
  have below_θ : Real.exp (-(7 * ℓ)) ≤ ‖θ‖ := le_of_mul_le_mul_right (by
    linarith [tiny (x := 2 * R) (by linarith [le_self_pow₀ (one_le.trans R_le) two_ne_zero])]) (one_pos.trans_le one_le)
  have surroundings := p.productNorm_le rates hd after before (Real.exp_pos _) hβ hα below_θ
    ((le_mul_of_one_le_right (norm_nonneg θ) one_le).trans θ_le)
    (tiny (mul_le_mul (by norm_num) (by exact_mod_cast Nat.pow_le_pow_left positions 2) (sq_nonneg _) (by positivity)))
  have pairs : (Δ d * ‖θ‖) ^ 2 ≤ S := (Real.le_sqrt (mul_nonneg (Δ_nonneg hd) (norm_nonneg θ)) S.cast_nonneg).1 (by
    linarith [mul_le_mul_of_nonneg_right Δ_le (norm_nonneg θ), mul_le_mul_of_nonneg_left θ_le (Real.sqrt_nonneg S)])
  have ne {x : ℂ} (hx : Real.exp (-(7 * ℓ)) ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hx)
  refine (p.norm_matrixElement_le c (ne hβ.ge) (ne below_θ) (ne hα.ge) G' U G).trans
    ((mul_le_mul sizes surroundings (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [pairs, (Nat.one_le_cast.2 hS : (1 : ℝ) ≤ S),
    mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ : (8 : ℝ) ≤ ℓ) S.cast_nonneg]

/-- **One more segment** (Step 4). If `‖G_k‖ ≤ (A + B k) ^ k / k!` after `s` queries, then `t` more queries add only `O(κ R)` to
`A`, and `O(ℓ R)` to `B`. -/
theorem add_segment (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (suitable : Suitable (Fintype.card X) S ℓ d R)
    (admissible : Admissible (p.dial X c) S ℓ t R) {s : ℕ} {A B : ℝ} (le : s + t ≤ d) (past : (p.dial X c).CoeffBound s S A B) :
    (p.dial X c).CoeffBound (s + t) S (A + 20 * S * ℓ * R) (B + 30 * ℓ * R) := by
  have R_pos := one_pos.trans_le suitable.one_le_R
  have rate_pos := slopeRate_pos (b := 4 / 5 / R) (by positivity) le_rfl
  have A_nonneg := past.nonneg
  have B_nonneg := zero_le_one.trans past.one_le
  have ℓ_ge : (8 : ℝ) ≤ ℓ := by exact_mod_cast suitable.eight_le_ℓ
  have κ_ge := ℓ_ge.trans (le_mul_of_one_le_left ℓ.cast_nonneg (Nat.one_le_cast.2 suitable.one_le_S))
  suffices sharp : (p.dial X c).CoeffBound (s + t) S (A + slopeRate (4 / 5 / R) 2 * (6 * S * ℓ + 19))
      (B + slopeRate (4 / 5 / R) 2 * (2 * (7 * ℓ) + 4)) by
    have rate {x y : ℝ} (nonneg : 0 ≤ x) (le : x ≤ y) := mul_le_mul (slopeRate_le R_pos) le nonneg (by positivity)
    exact sharp.mono le_rfl (by linarith [rate (x := 6 * S * ℓ + 19) (y := 10 * S * ℓ) (by positivity) (by linarith)])
      (by linarith [rate (x := 2 * (7 * ℓ) + 4) (y := 15 * ℓ) (by positivity) (by linarith)])
  refine ⟨by positivity, le_add_of_le_of_nonneg past.one_le (by positivity), fun {F} _ G' state => ?_⟩
  -- Cut the computation into its past `G` and its last segment `U`.
  obtain ⟨L, O, E, _, _, _, _, _, _, G, U, memory, before, isometry, restarted, after, same⟩ := state.cut
  have bounded : (p.dial X c).BoundedSegment U G (4 / 5 / R) 2 (6 * S * ℓ) (7 * ℓ) := by
    refine ⟨isometry, by positivity, le_rfl, by norm_num, by positivity, by positivity, fun θ hθ β α hβ hα => ?_⟩
    obtain ⟨le_θ, θ_le⟩ := norm_of_mem_ellipse R_pos hθ
    exact p.sum_over_memory rates suitable memory (after.mono le le_rfl) (before.mono (by omega) le_rfl)
      (fun l => admissible θ θ_le _ _ (restarted l)) le_θ θ_le hβ hα
  have rearranged : (p.dial X c).coeffNorm G' = (p.dial X c).coeffNorm (extend U G) := by
    obtain ⟨_, _, _, G₀, V, V', hV, hV', first, second⟩ := same
    rw [first, second, Dial.coeffNorm_isometry _ hV, Dial.coeffNorm_isometry _ hV']
  obtain ⟨slope, coeff⟩ := past.le before
  rw [rearranged]
  refine ⟨by linarith [bounded.slope_le before.isState after.isState], fun k => ?_⟩
  refine (bounded.coeffNorm_le (x := A + B * k) (by linarith [mul_le_mul_of_nonneg_right past.one_le k.cast_nonneg])
    fun i hi => (coeff i).trans (by gcongr)).trans_eq ?_
  exact congrArg (fun x : ℝ => x ^ k / k.factorial) (by ring)

end Mixture
end AdviceCollisions
