import RingLPN.Detector.Fingerprints
import RingLPN.Noise.Poincare

/-! # The moments of a score (Proposition 5.5) -/

noncomputable section
namespace RingLPN.Detector
open Complexity Finset

variable {n ℓ : ℕ} [NeZero n] {d : Detector n ℓ} {k : ℕ}

theorem Valid.abs_score_le (h : d.Valid) (k : ℕ) (j : ZMod n) (x : Errors n ℓ) : |d.score k j x| ≤ 1 :=
  Law.abs_ex_le_const _ fun y => by
    rw [abs_mul, abs_of_nonneg (h.F_nonneg ..)]
    exact mul_le_one₀ (h.F_le_one ..) (abs_nonneg _) (h.abs_fingerprint_le ..)

/-- Equation (5.5). -/
theorem Δ_score (d : Detector n ℓ) (k : ℕ) (j j' : ZMod n) (x : Errors n ℓ) : d.Δ j' (d.score k j) x =
    (errors n ℓ (k * d.μ)).ex fun y => d.fingerprint (k + 1) j' (x + y) * d.fingerprint k j y := by
  simp only [show d.fingerprint (k + 1) j' = d.Δ j' (d.F (k + 1)) from rfl, Δ, score, sub_mul, Law.ex_sub,
    Law.ex_comm (unif (ZMod n)), Law.ex_mul_const, add_right_comm x (errorAt d.i _)]

variable [Fact n.Prime]

/-- Equation (5.3). -/
theorem Valid.score_move (h : d.Valid) (π : Affine n) (j : ZMod n) (x : Errors n ℓ) :
    d.score k j (move d.i π x) = d.score k (π.apply j) x := by
  rw [score, ← ex_errors_move d.i π]
  simp only [← move_add, h.F_move _ π, h.fingerprint_move, score]

/-- Equation (5.6): the `n` scores sum to zero, so each has mean zero under any law that is invariant under rotations. -/
theorem Valid.ex_score_eq_zero (h : d.Valid) {ψ : Law (Errors n ℓ)}
    (invariant : ∀ β g, (ψ.ex fun x => g (move d.i (.shift β) x)) = ψ.ex g) (j : ZMod n) : ψ.ex (d.score k j) = 0 := by
  have alike (j' : ZMod n) : ψ.ex (d.score k j) = ψ.ex fun x => d.score k j' x := by
    simp only [← invariant (j' - j) (d.score k j), h.score_move, Affine.apply_shift, add_sub_cancel]
  rw [← (unif (ZMod n)).ex_const (ψ.ex _), Law.ex_congr _ alike]
  simp only [score, Law.ex_comm (unif (ZMod n)), Law.ex_const_mul, ex_fingerprint, mul_zero, Law.ex_const]

theorem Valid.ex_next_fingerprint_sq (h : d.Valid) (j : ZMod n) :
    ((errors n ℓ d.μ).ex fun e => (errors n ℓ (k * d.μ)).ex fun y => d.fingerprint (k + 1) j (e + y) ^ 2) = d.V (k + 1) := by
  rw [← h.ex_fingerprint_sq (k + 1) j, ex_errors_succ h.μ_nonneg]

/-- **Proposition 5.5(a).** The mean score of a flipped position is the squared length of its fingerprint. -/
theorem Valid.mean_score (h : d.Valid) (hk : k < d.K) (j : ZMod n) :
    ((errors n ℓ d.μ).ex fun e => d.score k j (e + errorAt d.i j)) = d.V k := by
  have first : (errors n ℓ d.μ).ex (d.Δ j (d.score k j)) = d.V k := by
    rw [funext (d.Δ_score k j j), Law.ex_comm]
    simp only [Law.ex_mul_const, h.martingale hk, ← sq, h.ex_fingerprint_sq]
  have second : ((errors n ℓ d.μ).bind fun e => law fun j' => e + errorAt d.i j').ex (d.score k j) = 0 := by
    refine h.ex_score_eq_zero (fun β g => ?_) j
    simp only [Law.ex_bind, ex_law]
    rw [← ex_errors_move d.i (.shift β) fun e => (unif (ZMod n)).ex fun j' => g (e + errorAt d.i j')]
    simp only [move_add_errorAt]
    exact Law.ex_congr _ fun e => ((Affine.shift β).ex_apply _).symm
  rw [← first, ← sub_zero (Law.ex _ fun e => d.score k j _), ← second]
  exact (Law.ex_sub ..).symm

/-- The Poincaré inequality, for a score. -/
theorem Valid.score_poincare (h : d.Valid) (j : ZMod n) : ((errors n ℓ d.μ).ex fun e => d.score k j e ^ 2) ≤
    d.μ * (errors n ℓ d.μ).ex fun e => (unif (ZMod n)).ex fun j' => d.Δ j' (d.score k j) e ^ 2 := by
  rw [Law.ex_pi_update _ d.i, Law.ex_pi_update _ d.i fun e => (unif (ZMod n)).ex _, ← Law.ex_const_mul]
  simp only [Δ, update_add_errorAt]
  refine Law.ex_mono _ fun x => poincare h.μ_nonneg (g := fun a => d.score k j (Function.update x d.i a)) fun t => ?_
  refine h.ex_score_eq_zero (ψ := (monomials n t).map (Function.update x d.i)) (fun β g => ?_) j
  simp only [Law.ex_map, move_shift_update]
  exact ex_monomials_rotate t (-β) fun a => g (Function.update x d.i a)

/-- **Proposition 5.5(b).** False alarms are rare. -/
theorem Valid.false_alarms (h : d.Valid) (hk : k < d.K) (j : ZMod n) :
    ((errors n ℓ d.μ).ex fun e => d.score k j e ^ 2) ≤ d.μ / (n - 1) * (d.V k * d.V (k + 1)) :=
  calc ((errors n ℓ d.μ).ex fun e => d.score k j e ^ 2)
    -- all positions are alike
    _ = (unif (ZMod n)).ex fun j => (errors n ℓ d.μ).ex fun e => d.score k j e ^ 2 := by
      refine (Law.ex_const (unif (ZMod n)) _).symm.trans (Law.ex_congr _ fun j' => ?_)
      rw [← ex_errors_move d.i (.shift (j' - j))]
      simp only [h.score_move, Affine.apply_shift, add_sub_cancel]
    -- move one error at a time
    _ ≤ d.μ * (errors n ℓ d.μ).ex fun e => (unif (ZMod n)).ex fun j' =>
        (unif (ZMod n)).ex fun j => d.Δ j' (d.score k j) e ^ 2 := by
      refine (Law.ex_mono _ h.score_poincare).trans_eq ?_
      rw [Law.ex_const_mul, Law.ex_comm]
      exact congrArg _ (Law.ex_congr _ fun e => Law.ex_comm ..)
    -- its effect resembles only a few fingerprints
    _ ≤ d.μ * (errors n ℓ d.μ).ex fun e => (unif (ZMod n)).ex fun j' =>
        d.V k / (n - 1) * (errors n ℓ (k * d.μ)).ex fun y => d.fingerprint (k + 1) j' (e + y) ^ 2 := by
      simp only [Δ_score]
      exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun e => Law.ex_mono _ fun j' => h.bessel k _) h.μ_nonneg
    _ = d.μ / (n - 1) * (d.V k * d.V (k + 1)) := by
      rw [Law.ex_comm]
      simp only [Law.ex_const_mul, h.ex_next_fingerprint_sq, Law.ex_const]
      ring

/-- If the next part adds little to the fingerprints, then for most errors a flip adds nearly `V k` to its own score. -/
theorem Valid.ex_Δ_score_sq_le (h : d.Valid) (hk : k < d.K) (j : ZMod n) :
    ((errors n ℓ d.μ).ex fun e => (d.Δ j (d.score k j) e - d.V k) ^ 2) ≤ (d.V (k + 1) - d.V k) * d.V k := by
  have increment : ((errors n ℓ d.μ).ex fun e => (errors n ℓ (k * d.μ)).ex fun y =>
      (d.fingerprint (k + 1) j (e + y) - d.fingerprint k j y) ^ 2) = d.V (k + 1) - d.V k := by
    rw [← h.ex_next_fingerprint_sq j, ← h.ex_fingerprint_sq k j, Law.ex_comm, Law.ex_comm (errors n ℓ d.μ), ← Law.ex_sub]
    exact Law.ex_congr _ fun y => h.martingale hk j y ▸ Law.variance_eq ..
  rw [← increment, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun e => ?_
  rw [Δ_score, ← h.ex_fingerprint_sq k j, ← Law.ex_sub]
  exact le_of_eq_of_le (congrArg (· ^ 2) (Law.ex_congr _ fun y => by ring)) (Law.ex_mul_sq_le ..)

/-- **Proposition 5.5(c).** The score of a flipped position is concentrated if `V (k + 1)` is close to `V k`. -/
theorem Valid.variance_score (h : d.Valid) (hk : k < d.K) (j : ZMod n) :
    ((errors n ℓ d.μ).ex fun e => (d.score k j (e + errorAt d.i j) - d.V k) ^ 2) ≤
      2 * d.V k * (d.V (k + 1) - d.V k) + 6 * (d.μ / (n - 1) * (d.V k * d.V (k + 1))) + 2 * Real.exp (-(d.μ / 3)) := by
  have split (e : Errors n ℓ) : (d.score k j (e + errorAt d.i j) - d.V k) ^ 2 ≤ 2 * (d.Δ j (d.score k j) e - d.V k) ^ 2 +
      2 * (unif (ZMod n)).ex fun j' => d.score k j (e + errorAt d.i j') ^ 2 := by
    have jensen := (unif (ZMod n)).ex_sq_le fun j' => d.score k j (e + errorAt d.i j')
    rw [Δ]
    generalize (unif (ZMod n)).ex (fun j' => d.score k j (e + errorAt d.i j')) = mean at jensen
    nlinarith [sq_nonneg (d.score k j (e + errorAt d.i j) - d.V k - 2 * mean)]
  have elsewhere : ((errors n ℓ d.μ).ex fun e => (unif (ZMod n)).ex fun j' => d.score k j (e + errorAt d.i j') ^ 2) ≤
      3 * ((errors n ℓ d.μ).ex fun e => d.score k j e ^ 2) + Real.exp (-(d.μ / 3)) := by
    rw [Law.ex_pi_update _ d.i, Law.ex_pi_update _ d.i fun e => d.score k j e ^ 2, ← Law.ex_const_mul,
      ← (errors n ℓ d.μ).ex_const (Real.exp _), ← Law.ex_add]
    simp only [update_add_errorAt]
    exact Law.ex_mono _ fun x => ex_add_monomial_le h.one_le (g := fun a => d.score k j (Function.update x d.i a) ^ 2)
      (fun _ => sq_nonneg _) fun _ => (sq_le_one_iff_abs_le_one _).2 (h.abs_score_le ..)
  refine (Law.ex_mono _ split).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
  linarith [h.ex_Δ_score_sq_le hk j, h.false_alarms hk j]

end RingLPN.Detector
