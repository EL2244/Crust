import DualDistance.Interpolation.Zeros

/-!
# Taking a root divides weights by `P`

Step 3 in the proof of Proposition 4.2. Let `P` be a power of `q`, and let `ξ ^ P = 0`. Near each point `(t₀, w₀)` of
the curve there is a point `(t, w)` with `t = t₀ + ξ`, and it is a `P`th root: `t ^ P = t₀` and `w ^ P = w₀`. If `ψ` is
a polynomial in `t` and `w` of weight at most `P c`, then its coefficient of `ξ ^ (P - 1)` is a function of `(t₀, w₀)`
of weight at most `c + r² - 1`.
-/

namespace DualDistance
open Filtration Finset SquareField
variable {F R : Type} {r : ℕ} [Field F] [Fintype F] [SquareField F r] [CommRing R] [Algebra F R]

/-- Iterating `w = w ^ r + t ^ (r + 1)` gives a root of `w₀`, in the form `w₀ + h(t)`. -/
theorem OnCurve.exists_root {𝓕 : Filtration F R} {t w₀ : R} {n : ℕ} {c : ℤ} (h : OnCurve r (t ^ r ^ n) w₀)
    (ht : t ∈ 𝓕 r) (hw : w₀ ∈ 𝓕 c) (hc : (r + 1) * r ^ n ≤ c) : ∃ w ∈ 𝓕 c, OnCurve r t w ∧ w ^ r ^ n = w₀ := by
  induction n generalizing w₀ with
  | zero => exact ⟨w₀, hw, by simpa using h, by simp⟩
  | succ n ih =>
    have root : (w₀ + (t ^ r ^ n) ^ (r + 1)) ^ r = w₀ := by
      rw [SquareField.add_pow F, pow_right_comm _ (r + 1), ← pow_mul t, ← pow_succ, ← h, ← add_assoc,
        add_self F, zero_add]
    have hr : (1 : ℤ) ≤ r := by have := two_le F; omega
    obtain ⟨w, mem, onCurve, pow⟩ := ih (w₀ := w₀ + (t ^ r ^ n) ^ (r + 1))
      (by rw [OnCurve, root, ← add_assoc, add_self F, zero_add])
      (add_mem hw (𝓕.mono (𝓕.pow_mem (𝓕.pow_mem ht _) _) (le_of_eq_of_le (by push_cast; ring) hc)))
      (le_trans (by gcongr <;> simp [hr]) hc)
    exact ⟨w, mem, onCurve, by rw [pow_succ, pow_mul, pow, root]⟩

omit [Fintype F] in
/-- A functional that kills the powers of `ξ` below `s` does not see a translation of `ξ ^ s`. -/
theorem apply_add_pow {coeff : R →ₗ[F] F} {ξ : R} {s : ℕ} (low : ∀ i < s, coeff (ξ ^ i) = 0) (a : F) :
    coeff ((ξ + algebraMap F R a) ^ s) = coeff (ξ ^ s) := by
  rw [add_pow, sum_range_succ, map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_]
  · simp
  · rw [show ξ ^ i * algebraMap F R a ^ (s - i) * (s.choose i : R) = (a ^ (s - i) * s.choose i) • ξ ^ i by
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring, map_smul, low i (mem_range.1 hi), smul_zero]

/-- The first coordinate `t₀ + ξ` of the nearby point, as a function of `(t₀, w₀)`. -/
def Curve.nearby (ξ : R) (p : Curve F r) : R := ξ + algebraMap F R p.t

theorem Curve.nearby_pow {ξ : R} {k : ℕ} (hξ : ξ ^ (r ^ 2) ^ k = 0) (p : Curve F r) :
    p.nearby ξ ^ (r ^ 2) ^ k = algebraMap F R p.t := by
  rw [Curve.nearby, ← pow_mul, add_pow_pow F, pow_mul, hξ, zero_add, ← map_pow, pow_sq_pow]

variable (F) in
/-- The nearby point exists, and taking the top coefficient divides weights by `P`. Any functional that kills the powers
of `ξ` below `P - 1` can serve as that coefficient. -/
theorem Curve.exists_root {ξ : R} {k P : ℕ} (hP : P = (r ^ 2) ^ k) (hξ : ξ ^ P = 0) :
    ∃ w : Curve F r → R, OnCurve r (nearby ξ) w ∧ (∀ p, w p ^ P = algebraMap F R p.w) ∧
      ∀ coeff : R →ₗ[F] F, (∀ s, s + 1 < P → coeff (ξ ^ s) = 0) →
        ∀ c : ℤ, ∀ ψ ∈ weightIn F r (nearby ξ) w (P * c), coeff ∘ ψ ∈ weight F r (c + r ^ 2 - 1) := by
  have pos : 0 < P := by have := two_le F; subst hP; positivity
  have t_pow (p : Curve F r) : p.nearby ξ ^ P = algebraMap F R p.t := by subst hP; exact nearby_pow hξ p
  -- Write `w` as a polynomial in `t` and `w₀`, where `w₀` counts as `w ^ P`.
  let w₀ (p : Curve F r) : R := algebraMap F R p.w
  let 𝓕 := ofPair F (nearby ξ) w₀ r ((r + 1) * P)
  have base : OnCurve r (nearby ξ ^ r ^ (2 * k)) w₀ := funext fun p => by
    simpa [pow_mul r, ← hP, t_pow, w₀] using congrArg (algebraMap F R) p.onCurve
  obtain ⟨w, w_mem, onCurve, w_pow⟩ :=
    base.exists_root (𝓕 := 𝓕) left_mem_ofPair right_mem_ofPair (by simp [hP, pow_mul])
  refine ⟨w, onCurve, fun p => by rw [hP, ← pow_mul]; exact congrFun w_pow p, fun coeff low c => ?_⟩
  change weightIn F r (nearby ξ) w (P * c) ≤ (weight F r (c + r ^ 2 - 1)).comap (coeff.compLeft _)
  refine onCurve.weightIn_le (two_le F) fun i j hj light => ?_
  refine ofPair_le (fun m n light' => ?_) (𝓕.mul_mem (𝓕.pow_mem left_mem_ofPair i) (𝓕.pow_mem w_mem j))
  -- The coefficient sends `t ^ m` to a multiple of `t₀ ^ (m / P)`.
  have divides : coeff.compLeft _ (nearby ξ ^ m * w₀ ^ n) =
      coeff (ξ ^ (m % P)) • (Curve.t ^ (m / P) * Curve.w ^ n : Curve F r → F) := funext fun p => by
    have : p.nearby ξ ^ m * w₀ p ^ n = (p.t ^ (m / P) * p.w ^ n) • p.nearby ξ ^ (m % P) := by
      conv_lhs => rw [← m.div_add_mod P, pow_add, pow_mul, t_pow]
      simp only [Algebra.smul_def, map_mul, map_pow, w₀]
      ring
    refine (congrArg coeff this).trans ?_
    rw [map_smul, nearby, apply_add_pow fun s hs => low s (by have := m.mod_lt pos; omega)]
    exact mul_comm _ _
  rw [Submodule.mem_comap, divides]
  refine Submodule.smul_mem _ _ (monomial_mem_ofPair (le_of_mul_le_mul_left ?_ (Int.natCast_pos.2 pos)))
  calc (P : ℤ) * (r * (m / P : ℕ) + (r + 1) * n) = r * (P * (m / P) : ℕ) + (r + 1) * P * n := by push_cast; ring
    _ ≤ r * m + (r + 1) * P * n := by gcongr; exact m.mul_div_le P
    _ ≤ i * r + j * ((r + 1) * P) := light'
    _ ≤ P * c + (r - 1) * ((r + 1) * P) :=
      add_le_add (by linarith [(by positivity : (0 : ℤ) ≤ (r + 1) * j)]) (by gcongr; omega)
    _ = P * (c + r ^ 2 - 1) := by ring

end DualDistance
