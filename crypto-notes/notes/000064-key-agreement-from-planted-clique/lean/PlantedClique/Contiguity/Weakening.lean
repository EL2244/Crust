import PlantedClique.Contiguity.Fourier
import Shared.Probability.Fourier.Hypercontractivity
import Shared.LinearAlgebra.GrowthTactic

/-!
# A little noise makes a contiguous law faint

Let `θ ≤ 1 / ln n`. By hypercontractivity, on uniform signs `U_θ f` exceeds twice the root mean square of `f` only with
negligible probability. A circuit can recognize this event, so by contiguity it is rare on the planted law too.

The paper bounds the terms of low degree by a calculation for each planted law (Lemma 11.6, and Step 1 of Lemma 14.9),
and uses contiguity for the remainder. This argument serves for all degrees and all laws at once.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Cube Filter

variable {I : Type} [Fintype I]

/-- On uniform signs, a function with much noise applied to it is hardly ever large. This is Markov's inequality for its
`q`-th moment, which hypercontractivity bounds. -/
theorem pr_noiseOp_large_le {f : (I → Bool) → ℝ} {θ q t : ℝ} (hq : 2 ≤ q) (noisy : θ ^ 2 * q ≤ 1) (pos : 0 < t)
    (small : normSq f ≤ (t / 2) ^ 2) : ((unif _).pr fun y => t < |noiseOp θ f y|) ≤ (1 / 2) ^ q := by
  have moment : ((unif _).ex fun y => |noiseOp θ f y| ^ q) ≤ (t / 2) ^ q := by
    have norms := hypercontractivity (ρ := θ) one_le_two le_rfl hq (by linarith [sq_nonneg θ]) f
    simp only [Real.rpow_two, sq_abs, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at norms
    rw [← Real.rpow_inv_le_iff_of_pos (Law.ex_nonneg _ _ fun _ => by positivity) (by positivity) (by linarith)]
    exact norms.trans (Real.sqrt_le_iff.2 ⟨by positivity, small⟩)
  calc _ ≤ (unif _).pr fun y => t ^ q ≤ |noiseOp θ f y| ^ q :=
        Law.pr_mono _ fun y large => Real.rpow_le_rpow pos.le large.le (by linarith)
    _ ≤ (t / 2) ^ q / t ^ q := by grw [Law.pr_ge_le _ (fun _ => by positivity) (by positivity), moment]
    _ = (1 / 2) ^ q := by rw [← Real.div_rpow (by positivity) pos.le, div_right_comm, div_self pos.ne']

/-- If a test is rarely above `t` on uniform signs, then on a contiguous law it is at most about `t` on average. -/
private theorem contiguous_tail : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (c t ε : ℝ) (P : Law (I → Bool))
    (g : (I → Bool) → ℝ), 2 ≤ Z → 0 ≤ c → 0 ≤ t → 1 / Z ≤ ε → Contiguous c (Z ^ K) P → Tossable Z g →
      ((unif _).pr fun y => t < |g y|) ≤ ε → P.ex g ≤ t + c * √(2 * ε) + 2 * ε := by
  obtain ⟨K, excess⟩ := exists_excess
  refine ⟨K + 1, fun I _ Z c t ε P g hZ hc ht precise contiguous test rare => ?_⟩
  -- We apply contiguity to a test `h` that is nearly the excess of `|g|` over `t`.
  obtain ⟨h, small, nonneg, near⟩ := excess _ Z g t hZ test ht
  have below (y) (usual : ¬t < |g y|) : h y ≤ 1 / Z := by
    simpa [not_lt.1 usual] using le_of_abs_le (near y)
  have onNoise : (unif _).ex h ≤ 2 * ε := by
    linarith [(unif _).ex_le_add_pr (by positivity) (fun y => le_of_abs_le (small.bounded y)) below]
  have onPlanted : P.ex h ≤ c * √(2 * ε) + 1 / Z := by
    refine (contiguous h (small.mono (Nat.pow_le_pow_right (by omega) K.le_succ)) nonneg).trans ?_
    gcongr
    exact Nat.le_self_pow K.succ_ne_zero Z
  calc P.ex g ≤ P.ex fun y => h y + (t + 1 / Z) := P.ex_mono fun y => by
        linarith [(abs_le.1 (near y)).1, le_max_left (|g y| - t) 0, le_abs_self (g y)]
    _ = P.ex h + (t + 1 / Z) := by rw [Law.ex_add, Law.ex_const]
    _ ≤ t + c * √(2 * ε) + 2 * ε := by linarith

/-- The absolute value of a test is nearly bounded by another test, whose mean square is not much larger. -/
private theorem exists_majorant : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (f : (I → Bool) → ℝ), 2 ≤ Z →
    Tossable Z f → ∃ a, Tossable (Z ^ K) a ∧ (∀ y, |f y| ≤ a y + 1 / Z) ∧
      normSq a ≤ (3 * (√(normSq f) + 1 / Z) / 2) ^ 2 := by
  obtain ⟨K, excess⟩ := exists_excess
  refine ⟨K, fun I _ Z f hZ test => ?_⟩
  obtain ⟨a, small, -, near⟩ := excess _ Z f 0 hZ test le_rfl
  simp only [sub_zero, max_eq_left (abs_nonneg (f _))] at near
  have hε : (0 : ℝ) ≤ 1 / Z := by positivity
  generalize (1 / Z : ℝ) = ε at *
  refine ⟨a, small, fun y => by linarith [(abs_le.1 (near y)).1], ?_⟩
  calc normSq a ≤ (unif _).ex fun y => 2 * f y ^ 2 + 2 * ε ^ 2 := Law.ex_mono _ fun y => by
        linarith [sq_le_sq' (abs_le.1 (near y)).1 (abs_le.1 (near y)).2, sq_abs (f y), sq_nonneg (a y - 2 * |f y|)]
    _ = 2 * √(normSq f) ^ 2 + 2 * ε ^ 2 := by
        rw [Real.sq_sqrt (normSq_nonneg f), Law.ex_add, Law.ex_const, Law.ex_const_mul, normSq]
    _ ≤ _ := by linarith [mul_nonneg (Real.sqrt_nonneg (normSq f)) hε, sq_nonneg ε, sq_nonneg (√(normSq f))]

/-- The whole argument, at one size `Z` and with the `q`-th moment. -/
private theorem ex_weaken_abs_le : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (c θ q : ℝ) (P : Law (I → Bool))
    (f : (I → Bool) → ℝ), 2 ≤ Z → 0 ≤ c → 2 ≤ q → θ ^ 2 * q ≤ 1 → (1 / 2 : ℝ) ^ q ≤ 1 / Z →
    Contiguous c (Z ^ K) P → Tossable Z f →
      ((weaken θ P).ex fun y => |f y|) ≤ 3 * √(normSq f) + (c * √(2 * (1 / Z)) + 6 * (1 / Z)) := by
  obtain ⟨K₁, majorant⟩ := exists_majorant
  obtain ⟨K₂, tail⟩ := contiguous_tail
  obtain ⟨K, size⟩ : ∃ K, ∀ Z, 2 ≤ Z → (4 * Z ^ K₁ + 2 + Z) ^ K₂ ≤ Z ^ K := by
    apply Exists.intro
    intro Z hZ
    poly_size
  refine ⟨K, fun I _ Z c θ q P f hZ hc hq noisy negligible contiguous test => ?_⟩
  have hθ : |θ| ≤ 1 := (sq_le_one_iff_abs_le_one θ).1 ((le_mul_of_one_le_right (sq_nonneg θ) (by linarith)).trans noisy)
  -- A test `a` stands in for `|f|`. Twice its root mean square is at most `t`.
  obtain ⟨a, small, above, norm⟩ := majorant I Z f hZ test
  set t := 3 * (√(normSq f) + 1 / Z) with threshold
  have pos : 0 < t := by positivity
  -- So `U_θ a` is rarely above `t` on uniform signs, and hence its mean on `P` is at most about `t`.
  have onNoise : ((unif _).pr fun y => t < |noiseOp θ a y|) ≤ 1 / Z :=
    (pr_noiseOp_large_le hq noisy pos norm).trans negligible
  have onPlanted : P.ex (noiseOp θ a) ≤ t + c * √(2 * (1 / Z)) + 2 * (1 / Z) :=
    tail I (4 * Z ^ K₁ + 2 + Z) c t (1 / Z) P _ (by omega) hc pos.le (by gcongr; omega)
      (contiguous.mono le_rfl (by positivity) (size Z hZ)) ((tossable_noiseOp small hθ).mono (by omega)) onNoise
  calc _ ≤ (weaken θ P).ex fun y => a y + 1 / Z := Law.ex_mono _ above
    _ = P.ex (noiseOp θ a) + 1 / Z := by rw [Law.ex_add, Law.ex_const, ex_weaken hθ]
    _ ≤ _ := by linarith

/-- **In place of Lemma 11.6(b).** Whatever the polynomial cost `n ^ c` of contiguity, it drops to a constant when the
signs are weakened by a factor `ln n`. The paper's lemma is about spikes only, weakens them by a factor `n`, and has the
constant 2 where `Faint` has 3. -/
theorem faint_of_contiguous (c C : ℕ) : ∃ C' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (P : Law (I → Bool))
    (θ : ℝ), Contiguous ((n : ℝ) ^ c) (n ^ C') P → |θ| ≤ 1 / Real.log n → Faint (n ^ C) (weaken θ P) := by
  obtain ⟨K, bound⟩ := ex_weaken_abs_le
  -- Take `q = ln² n` and `Z = n ^ d`, with `d` so large that `√Z` outweighs the cost of contiguity.
  obtain ⟨d, large⟩ : ∃ d, 2 * (c + C + 1) ≤ d := ⟨_, le_rfl⟩
  have estimates : ∀ᶠ n : ℕ in atTop, 2 ≤ n ^ d ∧ n ^ C ≤ n ^ d ∧ 0 < Real.log n ∧ 2 ≤ Real.log n ^ 2 ∧
      (1 / 2 : ℝ) ^ Real.log n ^ 2 ≤ 1 / (n ^ d : ℕ) ∧
      (n : ℝ) ^ c * √(2 * (1 / (n ^ d : ℕ))) + 6 * (1 / (n ^ d : ℕ)) ≤ 1 / (n ^ C : ℕ) := by
    have : (2 * (c + C + 1) : ℝ) ≤ d := by exact_mod_cast large
    growth
  refine ⟨d * K, ?_⟩
  filter_upwards [estimates] with n ⟨two, size, log, hq, negligible, errors⟩
  intro I _ P θ contiguous weak f test
  have noisy : θ ^ 2 * Real.log n ^ 2 ≤ 1 := by
    rw [← sq_abs θ, ← mul_pow]
    exact pow_le_one₀ (by positivity) ((le_div_iff₀ log).1 weak)
  rw [pow_mul] at contiguous
  linarith [bound I (n ^ d) _ θ _ P f two (by positivity) hq noisy negligible contiguous (test.mono size)]

end PlantedClique
