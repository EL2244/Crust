import LovaszSchrijver.Safe.PseudoDensity

/-!
# A relative error does not disturb the pseudo-expectation (Lemmas 5.5 and 5.6)

Suppose that a function agrees with a conical junta, up to a small relative error, on a set of good points. Multiply it
by a correction `w` that is close to 1, vanishes at the other points, and gives the unsafe terms pseudo-expectation zero
despite the error. Then it has nearly the pseudo-expectation of the junta.

For the squares, we have to compare three functions. We bound one of them by a single junta, the geometric mean of the
other two.
-/

noncomputable section

namespace LSLowerBound
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D k l : ℕ} {N : ℝ} {f w J J' : (ι → Bool) → ℝ}

/-- The geometric mean of two conical juntas is at most a conical junta `G`, for which the inequality of arithmetic and
geometric means holds piece by piece. -/
theorem ConicalJunta.exists_geometricMean (hJ : ConicalJunta k J) (hJ' : ConicalJunta k J') :
    ∃ G, ConicalJunta (2 * k) G ∧ (∀ σ, J σ * J' σ ≤ G σ ^ 2) ∧ ∀ α β : ℝ,
      ConicalJunta (2 * k) fun σ => #(narrow ι k) * (α ^ 2 * J σ + β ^ 2 * J' σ) - 2 * α * β * G σ := by
  obtain ⟨p, pd, p0, hp⟩ := hJ.exists_pieces
  obtain ⟨q, qd, q0, hq⟩ := hJ'.exists_pieces
  have pairs (op : ℝ → ℝ → ℝ) (nonneg : ∀ a b, 0 ≤ op a b) :
      ConicalJunta (2 * k) fun σ => ∑ U ∈ narrow ι k, ∑ U' ∈ narrow ι k, op (p U σ) (q U' σ) :=
    .sum _ fun U hU => .sum _ fun U' hU' => .piece (U ∪ U')
      ((card_union_le U U').trans (by rw [mem_narrow] at hU hU'; omega)) (dependsOn_union (pd U) (qd U') op)
      fun _ => nonneg ..
  refine ⟨_, pairs (√· * √·) fun _ _ => by positivity, fun σ => ?_, fun α β => ?_⟩
  · have root (a : Finset ι → ℝ) (a0 : ∀ U, 0 ≤ a U) : ∑ U ∈ narrow ι k, a U ≤ (∑ U ∈ narrow ι k, √(a U)) ^ 2 := by
      simpa only [Real.sq_sqrt (a0 _)] using sum_sq_le_sq_sum_of_nonneg (s := narrow ι k) fun U _ => Real.sqrt_nonneg (a U)
    rw [← sum_mul_sum, mul_pow]
    exact mul_le_mul (hp σ ▸ root _ (p0 · σ)) (hq σ ▸ root _ (q0 · σ)) (hJ'.nonneg σ) (sq_nonneg _)
  · convert pairs (fun a b => (α * √a - β * √b) ^ 2) fun _ _ => sq_nonneg _ using 2 with σ
    have square (U U') : (α * √(p U σ) - β * √(q U' σ)) ^ 2 =
        α ^ 2 * p U σ + β ^ 2 * q U' σ - 2 * α * β * (√(p U σ) * √(q U' σ)) := by
      linear_combination α ^ 2 * Real.sq_sqrt (p0 U σ) + β ^ 2 * Real.sq_sqrt (q0 U' σ)
    simp only [square, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hp, hq]
    ring

/-- The function `w` is close to 1, vanishes outside the good points, and keeps the unsafe terms level. -/
structure PseudoDensity.IsCorrection (P : PseudoDensity ι D N) (l : ℕ) (good : Set (ι → Bool)) (w : (ι → Bool) → ℝ) :
    Prop where
  degree : l ≤ D
  width : 2 ^ l ≤ N
  large : 100 ≤ N
  near_one : ((unif (ι → Bool)).ex fun σ => |w σ - 1|) ≤ 1 / N ^ 4
  vanishes : ∀ σ ∉ good, w σ = 0
  level : P.Level l w

namespace PseudoDensity.IsCorrection
variable {P : PseudoDensity ι D N} {good : Set (ι → Bool)} (hw : P.IsCorrection l good w)
include hw

/-- An error that is small next to a conical junta stays so in pseudo-expectation, if their ratio is level. -/
theorem abs_pE_le {δ : ℝ} (δ0 : 0 ≤ δ) (hJ : ConicalJunta l J) (small : ∀ σ ∈ good, |f σ| ≤ δ * J σ)
    (level : P.Level l fun σ => w σ * (f σ / J σ)) : |P.pE fun σ => w σ * f σ| ≤ 2 * N ^ 2 * δ * P.pE J := by
  have N1 : 1 ≤ N := by linarith [hw.large]
  have factor (σ) : w σ * f σ = w σ * (f σ / J σ) * J σ := by
    by_cases hσ : σ ∈ good
    · rw [mul_assoc, div_mul_cancel_of_imp fun zero => by simpa [zero] using small σ hσ]
    · simp [hw.vanishes σ hσ]
  have ratio (σ) : |w σ * (f σ / J σ)| ≤ (|w σ - 1| + 1) * δ := by
    by_cases hσ : σ ∈ good
    · rw [abs_mul, abs_div, abs_of_nonneg (hJ.nonneg σ)]
      exact mul_le_mul (by simpa using abs_add_le (w σ - 1) 1)
        (div_le_of_le_mul₀ (hJ.nonneg σ) δ0 (small σ hσ)) (div_nonneg (abs_nonneg _) (hJ.nonneg σ))
        (by positivity)
    · rw [hw.vanishes σ hσ, zero_mul, abs_zero]; positivity
  have mean : ((unif (ι → Bool)).ex fun σ => |w σ * (f σ / J σ)|) ≤ 2 * δ := by
    refine (Law.ex_mono _ ratio).trans ?_
    rw [Law.ex_mul_const, Law.ex_add, Law.ex_const]
    have : 1 / N ^ 4 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ N1) (by positivity)
    gcongr
    linarith [hw.near_one]
  have := P.pE_nonneg hJ hw.degree
  rw [P.pE_congr factor]
  calc _ ≤ _ := level.abs_pE_mul_le hw.degree hw.width hJ
    _ ≤ N ^ 2 * (2 * δ) * P.pE J := by gcongr
    _ = _ := by ring

/-- **Positivity.** A function that is a conical junta up to a relative error has at least half of its
pseudo-expectation. -/
theorem pE_le (hJ : ConicalJunta l J) (close : ∀ σ ∈ good, |f σ - J σ| ≤ 1 / N ^ 4 * J σ)
    (level : P.Level l fun σ => w σ * ((f σ - J σ) / J σ)) : P.pE J ≤ 2 * P.pE fun σ => w σ * f σ := by
  have large := hw.large
  have nonneg := P.pE_nonneg hJ hw.degree
  have error : |P.pE fun σ => w σ * (f σ - J σ)| ≤ 2 / N ^ 2 * P.pE J :=
    (hw.abs_pE_le (by positivity) hJ close level).trans_eq (by field_simp)
  have main : |P.pE fun σ => (w σ - 1) * J σ| ≤ 2 / N ^ 2 * P.pE J :=
    calc _ ≤ _ := (hw.level.sub_one hw.degree).abs_pE_mul_le hw.degree hw.width hJ
      _ ≤ N ^ 2 * (1 / N ^ 4) * P.pE J := by gcongr; exact hw.near_one
      _ = 1 / N ^ 2 * P.pE J := by field_simp
      _ ≤ _ := by gcongr; norm_num
  have : 2 / N ^ 2 * P.pE J ≤ 2 / 100 ^ 2 * P.pE J := by gcongr
  simp only [mul_sub, sub_mul, one_mul, pE_sub, abs_le] at error main
  linarith [error.1, main.1]

end PseudoDensity.IsCorrection
end LSLowerBound
