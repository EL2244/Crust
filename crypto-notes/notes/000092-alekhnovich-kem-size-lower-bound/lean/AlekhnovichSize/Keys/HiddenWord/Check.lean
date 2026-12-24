import AlekhnovichSize.Keys.HiddenWord.OneWord

/-!
# Checking a predictor without knowing the error

The check starts from a syndrome `σ` with slightly too few errors, and completes it in two ways by adding `B g` and `B g'`. The
two predictions should differ by `⟨y, g + g'⟩`. We apply it to a predictor `D` from which one linear term `⟨z, ·⟩` has been
removed.

* If `D` does better than the usual rule `⟨z, ·⟩`, then it passes on real syndromes (`sq_le_score_syndrome`).
* On uniform strings, only the linear terms that belong to light words `z' B + y` can pass (`score_uniform_le`).
* The check is efficient, so it gives the same result in both cases, for most `B` (`ex_gap_score_sq_le`).

The paper estimates the coefficient that is removed. Here each prediction uses a fresh unbiased sample of it.
-/

noncomputable section
namespace AlekhnovichSize.HiddenWord
open Complexity Cryptography Cube Finset Matrix

variable {k S : ℕ} {ε η : ℝ}

section Score
variable (γ : Law (Str (2 * k))) (B : Words k k) (y : Str (2 * k)) (D : Str k → F2) (z : Str k)

/-- The paper's `Φ(σ)`: the mean prediction of `D`, without its term at `z`, when `σ` is completed by errors `g ∼ γ` and their
effect on the pad is taken out again. -/
def completed (σ : Str k) : ℝ :=
  γ.ex fun g => bitSign (y ⬝ᵥ g) *
    (bitSign (D (σ + B *ᵥ g)) - coeffAt (bitSign <| D ·) z * bitSign (z ⬝ᵥ (σ + B *ᵥ g)))

/-- The score of the check at `σ`, which is the correlation of two independent completions. -/
def score (σ : Str k) : ℝ := completed γ B y D z σ ^ 2

private theorem abs_coeffAt_le_one : |coeffAt (bitSign <| D ·) z| ≤ 1 := (abs_coeffAt_le _ z).trans (by simp)

/-- A predictor that beats the usual rule by `ε` scores `ε²` on syndromes. The sender's error is the sum of `f ∼ μ` and
`g ∼ γ`. -/
theorem sq_le_score_syndrome {μ χ : Law (Str (2 * k))} (split : χ = γ.bind fun g => μ.map (· + g))
    (nonneg : 0 ≤ χ.bias (z ᵥ* B + y)) (ε0 : 0 ≤ ε) (beats : χ.bias (z ᵥ* B + y) + ε ≤ padCorrelation χ B y D) :
    ε ^ 2 ≤ μ.ex fun f => score γ B y D z (B *ᵥ f) := by
  have rest : (μ.ex fun f => bitSign (y ⬝ᵥ f) * completed γ B y D z (B *ᵥ f)) =
      padCorrelation χ B y D - coeffAt (bitSign <| D ·) z * padCorrelation χ B y (z ⬝ᵥ ·) := by
    simp only [padCorrelation, split, completed, Law.ex_bind, Law.ex_map, Law.ex_comm γ μ, ← Law.ex_const_mul, ← Law.ex_sub]
    refine Law.ex_congr _ fun f => Law.ex_congr _ fun g => ?_
    simp only [mulVec_add, dotProduct_add, bitSign_add]
    ring
  rw [padCorrelation_linear] at rest
  have removed := mul_le_of_le_one_left nonneg (le_of_abs_le (abs_coeffAt_le_one D z))
  calc ε ^ 2 ≤ (μ.ex fun f => bitSign (y ⬝ᵥ f) * completed γ B y D z (B *ᵥ f)) ^ 2 := pow_le_pow_left₀ ε0 (by linarith) 2
    _ ≤ _ := (μ.ex_sq_le _).trans_eq (by simp only [mul_pow, bitSign_sq, one_mul, score])

/-- Completing a syndrome damps the linear term at `w` by the bias of `⟨w B + y, g⟩`. -/
theorem coeffAt_completed (w : Str k) :
    coeffAt (completed γ B y D z) w = if w = z then 0 else coeffAt (bitSign <| D ·) w * γ.bias (w ᵥ* B + y) := by
  have linear : coeffAt (fun σ => bitSign (z ⬝ᵥ σ)) w = if w = z then 1 else 0 := by
    simp only [coeffAt, ← bitSign_sub, ← sub_dotProduct, ex_bitSign_dotProduct, sub_eq_zero, eq_comm]
  unfold completed
  simp only [coeffAt_ex, coeffAt_const_mul, coeffAt_sub, coeffAt_comp_add (bitSign <| D ·),
    coeffAt_comp_add fun σ => bitSign (z ⬝ᵥ σ), linear]
  split_ifs with same
  · exact (γ.ex_congr fun g => by rw [same]; ring).trans (γ.ex_const 0)
  · simp only [Law.bias, ← Law.ex_const_mul, add_dotProduct, bitSign_add, dotProduct_mulVec]
    exact γ.ex_congr fun g => by ring

/-- Suppose that the completion damps every linear term but the one at `x`. If that term has been removed, or was small to begin
with, then the score on uniform strings is small. -/
theorem score_uniform_le {x : Str k} (damped : ∀ w ≠ x, |γ.bias (w ᵥ* B + y)| ≤ ε)
    (gone : z = x ∨ |coeffAt (bitSign <| D ·) x| ≤ ε) :
    (unif _).ex (score γ B y D z) ≤ 2 * ε ^ 2 := by
  have sq_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg a) h 2
  have term (w) :
      coeffAt (completed γ B y D z) w ^ 2 ≤ (if w = x then ε ^ 2 else 0) + coeffAt (bitSign <| D ·) w ^ 2 * ε ^ 2 := by
    rw [coeffAt_completed]
    split_ifs with removed _ here
    · rw [zero_pow two_ne_zero]; positivity
    · rw [zero_pow two_ne_zero]; positivity
    · subst here
      refine le_add_of_le_of_nonneg (sq_le ?_) (by positivity)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (γ.abs_bias_le_one _)).trans (gone.resolve_left (Ne.symm removed))
    · rw [zero_add, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le (damped w here)) (sq_nonneg _)
  refine (parseval_coeffAt _).ge.trans ((sum_le_sum fun w _ => term w).trans_eq ?_)
  simp [sum_add_distrib, ← sum_mul, parseval_coeffAt, two_mul]

end Score

/-- How much higher the mean of `τ` is on the syndromes of errors from `μ` than on uniform strings. -/
def gap (μ : Law (Str (2 * k))) (B : Words k k) (τ : Str k → ℝ) : ℝ := (μ.ex fun f => τ (B *ᵥ f)) - (unif _).ex τ

variable {μ : Law (Str (2 * k))}

/-- If syndromes look random, then an efficient test has a small gap for most matrices, and not just on average. The reason is
that anybody can sample the gap at a given matrix, and use the sample to correct the sign of the test. -/
theorem ex_gap_sq_le (random : (syndromeDecoding k μ).map Prod.fst ≈[5 * ((2 * k) ^ 5 + S), η] unif _) (pos : 0 < k) {Ω : Type}
    (ρ : Law Ω) {test : Ω → Words k k × Str k → F2} (small : ∀ ω, HasCirc (test ω) S) :
    ((unif _).ex fun B => gap μ B (fun σ => ρ.ex fun ω => bitSign (test ω (B, σ))) ^ 2) ≤ 4 * η := by
  let Δ (B) := gap μ B fun σ => ρ.ex fun ω => bitSign (test ω (B, σ))
  have average {Ξ : Type} (ν : Law Ξ) {w : Ξ → Words k k → ℝ} (h : ∀ ξ, |(unif _).ex (w ξ)| ≤ 2 * η) :
      |(unif _).ex fun B => ν.ex (w · B)| ≤ 2 * η := Law.ex_comm ν _ w ▸ ν.abs_ex_le_const h
  have signed {w : Words k k → F2} (hw : HasCirc w (3 * ((2 * k) ^ 5 + S))) :
      |(unif _).ex fun B => bitSign (w B) * Δ B| ≤ 2 * η := by
    simp only [Δ, gap, Law.ex_comm _ ρ, ← Law.ex_sub, ← Law.ex_const_mul]
    refine ρ.abs_ex_le_const fun ω => ?_
    have : 0 < (2 * k) ^ 5 := Nat.pow_pos (by omega)
    have := random _ ((HasCirc.op (· + ·) (hw.comp_proj IsProj.id.fst) (small ω)).mono (by omega))
    have real := ((syndromeDecoding k μ).map Prod.fst).ex_bitSign fun x => w x.1 + test ω x
    have ideal := (unif _).ex_bitSign fun x => w x.1 + test ω x
    rw [ex_unif_pair] at ideal
    change (unif _).ex (fun B => μ.ex fun f => bitSign (w B + test ω (B, B *ᵥ f))) = _ at real
    simp only [mul_sub, ← Law.ex_const_mul, ← bitSign_add, Law.ex_sub]
    rw [real, ideal, abs_le]
    constructor <;> linarith [abs_le.1 this]
  have real := average μ fun f => average ρ fun ω => signed (w := fun B => test ω (B, B *ᵥ f)) (by circuit [small ω])
  have ideal := average (unif (Str k)) fun σ => average ρ fun ω => signed (w := fun B => test ω (B, σ)) (by circuit [small ω])
  simp only [Law.ex_mul_const] at real ideal
  calc _ = _ := (Law.ex_congr _ fun B => (sq (Δ B)).trans (sub_mul _ _ _)).trans (Law.ex_sub _ _ _)
    _ ≤ _ := by linarith [le_of_abs_le real, neg_le_of_abs_le ideal]

/-- The score is the bias of an efficient test, up to a factor of four. So it has a small gap for most matrices. -/
theorem ex_gap_score_sq_le (random : (syndromeDecoding k μ).map Prod.fst ≈[400 * ((2 * k) ^ 5 + S), η] unif _) (pos : 0 < k)
    (γ : Law (Str (2 * k))) {y : Words k k → Str (2 * k)} {D : Words k k × Str k → F2} {z : Words k k → Str k} (hy : HasCirc y S)
    (hD : HasCirc D S) (hz : HasCirc z S) : ((unif _).ex fun B => gap μ B (score γ B (y B) (D ⟨B, ·⟩) (z B)) ^ 2) ≤ 64 * η := by
  -- A fair coin chooses between asking `D` and sampling the negative of the removed term.
  let coins := γ.prod ((unif (Str k)).prod (unif F2))
  let probe (ω : Str (2 * k) × Str k × F2) (x : Words k k × Str k) : F2 :=
    y x.1 ⬝ᵥ ω.1 + if ω.2.2 = 0 then D (x.1, x.2 + x.1 *ᵥ ω.1)
      else 1 + (D (x.1, ω.2.1) + z x.1 ⬝ᵥ ω.2.1 + z x.1 ⬝ᵥ (x.2 + x.1 *ᵥ ω.1))
  have small (ω) : HasCirc (probe ω) (35 * ((2 * k) ^ 5 + S)) := by unfold probe; circuit [hy, hD, hz]
  have mean (B σ) : completed γ B (y B) (D ⟨B, ·⟩) (z B) σ = 2 * coins.ex fun ω => bitSign (probe ω (B, σ)) := by
    rw [Law.ex_prod, ← Law.ex_const_mul]
    refine γ.ex_congr fun g => ?_
    simp only [Law.ex_prod, ex_unif_F2, probe, ite_true, one_ne_zero, ite_false, bitSign_add, bitSign_one, Law.ex_div_const,
      Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const, coeffAt]
    ring
  have : 0 < (2 * k) ^ 5 := Nat.pow_pos (by omega)
  have key := ex_gap_sq_le (S := 71 * ((2 * k) ^ 5 + S)) (random.mono (by omega) le_rfl) pos (coins.prod coins) fun ω =>
    (HasCirc.op (· + ·) (small ω.1) (small ω.2)).mono (by omega)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 16 by norm_num)).trans_eq (by ring))
  rw [← Law.ex_const_mul]
  refine Law.ex_congr _ fun B => ?_
  unfold score
  simp only [gap, mean, mul_pow, Law.ex_prod coins coins, bitSign_add (probe _ _), Law.ex_const_mul, Law.ex_mul_const, ← sq]
  ring

end AlekhnovichSize.HiddenWord
