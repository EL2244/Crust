import Shared.Probability.Concentration.Chebyshev
import SparseSearchToDecision.Recovery.Increments
import SparseSearchToDecision.Recovery.Pairs

/-!
# The effect of some block stands out from its error

A statistic may depend on all of the key, and on no bit noticeably. The remedy is to reuse the samples. Every choice `c`
from the pairs of a long key `X` gives an instance, and all these instances come from one supply of samples. Fix the
choices block by block, and take the effect of each choice given those before it. The squares of the true effects add up
to the variance of the signal, and the squares of their errors add up to at most the variance of the noise. The first
total is the larger, so at some block the effect exceeds its own error, however thinly the signal is spread.

These are the three steps in the proof of Proposition 8.2, up to the passage from a block to a bit. Here `ν X` is the
law of the samples, `A c` computes the statistic on the instance that `c` chooses, and `f` is its mean as a function of
the key of that instance.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {n : ℕ} {Ω : Type}

/-- The paper's `gⱼ(X, c)`: the effect on `f` of the choice in the block `j`, given the choices `c` before it. -/
def effect (V : Finset (Fin n)) (f : Str n → ℝ) (j : Fin (n + 1)) (c : Str (n + 1)) (X : Pairs n) : ℝ :=
  increment (fun c => f (chosen (c ∘ block V) X)) j c

/-- The algorithm for the paper's `ĝⱼ(W, c)`, which measures that effect on the samples `W`. -/
def measureEffect (V : Finset (Fin n)) (A : Str n → Ω → Law F2) (j : Fin (n + 1)) (c : Str (n + 1)) (W : Ω) : Law F2 :=
  measureIncrement (fun c => A (c ∘ block V) W) j c

variable {V : Finset (Fin n)} {ρ : Law (Str n)} {f err : Str n → ℝ} {ν : Pairs n → Law Ω} {A : Str n → Ω → Law F2}
  {κ : ℝ} {Q : ℕ}

/-- Exchanging the two copies of a block reverses its effect. -/
theorem effect_exchange (j : Fin (n + 1)) (c : Str (n + 1)) (X : Pairs n) :
    effect V f j c (exchange (Pi.single j 1 ∘ block V) X) = -effect V f j c X := by
  simp only [effect, chosen_exchange]
  exact increment_flip (fun c => f (chosen (c ∘ block V) X)) j c

/-- A function that differs between opposite choices has a large variance. -/
theorem ex_opposite_sq_le {r : ℕ} (φ : Str r → ℝ) :
    ((unif (Str r)).ex fun c => (φ (c + 1) - φ c) ^ 2) / 4 ≤ (unif (Str r)).variance φ := by
  rw [div_le_iff₀ four_pos, Law.variance]
  generalize (unif (Str r)).ex φ = mean
  calc _ ≤ (unif (Str r)).ex fun c => 2 * ((φ (c + 1) - mean) ^ 2 + (φ c - mean) ^ 2) :=
        Law.ex_mono _ fun c => by linarith [sq_nonneg (φ (c + 1) + φ c - 2 * mean)]
    _ = _ := by
        rw [Law.ex_const_mul, Law.ex_add, ex_unif_comp (law_add_right 1) fun c => (φ c - mean) ^ 2]
        ring

/-- **Step 1, equation (8.3).** The squares of the effects add up to at least half the variance of `f`, because opposite
choices give independent keys. -/
theorem le_sum_effect_sq (density : DependsOn ρ.mass V) (f : Str n → ℝ) :
    ρ.variance f / 2 ≤ ∑ j, (unif (Str (n + 1))).ex fun c => (ρ.prod ρ).ex fun X => effect V f j c X ^ 2 := by
  let signal (X : Pairs n) (c : Str (n + 1)) := f (chosen (c ∘ block V) X)
  have independent (c : Str (n + 1)) :
      ((ρ.prod ρ).ex fun X => (signal X (c + 1) - signal X c) ^ 2) = 2 * ρ.variance f :=
    (ex_exchange density c fun X => (f X.2 - f X.1) ^ 2).trans (ρ.ex_ex_sub_sq f)
  calc ρ.variance f / 2
      = (ρ.prod ρ).ex fun X => ((unif (Str (n + 1))).ex fun c => (signal X (c + 1) - signal X c) ^ 2) / 4 := by
        rw [Law.ex_div_const, Law.ex_comm, Law.ex_congr _ independent, Law.ex_const]
        ring
    _ ≤ (ρ.prod ρ).ex fun X => (unif (Str (n + 1))).variance (signal X) :=
        Law.ex_mono _ fun X => ex_opposite_sq_le (signal X)
    _ = _ := by
        simp only [← sum_increment_sq, Law.ex_sum]
        exact sum_congr rfl fun j _ => Law.ex_comm _ _ _

/-- The error of the statistic is a single function of all the choices, so its square is shared among the blocks. -/
theorem sum_error_le_of_key (X : Pairs n) :
    ∑ j, ((unif (Str (n + 1))).ex fun c => squaredError (ν X) (measureEffect V A j c) (effect V f j c X)) ≤
      (unif (Str (n + 1))).ex fun c => squaredError (ν X) (A (c ∘ block V)) (f (chosen (c ∘ block V) X)) := by
  let noise (W : Ω) (c : Str (n + 1)) := meanSign (A (c ∘ block V) W) - f (chosen (c ∘ block V) X)
  have linear (j c W) : meanSign (measureEffect V A j c W) - effect V f j c X = increment (noise W) j c := by
    rw [measureEffect, meanSign_measureIncrement, effect, ← increment_sub]
  calc _ = (ν X).ex fun W => (unif (Str (n + 1))).variance (noise W) := by
        simp only [squaredError, linear, ← sum_increment_sq, Law.ex_sum]
        exact sum_congr rfl fun j _ => Law.ex_comm _ _ _
    _ ≤ (ν X).ex fun W => (unif (Str (n + 1))).ex fun c => noise W c ^ 2 :=
        Law.ex_mono _ fun W => Law.variance_le_ex_sq _ _
    _ = _ := Law.ex_comm _ _ _

/-- **Step 2, equation (8.4).** The squared errors of all the effects add up to at most that of the statistic. -/
theorem sum_error_le (density : DependsOn ρ.mass V)
    (accurate : ∀ X c, squaredError (ν X) (A c) (f (chosen c X)) ≤ err (chosen c X)) :
    ∑ j, ((unif (Str (n + 1))).ex fun c => (ρ.prod ρ).ex fun X =>
      squaredError (ν X) (measureEffect V A j c) (effect V f j c X)) ≤ ρ.ex err := by
  have same_law (c : Str (n + 1)) : ((ρ.prod ρ).ex fun X => err (chosen (c ∘ block V) X)) = ρ.ex err :=
    (ex_exchange density c fun X => err X.1).trans (congrArg (·.ex err) (ρ.prod_map_fst ρ))
  calc _ = (ρ.prod ρ).ex fun X => ∑ j, (unif (Str (n + 1))).ex fun c =>
          squaredError (ν X) (measureEffect V A j c) (effect V f j c X) := by
        rw [Law.ex_sum]
        exact sum_congr rfl fun j _ => Law.ex_comm _ _ _
    _ ≤ (ρ.prod ρ).ex fun X => (unif (Str (n + 1))).ex fun c => err (chosen (c ∘ block V) X) :=
        Law.ex_mono _ fun X => (sum_error_le_of_key X).trans (Law.ex_mono _ fun c => accurate X _)
    _ = ρ.ex err := by rw [Law.ex_comm, Law.ex_congr _ same_law, Law.ex_const]

/-- If the statistic varies by more than its error, then so does the effect of some block. -/
theorem exists_large_effect (density : DependsOn ρ.mass V)
    (accurate : ∀ X c, squaredError (ν X) (A c) (f (chosen c X)) ≤ err (chosen c X))
    (varies : 64 * ρ.ex err + 4 * (n + 1) * κ ≤ ρ.variance f) : ∃ j c,
      32 * ((ρ.prod ρ).ex fun X => squaredError (ν X) (measureEffect V A j c) (effect V f j c X)) + 2 * κ ≤
        (ρ.prod ρ).ex fun X => effect V f j c X ^ 2 := by
  let margin (j : Fin (n + 1)) (c : Str (n + 1)) := ((ρ.prod ρ).ex fun X => effect V f j c X ^ 2) -
    32 * (ρ.prod ρ).ex fun X => squaredError (ν X) (measureEffect V A j c) (effect V f j c X)
  have total : ∑ _j : Fin (n + 1), 2 * κ ≤ ∑ j, (unif (Str (n + 1))).ex fun c => margin j c := by
    simp only [margin, Law.ex_sub, Law.ex_const_mul]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, sum_sub_distrib, ← mul_sum]
    linarith [le_sum_effect_sq density f, sum_error_le density accurate]
  obtain ⟨j, -, on_average⟩ := exists_le_of_sum_le univ_nonempty total
  obtain ⟨c, best⟩ := (unif (Str (n + 1))).exists_ex_le (margin j)
  exact ⟨j, c, le_sub_iff_add_le'.1 (on_average.trans best)⟩

/-- **Step 3.** For a fraction `κ` of the long keys, a vote on the sign of a large effect changes its answer when the
two copies of the block are exchanged. -/
theorem vote_detects_exchange (density : DependsOn ρ.mass V) (bounded : ∀ x, |f x| ≤ 1) (runs : 24 ≤ Q * κ)
    {j : Fin (n + 1)} {c : Str (n + 1)}
    (large : 32 * ((ρ.prod ρ).ex fun X => squaredError (ν X) (measureEffect V A j c) (effect V f j c X)) + 2 * κ ≤
      (ρ.prod ρ).ex fun X => effect V f j c X ^ 2) :
    let accepts (X : Pairs n) := ((ν X).bind fun W => vote Q (measureEffect V A j c W)).pr (· = 1)
    κ ≤ (ρ.prod ρ).pr fun X => 2 / 5 ≤ |accepts X - accepts (exchange (Pi.single j 1 ∘ block V) X)| := by
  intro accepts
  have κ_pos : 0 < κ := pos_of_mul_pos_right (by linarith) Q.cast_nonneg
  let error (X : Pairs n) := squaredError (ν X) (measureEffect V A j c) (effect V f j c X)
  let swap := exchange (Pi.single j 1 ∘ block V)
  let margin (X : Pairs n) := effect V f j c X ^ 2 - 16 * error X - 16 * error (swap X)
  have error_nonneg (X : Pairs n) : 0 ≤ error X := squaredError_nonneg _ _ _
  have mean : 2 * κ ≤ (ρ.prod ρ).ex fun X => margin X := by
    have same_error : ((ρ.prod ρ).ex fun X => error (swap X)) = (ρ.prod ρ).ex error := ex_exchange density _ error
    simp only [margin, Law.ex_sub, Law.ex_const_mul, same_error]
    linarith
  have le_one (X : Pairs n) : margin X ≤ 1 := by
    have : effect V f j c X ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_increment_le _ j c fun _ => bounded _)
    unfold margin
    linarith [error_nonneg X, error_nonneg (swap X)]
  have detects (X : Pairs n) (clear : κ < margin X) : 2 / 5 ≤ |accepts X - accepts (swap X)| := by
    unfold margin at clear
    have here : 16 * error X + κ ≤ effect V f j c X ^ 2 := by linarith [error_nonneg (swap X)]
    have there : 16 * error (swap X) + κ ≤ effect V f j c X ^ 2 := by linarith [error_nonneg X]
    exact vote_separates runs here (by rwa [← effect_exchange])
  have markov := (ρ.prod ρ).ex_le_add_pr (bad := fun X => 2 / 5 ≤ |accepts X - accepts (swap X)|) κ_pos.le le_one
    fun X undetected => not_lt.1 (mt (detects X) undetected)
  linarith

end SparseSearchToDecision.Recovery
