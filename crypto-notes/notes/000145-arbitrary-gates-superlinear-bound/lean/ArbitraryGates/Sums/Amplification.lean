import ArbitraryGates.Sums.FewExceptions
import ArbitraryGates.Background.Cost

/-! # Amplification (Step 1 of Lemma 8.7)

A randomized algorithm becomes more accurate by a majority vote, and so does a signed sum. If each vote is a yes with
the "probability" `z`, then the probability of a majority is a polynomial in `z`. It is very flat near 0 and near 1,
also where `z` is negative or above 1. We apply this polynomial to every weight of an approximation. -/

noncomputable section
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α β : Type} {d s t u θ E : ℕ}

/-! ## Signed sums can branch and subtract -/

namespace Superlinear.IsSignedSum
variable [Bits α] {F G : α → ℝ} {P : α → Prop}

theorem zero : IsSignedSum (fun _ : α => 0) 0 := (test (Circ.const False)).congr fun _ => by simp

/-- Both branches are run, and the wrong one is switched off. -/
theorem branch {_ : ∀ x, Decidable (P x)} (hP : HasCirc P u) (hF : IsSignedSum F s) (hG : IsSignedSum G t) :
    IsSignedSum (fun x => if P x then F x else G x) (2 * u + 7 * (s + t) + 15) := by
  have both : IsSignedSum (fun x => (if P x then F x else 1) * if ¬P x then G x else 1) _ :=
    (hF.switch hP).mul (hG.switch (Circ.not hP))
  exact (both.congr fun x => by by_cases h : P x <;> simp [h]).mono (by omega)

/-- A difference sums over one more bit, which says which of the two terms to take. -/
theorem difference (hF : IsSignedSum F s) (hG : IsSignedSum G t) :
    IsSignedSum (fun x => F x - G x) (7 * (s + t) + 30) := by
  have input : HasCirc (fun p : α × Bool => p.1) 0 := by gates
  have choice : HasCirc (fun p : α × Bool => p.2 = true) 0 := by gates
  have either : IsSignedSum (fun p : α × Bool => if p.2 then F p.1 else bitSign (1 : F2) * G p.1) _ :=
    branch choice (hF.comp input) ((sign (Circ.const 1)).mul (hG.comp input))
  exact (either.sum.congr fun x => by simp [sub_eq_add_neg]).mono (by lengths; omega)

end Superlinear.IsSignedSum

namespace ArbitraryGates

/-! ## The majority polynomial -/

/-- The weight of the outcome in which the voters `I` say no, if each says yes with the weight `z`. -/
def ballot (z : ℝ) (I : Fin d → Bool) : ℝ := ∏ i, if I i then 1 - z else z

/-- The weight with which at most `d` of `2 * d` voters say no. -/
def majority (d : ℕ) (z : ℝ) : ℝ := ∑ I : Fin (2 * d) → Bool, 𝟙[size I ≤ d] * ballot z I

theorem sum_ballot (z : ℝ) : ∑ I : Fin d → Bool, ballot z I = 1 :=
  (Fintype.prod_sum fun _ (no : Bool) => if no then 1 - z else z).symm.trans (by simp)

theorem ballot_eq (z : ℝ) (I : Fin d → Bool) : ∃ yes, size I + yes = d ∧ ballot z I = (1 - z) ^ size I * z ^ yes :=
  ⟨_, (card_filter_add_card_filter_not fun i => I i).trans (Fintype.card_fin d), by
    rw [ballot, prod_ite, prod_const, prod_const, size]⟩

/-- An outcome with the wrong majority has at least `d` wrong votes, so the error is raised to the power `d`. -/
theorem majority_close {z : ℝ} {P : Prop} (close : |z - 𝟙[P]| ≤ 1) :
    |majority d z - 𝟙[P]| ≤ (16 * |z - 𝟙[P]|) ^ d := by
  have rare {e : ℝ} {wrong right : ℕ} (small : |e| ≤ 1) (many : d ≤ wrong) (rest : right ≤ 2 * d) :
      |e ^ wrong * (1 - e) ^ right| ≤ |e| ^ d * 2 ^ (2 * d) := by
    have : |1 - e| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) small many)
      ((pow_le_pow_left₀ (abs_nonneg _) this _).trans (pow_le_pow_right₀ (by norm_num) rest))
      (by positivity) (by positivity)
  have each (I : Fin (2 * d) → Bool) : |(𝟙[size I ≤ d] - 𝟙[P]) * ballot z I| ≤ |z - 𝟙[P]| ^ d * 2 ^ (2 * d) := by
    obtain ⟨yes, total, weight⟩ := ballot_eq z I
    by_cases correct : size I ≤ d ↔ P
    · rw [correct, sub_self, zero_mul, abs_zero]
      positivity
    by_cases holds : P
    · have many : ¬size I ≤ d := by tauto
      rw [ind_pos holds, abs_sub_comm] at close ⊢
      simpa [many, weight] using rare (wrong := size I) (right := yes) close (by omega) (by omega)
    · have few : size I ≤ d := by tauto
      rw [ind_neg holds, sub_zero z] at close ⊢
      simpa [few, weight, mul_comm] using rare (wrong := yes) (right := size I) close (by omega) (by omega)
  calc |majority d z - 𝟙[P]| = |∑ I : Fin (2 * d) → Bool, (𝟙[size I ≤ d] - 𝟙[P]) * ballot z I| := by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_ballot, mul_one, majority]
    _ ≤ 2 ^ (2 * d) * (|z - 𝟙[P]| ^ d * 2 ^ (2 * d)) :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ => each I).trans (by simp))
    _ = (16 * |z - 𝟙[P]|) ^ d := by rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring

/-- Each voter has its own copy of the signed sum. -/
theorem isSignedSum_majority [Bits α] {F : α → ℝ} (h : IsSignedSum F s) (pos : 0 < s) (voters : 0 < d) :
    IsSignedSum (fun x => majority d (F x)) (1000 * (d * s)) := by
  have yes : IsSignedSum (fun p : α × (Fin (2 * d) → Bool) => F p.1) s := h.comp (Circ.fst Circ.id)
  have vote (i) : IsSignedSum (fun p : α × (Fin (2 * d) → Bool) => if p.2 i then 1 - F p.1 else F p.1) (300 * s) :=
    (IsSignedSum.branch (u := 0) (by gates) (IsSignedSum.one.difference yes) yes).mono (by omega)
  have outcome := (IsSignedSum.test ((hasCirc_size_le d).comp (Circ.snd Circ.id))).mul
    (IsSignedSum.prod univ fun i _ => vote i)
  exact outcome.sum.mono (by cost)

/-! ## Amplification -/

/-- The kernel of a partial function: on each input, at most one output has the weight 1 and all others have the
weight 0. -/
def IsPartialFunction (F : α → β → ℝ) : Prop := ∃ (P : α → Prop) (f : α → β), ∀ x y, F x y = 𝟙[P x ∧ y = f x]

variable {F : α → β → ℝ}

theorem IsPartialFunction.normLE (h : IsPartialFunction F) : NormLE F 1 := by
  obtain ⟨P, f, value⟩ := h
  exact (NormLE.of_unique fun _ _ _ h h' => h.2.trans h'.2.symm).congr value

/-- With O(θ) times as many gates, an approximation of a partial function becomes `θ` times as accurate. -/
theorem Approximable.amplify [Bits α] [Bits β] (h : Approximable F s E) (function : IsPartialFunction F) (pos : 0 < s)
    (accurate : 8 ≤ E) (times : 0 < θ) : Approximable F (2000 * (θ * s)) (θ * E) := by
  obtain ⟨θ, rfl⟩ : ∃ n, θ = n + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨T, cheap, close⟩ := h
  obtain ⟨P, f, value⟩ := function
  refine ⟨fun x y => majority (2 * (θ + 1)) (T x y),
    (isSignedSum_majority (d := 2 * (θ + 1)) cheap pos (by omega)).mono (by cost),
    (close.of_le (a := 16 * (16 * (1 / 2 ^ E)) ^ (2 * θ + 1)) (fun x y => ?_) (by positivity)).mono ?_⟩
  · have near := close.abs_le x y
    rw [value] at near ⊢
    calc _ ≤ _ := majority_close (near.trans (half_pow_le_one E))
      _ = 16 * (16 * |T x y - 𝟙[P x ∧ y = f x]|) ^ (2 * θ + 1) * |T x y - 𝟙[P x ∧ y = f x]| := by
        rw [mul_right_comm]
        exact pow_succ' _ _
      _ ≤ _ := by gcongr
  · have small := mul_le_mul_of_nonneg_left (half_pow_le accurate) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ E)
    calc _ = ((16 * (1 / 2 ^ E : ℝ)) ^ 2) ^ (θ + 1) := by rw [← pow_mul, mul_right_comm]; exact (pow_succ' _ _).symm
      _ ≤ (1 / 2 ^ E) ^ (θ + 1) := pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
      _ = _ := by rw [one_div_pow, pow_mul']

end ArbitraryGates
