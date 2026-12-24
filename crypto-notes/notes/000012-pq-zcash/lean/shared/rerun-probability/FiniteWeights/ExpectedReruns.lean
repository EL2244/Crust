import FiniteWeights.FiniteProbability
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace ChallengeRewinding
section
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
/-- law of a continuation conditioned on A (arbitrary when A is null) -/
def cond (w : Ω → ℝ) (A : Ω → Prop) (ω : Ω) : ℝ :=
  if Pr w A = 0 then w ω else if A ω then w ω / Pr w A else 0

lemma cond_nonneg (hw : ∀ ω, 0 ≤ w ω) (A ω) : 0 ≤ cond w A ω := by
  unfold cond; have := hw ω; have := Pr_nonneg hw A
  split_ifs <;> positivity

lemma cond_sum (h1 : ∑ ω, w ω = 1) (A) : ∑ ω, cond w A ω = 1 := by
  unfold cond
  by_cases h : Pr w A = 0
  · simp [h, h1]
  · simp only [h, if_false]
    have : ∀ ω, (if A ω then w ω / Pr w A else 0) = (if A ω then w ω else 0) / Pr w A := by
      intro ω; split_ifs <;> simp
    simp_rw [this]; rw [← sum_div]; exact div_self h

lemma Pr_cond (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) :
    Pr w (fun ω => A ω ∧ B ω) = Pr w A * Pr (cond w A) B := by
  by_cases h : Pr w A = 0
  · rw [h, zero_mul]
    exact le_antisymm (h ▸ Pr_mono hw fun _ h => h.1) (Pr_nonneg hw _)
  · conv_rhs => rw [Pr.eq_def (cond w A), mul_sum]
    unfold cond
    refine sum_congr rfl fun ω _ => ?_
    by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, h]
    field_simp

end

/-- the expected cost of drawing until k samples are useful, stopped after n draws -/
def ecost {Ω : Type*} [Fintype Ω] (q c : Ω → ℝ) (U : Ω → Prop) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | n+1, k+1 => ∑ ω, q ω * (c ω + if U ω then ecost q c U n k else ecost q c U n (k+1))

/-- Wald's inequality. The bound does not depend on n. -/
theorem wald {Ω : Type*} [Fintype Ω] (q c : Ω → ℝ) (U : Ω → Prop) (hq : ∀ ω, 0 ≤ q ω)
    (q1 : ∑ ω, q ω = 1) (hc : ∀ ω, 0 ≤ c ω) :
    ∀ n k, Pr q U * ecost q c U n k ≤ k * ∑ ω, q ω * c ω := by
  set E := ∑ ω, q ω * c ω with hE
  have E0 : 0 ≤ E := sum_nonneg fun ω _ => mul_nonneg (hq ω) (hc ω)
  intro n
  induction n with
  | zero => intro k; simp only [ecost, mul_zero]; positivity
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [ecost]
    | succ k =>
      have P0 := Pr_nonneg hq U
      have P1 : Pr q U ≤ 1 := (Pr_mono hq (B := fun _ => True) fun _ _ => trivial).trans (by simp [Pr, q1])
      have e : ecost q c U (n+1) (k+1) =
          E + ecost q c U n (k+1) + Pr q U * (ecost q c U n k - ecost q c U n (k+1)) := by
        rw [ecost, Pr, sum_mul, hE]
        have h : ecost q c U n (k+1) = ∑ ω, q ω * ecost q c U n (k+1) := by
          rw [← sum_mul, q1, one_mul]
        conv_rhs => enter [1, 2]; rw [h]
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      have h1 := mul_le_mul_of_nonneg_left (ih k) P0
      have h2 := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.2 P1)
      rw [e]; push_cast at h1 h2 ⊢; nlinarith

/-- total expected rerun cost: the loop at s is entered with mass Pr[vis s and U s] and draws from the law conditioned on vis s; the total is at most k times the expected sum of costs over visited points -/
theorem total_cost {Ω S : Type*} [Fintype Ω] [Fintype S] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (w1 : ∑ ω, w ω = 1) (vis U : S → Ω → Prop) (c : S → Ω → ℝ) (hc : ∀ s ω, 0 ≤ c s ω) (n k : ℕ) :
    ∑ s, Pr w (fun ω => vis s ω ∧ U s ω) * ecost (cond w (vis s)) (c s) (U s) n k
      ≤ k * ∑ ω, w ω * ∑ s, if vis s ω then c s ω else 0 := by
  simp_rw [mul_sum (s := (univ : Finset S))]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hP := Pr_nonneg hw (vis s)
  rw [Pr_cond hw, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (wald _ (c s) (U s) (cond_nonneg hw _) (cond_sum w1 _) (hc s) n k) hP).trans ?_
  rw [mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) (by positivity)
  have := mul_nonneg (hw ω) (hc s ω)
  unfold cond
  by_cases h : Pr w (vis s) = 0 <;> by_cases a : vis s ω <;> simp [h, a, this]
  field_simp; exact le_rfl

/-- For one useful sample the cost is exact: it tends to the mean cost of a draw over the probability of U. -/
theorem ecost_one {Ω : Type*} [Fintype Ω] (q c : Ω → ℝ) (U : Ω → Prop) (q1 : ∑ ω, q ω = 1) (n : ℕ) :
    Pr q U * ecost q c U n 1 = (1 - (1 - Pr q U) ^ n) * ∑ ω, q ω * c ω := by
  induction n with
  | zero => simp [ecost]
  | succ n ih =>
    have z : ecost q c U n 0 = 0 := by cases n <;> rfl
    have e : ecost q c U (n+1) 1 = ∑ ω, q ω * c ω + (1 - Pr q U) * ecost q c U n 1 := by
      rw [ecost, z, Pr, ← q1, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [e, mul_add, mul_left_comm, ih]; ring

/-- If every draw is useful, k samples cost k draws. -/
theorem ecost_all {Ω : Type*} [Fintype Ω] (q c : Ω → ℝ) (q1 : ∑ ω, q ω = 1) (k : ℕ) :
    ecost q c (fun _ => True) k k = k * ∑ ω, q ω * c ω := by
  induction k with
  | zero => simp [ecost]
  | succ k ih =>
    rw [ecost]; simp only [if_true, ih, mul_add, sum_add_distrib, ← sum_mul, q1]; push_cast; ring

#print axioms total_cost
#print axioms ecost_one
#print axioms ecost_all
end ChallengeRewinding
