import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # The score of a candidate key

A sample counts against a candidate if its output differs from two fresh draws of the predicate under that candidate.
The probability of this is the squared error of the mean that the candidate predicts, and so it is smallest for the key
(`pr_countsAgainst`). The score is the number of samples that count against the candidate. With high probability the key
scores lower than a candidate whose mean often differs (`key_beats_candidate`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- The number of indices at which E holds. -/
def ptNum {n : ℕ} (E : Fin n → Prop) : ℕ := #{r | E r}

/-- A Chernoff bound for comparing two counts. Let I occur without J with probability at most p, and let I be more
likely than J by 2 η p. In n trials with n η² p ≥ B, the event I then occurs more often than J, except with probability
2^-B. -/
theorem pt_tail {Ω : Type} [Finite Ω] [Nonempty Ω] (n B : ℕ) (I J : Ω → Prop) (η p : ℝ) (η0 : 0 ≤ η)
    (hg : ((unif Ω).pr fun o => I o ∧ ¬J o) ≤ p) (hd : 2 * η * p ≤ (unif Ω).pr I - (unif Ω).pr J)
    (hn : (B : ℝ) ≤ n * (η ^ 2 * p)) :
    ((unif (Fin n → Ω)).pr fun ω => ptNum (fun r => I (ω r)) ≤ ptNum fun r => J (ω r)) ≤ 1 / 2 ^ B := by
  -- Weight a trial by 1 + η if J occurs, and by its inverse b if I occurs, and apply Markov's inequality.
  have t := Prediction.pr_outvoted_le n I J (1 + η) (by linarith)
  have a0 : 0 < 1 + η := by linarith
  have ai : (1 + η)⁻¹ * (1 + η) = 1 := inv_mul_cancel₀ a0.ne'
  have ip : 0 < (1 + η)⁻¹ := inv_pos.2 a0
  generalize (1 + η)⁻¹ = b at *
  have b2 : b ≤ 1 - η + η ^ 2 := by
    have e : 1 - η + η ^ 2 = b * (1 + η) * (1 - η + η ^ 2) := by rw [ai, one_mul]
    have e2 : b * (1 + η) * (1 - η + η ^ 2) = b + b * η ^ 3 := by ring
    have : 0 ≤ b * η ^ 3 := mul_nonneg ip.le (pow_nonneg η0 _)
    linarith
  -- The mean weight of one trial is at most 1 - η² p.
  have nn : 0 ≤ (unif Ω).ex fun o => (if I o then b else 1) * if J o then (1 + η) else 1 :=
    Law.const_le_ex _ fun o => by split_ifs <;> positivity
  have up : ((unif Ω).ex fun o => (if I o then b else 1) * if J o then (1 + η) else 1) ≤
      (unif Ω).ex fun o => 1 - η * ((if I o then (1 : ℝ) else 0) - if J o then (1 : ℝ) else 0) +
        η ^ 2 * if I o ∧ ¬J o then (1 : ℝ) else 0 :=
    Law.ex_mono _ fun o => by
      by_cases i : I o <;> by_cases j : J o
      · rw [ite_eq_left i, ite_eq_left j, ite_eq_left i, ite_eq_left j, ite_eq_right (fun c => c.2 j)]; linarith
      · rw [ite_eq_left i, ite_eq_right j, ite_eq_left i, ite_eq_right j, ite_eq_left ⟨i, j⟩]; linarith
      · rw [ite_eq_right i, ite_eq_left j, ite_eq_right i, ite_eq_left j, ite_eq_right (fun c => c.2 j)]; linarith
      · rw [ite_eq_right i, ite_eq_right j, ite_eq_right i, ite_eq_right j, ite_eq_right (fun c => i c.1)]; linarith
  rw [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, Law.ex_sub, ← Law.pr_eq, ← Law.pr_eq,
    ← Law.pr_eq] at up
  have m1 := mul_le_mul_of_nonneg_left hd η0
  have m2 := mul_le_mul_of_nonneg_left hg (sq_nonneg η)
  have e3 : η * (2 * η * p) = 2 * (η ^ 2 * p) := by ring
  have o : ((unif Ω).ex fun o => (if I o then b else 1) * if J o then (1 + η) else 1) ≤ 1 - η ^ 2 * p := by linarith
  -- So the mean weight of n trials is at most 2^-B.
  have t2 := (pow_le_pow_left₀ nn o n).trans (Prediction.miss_pow_le_half_pow (by linarith) hn)
  rw [one_div_pow] at t2
  exact t.trans t2

/-- A probability over pairs can be computed by fixing the second coordinate and then averaging over it. -/
theorem pt_swap {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] (E : Ω × Ξ → Prop) :
    (unif (Ω × Ξ)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ω, ξ) := by
  rw [← law_bijective (Equiv.prodComm Ξ Ω).bijective, pr_law, pr_unif_prod]; rfl

variable {u k : ℕ} {T : Type} [Finite T] [Nonempty T]

/-- An input on which P has the mean m, if there is one. Drawing at this input makes the score depend on a candidate
only through its means. -/
def inputWithMean (P : V k → T → F2) (m : ℝ) : V k := if h : ∃ z, mean P z = m then h.choose else 0

theorem mean_inputWithMean (P : V k → T → F2) (z : V k) : mean P (inputWithMean P (mean P z)) = mean P z := by
  have h : ∃ z', mean P z' = mean P z := ⟨z, rfl⟩
  unfold inputWithMean
  rw [dite_eq_left h]; exact h.choose_spec

/-- A sample with output y counts against a candidate that predicts the mean m: two fresh draws of the predicate at that
mean, with the coins θ, both differ from y. -/
def ptSc (P : V k → T → F2) (m : ℝ) (y : F2) (θ : T × T) : Prop :=
  ¬P (inputWithMean P m) θ.1 = y ∧ ¬P (inputWithMean P m) θ.2 = y

/-- A sample with output y counts against the predicted mean m with probability (m - y)². -/
theorem pt_sc (P : V k → T → F2) (z : V k) (y : F2) :
    (unif (T × T)).pr (ptSc P (mean P z) y) = mean P z ^ 2 + (1 - 2 * mean P z) * if y = 1 then 1 else 0 := by
  have a := pr_unif_and (fun t : T => ¬P (inputWithMean P (mean P z)) t = y)
    fun t : T => ¬P (inputWithMean P (mean P z)) t = y
  have r : ((unif T).pr fun t => P (inputWithMean P (mean P z)) t = 1) = mean P z := mean_inputWithMean P z
  refine Eq.trans a ?_
  rcases F2.eq_zero_or_one y with rfl | rfl
  · have e : (fun t : T => ¬P (inputWithMean P (mean P z)) t = 0) = fun t => P (inputWithMean P (mean P z)) t = 1 :=
      funext fun t => propext ((show ∀ c : F2, ¬c = 0 ↔ c = 1 by decide) _)
    rw [e, r, ite_eq_right (by decide)]; ring
  · rw [Law.pr_not, r, ite_eq_left rfl]; ring

/-- The mean that the key x predicts for the output of a sample with the positions a. -/
def meanAt (P : V k → T → F2) (x : Key u) (a : Hyperedge u k) : ℝ := mean P fun l => x (a l)

/-- A sample made with the key x counts against the candidate x'. Here o consists of the sample and the two coins for
its score. -/
def CountsAgainst (P : V k → T → F2) (x x' : Key u) (o : (Hyperedge u k × T) × T × T) : Prop :=
  ptSc P (meanAt P x' o.1.1) (P (fun l => x (o.1.1 l)) o.1.2) o.2

/-- A sample counts against x' with a probability that is the variance of the output plus the squared error of the mean
that x' predicts, averaged over the positions. -/
theorem pr_countsAgainst (P : V k → T → F2) (x x' : Key u) :
    (unif ((Hyperedge u k × T) × T × T)).pr (CountsAgainst P x x') =
    (unif (Hyperedge u k)).ex fun a => 1 / 4 - (meanAt P x a - 1 / 2) ^ 2 + (meanAt P x a - meanAt P x' a) ^ 2 := by
  rw [pr_unif_prod, ex_unif_pair]
  refine congrArg _ (funext fun a => ?_)
  have e (t : T) : ((unif (T × T)).pr fun θ => CountsAgainst P x x' ((a, t), θ)) =
      meanAt P x' a ^ 2 + (1 - 2 * meanAt P x' a) * if P (fun l => x (a l)) t = 1 then 1 else 0 :=
    pt_sc P (fun l => x' (a l)) (P (fun l => x (a l)) t)
  rw [funext e, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  show _ + _ * meanAt P x a = _
  ring

/-- A sample with a uniform output counts against every candidate with probability at least 1/4. -/
theorem uniform_output_counts_against (P : V k → T → F2) (x : Key u) :
    1 / 4 ≤ (unif ((Hyperedge u k × F2) × T × T)).pr fun o => ptSc P (meanAt P x o.1.1) o.1.2 o.2 := by
  rw [pr_unif_prod, ex_unif_pair]
  refine Law.const_le_ex _ fun a => ?_
  have e (y : F2) : ((unif (T × T)).pr fun θ => ptSc P (meanAt P x ((a, y), θ).1.1) ((a, y), θ).1.2 ((a, y), θ).2) =
      meanAt P x a ^ 2 + (1 - 2 * meanAt P x a) * if y = 1 then 1 else 0 := pt_sc P (fun l => x (a l)) y
  rw [funext e, ex_unif_F2, ite_eq_right (by decide), ite_eq_left rfl]
  have := sq_nonneg (meanAt P x a - 1 / 2)
  have e2 : (meanAt P x a - 1 / 2) ^ 2 = meanAt P x a ^ 2 - meanAt P x a + 1 / 4 := by ring
  linarith

/-- Means are multiples of 1/|T|, where T is the type of the coin, so two different means are at least that far
apart. -/
theorem pt_gap (P : V k → T → F2) {z z' : V k} (h : mean P z ≠ mean P z') :
    1 / (Nat.card T : ℝ) ^ 2 ≤ (mean P z - mean P z') ^ 2 := by
  have := Fintype.ofFinite T
  have c0 : (0 : ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  have e (z : V k) : ∃ n : ℕ, mean P z = n / Fintype.card T := ⟨_, pr_unif T _⟩
  obtain ⟨a, ha⟩ := e z
  obtain ⟨c, hc⟩ := e z'
  rw [ha, hc] at h ⊢
  rw [Nat.card_eq_fintype_card, ← sub_div, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have ne : a ≠ c := fun q => h (by rw [q])
  rcases (by omega : a + 1 ≤ c ∨ c + 1 ≤ a) with l | l
  · have l' : (a : ℝ) + 1 ≤ c := by exact_mod_cast l
    have := sq_nonneg ((a : ℝ) - c + 1)
    have e2 : ((a : ℝ) - c + 1) ^ 2 = ((a : ℝ) - c) ^ 2 + 2 * (a - c) + 1 := by ring
    linarith
  · have l' : (c : ℝ) + 1 ≤ a := by exact_mod_cast l
    have := sq_nonneg ((a : ℝ) - c - 1)
    have e2 : ((a : ℝ) - c - 1) ^ 2 = ((a : ℝ) - c) ^ 2 - 2 * (a - c) + 1 := by ring
    linarith

/-- If x and x' predict different means on a fraction 1/Q of the tuples, then on 4 |T|⁴ Q B samples the key x has the
lower score, except with probability 2^-B. -/
theorem key_beats_candidate (P : V k → T → F2) (x x' : Key u) (n B : ℕ) (Q : ℝ) (Q0 : 0 < Q)
    (hp : 1 / Q ≤ (unif (Hyperedge u k)).pr fun a => meanAt P x a ≠ meanAt P x' a)
    (hn : 4 * (Nat.card T : ℝ) ^ 4 * Q * B ≤ n) :
    ((unif (Fin n → (Hyperedge u k × T) × T × T)).pr fun ω =>
      ptNum (fun r => CountsAgainst P x x' (ω r)) ≤ ptNum fun r => CountsAgainst P x x (ω r)) ≤ 1 / 2 ^ B := by
  have c0 : (0 : ℝ) < Nat.card T := Nat.cast_pos.2 Nat.card_pos
  refine pt_tail n B _ _ (1 / (Nat.card T : ℝ) ^ 2 / 2)
    ((unif (Hyperedge u k)).pr fun a => meanAt P x a ≠ meanAt P x' a) (by positivity) ?_ ?_ ?_
  -- A sample can count against only one of the two if their means differ.
  · rw [← pr_unif_fst (Ω := Hyperedge u k) (Ξ := T), ← pr_unif_fst (Ω := Hyperedge u k × T) (Ξ := T × T)]
    refine Law.pr_mono _ fun o ho e => ho.2 ?_
    have := ho.1
    unfold CountsAgainst at this ⊢
    rw [e]; exact this
  -- Where the means differ, it is more likely by 1/|T|² to count against x'.
  · rw [pr_countsAgainst, pr_countsAgainst, ← Law.ex_sub, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun a => ?_
    have z : (meanAt P x a - meanAt P x a) ^ 2 = 0 := by ring
    split_ifs with h
    · have : 1 / (Nat.card T : ℝ) ^ 2 ≤ (meanAt P x a - meanAt P x' a) ^ 2 := pt_gap P h
      linarith
    · have := sq_nonneg (meanAt P x a - meanAt P x' a)
      linarith
  -- There are enough samples for the Chernoff bound.
  · have e : (B : ℝ) = (4 * (Nat.card T : ℝ) ^ 4 * Q * B) * ((1 / (Nat.card T : ℝ) ^ 2 / 2) ^ 2 * (1 / Q)) := by
      field_simp
      ring
    refine e.trans_le (mul_le_mul hn (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity))

end NoisyPredicate
