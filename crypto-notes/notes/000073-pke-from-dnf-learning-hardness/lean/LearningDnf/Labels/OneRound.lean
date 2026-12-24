import LearningDnf.Labels.Voters

/-! # One round of boosting lowers the potential

The potential is the mean amount by which the margin falls short of a random threshold, and the density is the probability
that a trial is accepted. If the density is not tiny, the accepted examples have a smooth distribution, on which the weak
learner does better than guessing. If it is tiny, the voter almost never gets its examples, and then does no harm. -/

noncomputable section
namespace LearningDnf.Boosting
open Pke Finset Chance

/-- Here d is the density and c the weak learner's correlation with the labels. -/
theorem gain_bound {n s k : ℕ} {d c : ℝ} (n_pos : 0 < n) (s_pos : 0 < s) (two : 2 ≤ k) (log : 2 * s ≤ 2 ^ k) (nonneg : 0 ≤ d)
    (le_one : d ≤ 1) (worst : -1 ≤ c) (weak : 1 ≤ 2 * n * d → 1 / s ≤ c) :
    (d - k / n) / (2 * s) ≤ d * ((1 - (1 - d) ^ n) ^ s * c) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 n_pos
  have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 s_pos
  have two : (2 : ℝ) ≤ k := by exact_mod_cast two
  have empty_le : (1 - d) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have filled_nonneg : 0 ≤ (1 - (1 - d) ^ n) ^ s := pow_nonneg (by linarith) s
  have halve : (d - k / n) / (2 * s) = (d - k / n) / 2 * (1 / s) := by field_simp
  have inv_pos : (0 : ℝ) < 1 / s := by positivity
  rw [halve]
  rcases lt_or_ge (2 * n * d) 1 with tiny | smooth
  · have slot : 1 - (1 - d) ^ n ≤ 1 / 2 := by
      have := one_add_mul_le_pow (a := -d) (by linarith) n
      rw [← sub_eq_add_neg] at this
      linarith
    have rarely : (1 - (1 - d) ^ n) ^ s ≤ 1 / s := (pow_le_pow_left₀ (by linarith) slot s).trans <| by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le s_pos (by exact_mod_cast Nat.lt_two_pow_self.le)
    have far : 3 * d ≤ k / n := (le_div_iff₀ n_pos).2 (by linarith)
    have harm : -(1 / s) ≤ (1 - (1 - d) ^ n) ^ s * c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left harm nonneg, mul_le_mul_of_nonneg_right far inv_pos.le]
  rcases le_total d (k / n) with small | large
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) inv_pos.le).trans
      (mul_nonneg nonneg (mul_nonneg filled_nonneg (inv_pos.le.trans (weak smooth))))
  · have slot : (1 - d) ^ n ≤ 1 / (2 * s) := (missed_le (k := k) le_one (by linarith [(div_le_iff₀ n_pos).1 large])).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast log))
    have usually : 1 / 2 ≤ (1 - (1 - d) ^ n) ^ s := by
      have := one_add_mul_le_pow (a := -(1 - d) ^ n) (by linarith) s
      rw [← sub_eq_add_neg] at this
      linarith [(le_div_iff₀ (by positivity)).1 slot]
    have help := mul_le_mul usually (weak smooth) inv_pos.le filled_nonneg
    have : (0 : ℝ) ≤ k / n * (1 / s) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left help nonneg]

variable {N s n : ℕ} (W : Learner N (Fin s) s) (τ : Target N) (H : ℕ) [NeZero H] (m : Example N → ℤ)

/-- All that is drawn in one round: the weak learner's coins, the trials, and the random vote. -/
abbrev Round (n : ℕ) : Type := W.Ω × (Fin s → Fin n → Fin H × τ.Ξ) × F2

abbrev drawTrial (q : Fin H × τ.Ξ) : F2 × Example N := trial m q.1 (τ.sample q.2)

/-- The vote of the voter that is trained against the margins m. -/
def newVote (a : Round W τ H n) : V N → F2 := vote W (a.1, a.2.2) (collect fun r j => drawTrial τ H m (a.2.1 r j))

def density : ℝ := (unif (Fin H × τ.Ξ)).pr fun q => (drawTrial τ H m q).1 = 1

def potential : ℝ := (unif (Fin H × τ.Ξ)).ex fun q => ((max 0 ((q.1 : ℕ) - m (τ.sample q.2)) : ℤ) : ℝ)

/-- The weighted agreement of a vote with the labels. -/
def gain (h : V N → F2) : ℝ := (unif (Fin H × τ.Ξ)).ex fun q =>
  if (drawTrial τ H m q).1 = 1 then (agreement (h (τ.point q.2)) (τ.f (τ.point q.2)) : ℝ) else 0

theorem accepted_iff {m : Example N → ℤ} {θ : ℕ} {e : Example N} : (trial m θ e).1 = 1 ↔ m e ≤ θ := by
  by_cases h : m e ≤ θ <;> simp [trial, h]

/-- A vote lowers the potential by its gain, except where the margin equals the threshold. -/
theorem potential_add_vote (h : V N → F2) :
    potential τ H (fun e => agreement (h e.1) e.2 + m e) ≤ potential τ H m - gain τ H m h + 1 / H := by
  have ties : ((unif (Fin H × τ.Ξ)).pr fun q => m (τ.sample q.2) = (q.1 : ℕ)) ≤ 1 / H := by
    refine IsPart.pr_le (get := Prod.fst) (set := fun q θ => (θ, q.2)) {} fun q => ?_
    rw [pr_unif, Fintype.card_fin]
    refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => ?_)) H.cast_nonneg
    exact Fin.ext (Int.ofNat_inj.1 ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2))
  refine le_trans ?_ (add_le_add le_rfl ties)
  rw [potential, potential, gain, Law.pr_eq, ← Law.ex_sub, ← Law.ex_add]
  refine Law.ex_mono _ fun q => ?_
  have step (θ μ : ℤ) (a b : F2) : max 0 (θ - (agreement a b + μ)) ≤
      max 0 (θ - μ) - (if μ ≤ θ then agreement a b else 0) + if μ = θ then 1 else 0 := by
    unfold agreement
    split_ifs <;> omega
  refine (Int.cast_le.2 (step (q.1 : ℕ) (m (τ.sample q.2)) (h (τ.point q.2)) (τ.f (τ.point q.2)))).trans_eq ?_
  simp only [accepted_iff, Int.cast_add, Int.cast_sub, apply_ite (Int.cast (R := ℝ)), Int.cast_zero, Int.cast_one]

section Accepted
variable [Nonempty {q // (drawTrial τ H m q).1 = 1}]

/-- The distribution of the accepted examples. -/
abbrev reweighted : Target N := ⟨τ.f, .of {q // (drawTrial τ H m q).1 = 1}, fun q => τ.point q.1.2⟩

theorem reweighted_smooth {B : ℕ} (dense : 1 ≤ B * density τ H m) : (reweighted τ H m).Reweights τ B := by
  classical
  refine ⟨rfl, fun E => ?_⟩
  have part : density τ H m * (law (reweighted τ H m).point).pr E ≤ (law τ.point).pr E := by
    rw [pr_law τ.point, ← pr_unif_snd (Ξ := Fin H), Law.pr_eq, Law.pr_eq]
    refine (ex_ite_eq (fun q => (drawTrial τ H m q).1 = 1) fun q => if E (τ.point q.2) then 1 else 0).symm.trans_le ?_
    exact Law.ex_mono _ fun q => by split_ifs <;> norm_num
  nlinarith [mul_le_mul_of_nonneg_left part (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_right dense ((law (reweighted τ H m).point).pr_nonneg E)]

/-- The expected gain is the density, times the chance of getting the examples, times the weak learner's correlation. -/
theorem ex_gain : ((unif (Round W τ H n)).ex fun a => gain τ H m (newVote W τ H m a)) =
    density τ H m * ((1 - (1 - density τ H m) ^ n) ^ s * (1 - 2 * W.error (reweighted τ H m))) := by
  let error (h : V N → F2) := (unif {q // (drawTrial τ H m q).1 = 1}).pr fun q => h (τ.point q.1.2) ≠ τ.f (τ.point q.1.2)
  have gain_eq (h : V N → F2) : gain τ H m h = density τ H m * (1 - 2 * error h) := by
    have each (a b : F2) : (agreement a b : ℝ) = 1 - 2 * if a ≠ b then 1 else 0 := by
      by_cases same : a = b <;> norm_num [agreement, same]
    rw [gain, ex_ite_eq]
    simp only [each, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    rfl
  have random_vote (ω : W.Ω) (v : Voter N s) : ((unif F2).ex fun b => 1 - 2 * error (vote W (ω, b) v)) =
      if v.1 = 1 then 1 - 2 * error fun x => W.predict ω (v.2, x) else 0 := by
    have flip : ∀ y : F2, 1 ≠ y ↔ ¬0 ≠ y := by decide
    have : error (fun _ => 1) = 1 - error fun _ => 0 := (pr_congr _ fun _ => flip _).trans (Law.pr_not _ _)
    unfold vote
    by_cases filled : v.1 = 1
    · simp only [filled, ite_true, Law.ex_const]
    · simp only [filled, ite_false, ex_unif_F2]
      linarith
  have given (ω : W.Ω) : ((unif ((Fin s → Fin n → Fin H × τ.Ξ) × F2)).ex fun a => 1 - 2 * error (newVote W τ H m (ω, a))) =
      (1 - (1 - density τ H m) ^ n) ^ s * (1 - 2 * (reweighted τ H m).error (W.predict ω)) := by
    rw [ex_unif_pair]
    simp only [newVote, random_vote]
    rw [ex_collect (drawTrial τ H m) fun E => 1 - 2 * error fun x => W.predict ω (E, x), Law.ex_sub, Law.ex_const,
      Law.ex_const_mul]
    rfl
  simp only [gain_eq]
  rw [Law.ex_const_mul, ex_unif_pair, ex_congr _ given, Law.ex_const_mul, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
  rfl

end Accepted

/-- **One round.** If the weak learner has an edge on every smooth distribution, the potential falls in proportion to the
density. -/
theorem potential_falls {k : ℕ} (n_pos : 0 < n) (s_pos : 0 < s) (two : 2 ≤ k) (log : 2 * s ≤ 2 ^ k)
    (weak : ∀ τ' : Target N, τ'.Reweights τ (2 * n) → 1 / s ≤ 1 - 2 * W.error τ') :
    ((unif (Round W τ H n)).ex fun a => potential τ H fun e => agreement (newVote W τ H m a e.1) e.2 + m e) ≤
      potential τ H m - (density τ H m - k / n) / (2 * s) + 1 / H := by
  have gains : (density τ H m - k / n) / (2 * s) ≤ (unif (Round W τ H n)).ex fun a => gain τ H m (newVote W τ H m a) := by
    by_cases some : Nonempty {q // (drawTrial τ H m q).1 = 1}
    · have : W.error (reweighted τ H m) ≤ 1 := Law.ex_le_const _ fun _ => Target.error_le_one _ _
      rw [ex_gain]
      exact gain_bound n_pos s_pos two log (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (by linarith)
        fun dense => weak _ (reweighted_smooth τ H m (by push_cast; exact dense))
    · have none (q) : ¬(drawTrial τ H m q).1 = 1 := fun h => some ⟨⟨q, h⟩⟩
      rw [density, pr_never _ none, zero_sub, neg_div]
      simp only [gain, none, ite_false, Law.ex_const]
      exact neg_nonpos.2 (by positivity)
  refine (Law.ex_mono _ fun a => potential_add_vote τ H m (newVote W τ H m a)).trans ?_
  rw [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const]
  linarith

end LearningDnf.Boosting
