import RandomLinearCodes.Potential.Tree
import Shared.LinearAlgebra.Binomial

/-!
# Guessing is cheaper than naming (Section 2.4, and the induction of Lemma 3.6)

In one position, each split that has a coincidence guesses a member of each agreeing part. If `a` of the `L + 1` messages
agree, then all the guesses in the tree are right with probability at least `C(L, a - 1)⁻² ≥ 4⁻ᴸ`, however the agreeing
messages are spread. So the guesses cost at most two bits per message.

The paper runs this induction on the potentials themselves. Here it is stated on its own, as the overview does, and
Lemma 3.6 follows in `Potential`.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

/-! ## Two inequalities between binomial coefficients

Think of `m j` as the size of a part, and of `a j` as the number of its members that agree. -/

section Binomials

variable {ι : Type} [DecidableEq ι] {m a : ι → ℕ}

/-- Choosing `a j` points in each part is one way of choosing `∑ a j` points. -/
theorem prod_choose_le (s : Finset ι) : ∏ j ∈ s, (m j).choose (a j) ≤ (∑ j ∈ s, m j).choose (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, sum_insert hj]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.choose_mul_choose_le_add_choose _ _ _ _)

/-- The bound on `B` in the proof of Lemma 3.6. It needs two agreeing parts, which is why a split without a coincidence
must not guess. Where the paper divides the agreeing parts into two classes, we pick two of them and use Pascal's rule for
the rest. -/
theorem prod_choose_mul_prod_choose_le [Fintype ι] (hle : ∀ j, a j ≤ m j) {i i' : ι} (hne : i ≠ i') (hi : 0 < a i)
    (hi' : 0 < a i') :
    (∏ j, (m j).choose (a j)) * ∏ j, (m j - 1).choose (a j - 1) ≤ (∑ j, m j - 1).choose (∑ j, a j - 1) ^ 2 := by
  -- `N i` counts the choices that contain a prescribed point of part `i`.
  let N (i : ι) := ∏ j, (m j - if j = i then 1 else 0).choose (a j - if j = i then 1 else 0)
  have sum_sub {f : ι → ℕ} {i : ι} (h : 0 < f i) : ∑ j, (f j - if j = i then 1 else 0) = ∑ j, f j - 1 := by
    rw [sum_tsub_distrib _ fun j _ => by split_ifs with e <;> simp [e, Nat.succ_le_of_lt h]]
    simp
  have N_le {i : ι} (hi : 0 < a i) : N i ≤ (∑ j, m j - 1).choose (∑ j, a j - 1) := by
    rw [← sum_sub hi, ← sum_sub (hi.trans_le (hle i))]
    exact prod_choose_le _
  have pascal (j : ι) : (m j - 1).choose (a j - 1) ≤ (m j).choose (a j) := by
    match m j, a j, hle j with
    | _, 0, _ => simp
    | _ + 1, _ + 1, _ => simp [Nat.choose_succ_succ]
  refine le_trans ?_ ((Nat.mul_le_mul (N_le hi) (N_le hi')).trans_eq (sq _).symm)
  simp only [N, ← prod_mul_distrib]
  refine prod_le_prod fun j _ => ?_
  split_ifs with h h'
  exacts [absurd (h.symm.trans h') hne, (mul_comm _ _).le, le_rfl, Nat.mul_le_mul_left _ (pascal j)]

end Binomials

/-! ## The cost of the guesses -/

variable {F : Type} [Field F] {k : ℕ} (A : (Fin k → F) → Prop) [DecidablePred A]

/-- `C(m - 1, a - 1)`, for a list of `m` messages of which `a` agree: the number of ways to place its coincidences. -/
def placements (S : Finset (Fin k → F)) : ℕ := (#S - 1).choose (coincidences A S)

theorem placements_pos (S : Finset (Fin k → F)) : 0 < placements A S :=
  Nat.choose_pos (Nat.sub_le_sub_right (agreeing_le A S) 1)

namespace FlagPartition

variable (P : FlagPartition F k)

/-- The probability that the guesses of one split are right: in each agreeing part, the guessed member agrees. A split
without a coincidence makes no guess. -/
def guessChance : ℝ :=
  if P.coincidencesBetween A = 0 then 1 else P.guess.pr fun x => ∀ j ∈ P.agreeingParts A, A (x j)

theorem guessChance_nonneg : 0 ≤ P.guessChance A := by
  unfold guessChance
  split_ifs
  exacts [zero_le_one, Law.pr_nonneg _ _]

/-- A guess is right with probability `a / m = C(m - 1, a - 1) / C(m, a)`. -/
theorem pr_guesses_right :
    (P.guess.pr fun x => ∀ j ∈ P.agreeingParts A, A (x j)) * (∏ j, (#(P.part j)).choose (agreeing A (P.part j)) : ℕ) =
      (∏ j, placements A (P.part j) : ℕ) := by
  have ratio {m a : ℕ} (h : a ≤ m) : (if 0 < a then (a / m : ℝ) else 1) * m.choose a = (m - 1).choose (a - 1) := by
    match m, a, h with
    | _, 0, _ => simp
    | m + 1, a + 1, _ =>
      rw [ite_eq_left a.succ_pos, div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.2 m.succ_ne_zero), ← Nat.cast_mul,
        ← Nat.cast_mul, mul_comm, ← Nat.add_one_mul_choose_eq, mul_comm]
      rfl
  rw [guess, Law.pr_pi_forall_mem _ _ fun _ => A, agreeingParts, prod_filter, Nat.cast_prod, Nat.cast_prod,
    ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [pr_unifOn]; exact ratio (agreeing_le A _)

/-- The step of the induction. A list may lose a factor `placements²` to guessing. This covers what its parts may lose,
together with the guesses of its first split. -/
theorem guessing_step :
    ((∏ j, placements A (P.part j) : ℕ) : ℝ) ^ 2 ≤ P.guessChance A * (placements A P.points : ℝ) ^ 2 := by
  unfold guessChance
  split_ifs with h
  · -- No guess is made, and all the coincidences lie inside the parts.
    have inside := P.between_add_inside A
    have sizes := P.between_add_inside fun _ => True
    rw [h, zero_add] at inside
    simp only [coincidences, agreeing, filter_true] at sizes
    have : ∏ j, placements A (P.part j) ≤ placements A P.points :=
      (prod_choose_le _).trans (inside ▸ Nat.choose_le_choose _ (by omega))
    rw [one_mul]
    exact_mod_cast Nat.pow_le_pow_left this 2
  · -- At least two parts agree.
    obtain ⟨i, hi, i', hi', hne⟩ := one_lt_card.1 (Nat.lt_of_sub_ne_zero h)
    have bound := prod_choose_mul_prod_choose_le (fun j => agreeing_le A (P.part j)) hne
      ((P.mem_agreeingParts A).1 hi) ((P.mem_agreeingParts A).1 hi')
    rw [sum_card_part, sum_agreeing_part] at bound
    rw [sq]
    nth_rewrite 1 [← P.pr_guesses_right A]
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 bound) (Law.pr_nonneg _ _)

end FlagPartition

variable [Splitting F k]

/-- **Guessing is cheap.** In one position, all the guesses in the tree are right with probability at least
`C(m - 1, a - 1)⁻²`. The splits guess independently, so this probability is a product. -/
theorem guessing_is_cheap (S : Finset (Fin k → F)) : ((placements A S : ℝ) ^ 2)⁻¹ ≤ ∏ P ∈ tree S, P.guessChance A := by
  refine tree_induction S (fun S _ => ?_) fun P ih => ?_
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (placements_pos A S)))
  · have whole : (0 : ℝ) < placements A P.points := Nat.cast_pos.2 (placements_pos A _)
    have parts : (0 : ℝ) < (∏ j, placements A (P.part j) : ℕ) := Nat.cast_pos.2 (prod_pos fun j _ => placements_pos A _)
    calc ((placements A P.points : ℝ) ^ 2)⁻¹
        ≤ P.guessChance A / ((∏ j, placements A (P.part j) : ℕ) : ℝ) ^ 2 := by
          rw [← one_div, div_le_div_iff₀ (pow_pos whole 2) (pow_pos parts 2), one_mul]
          exact P.guessing_step A
      _ = P.guessChance A * ∏ j, ((placements A (P.part j) : ℝ) ^ 2)⁻¹ := by
          rw [prod_inv_distrib, prod_pow, Nat.cast_prod, div_eq_mul_inv]
      _ ≤ ∏ Q ∈ P.subtree, Q.guessChance A := by
          rw [P.prod_subtree]
          exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => inv_nonneg.2 (sq_nonneg _)) fun j _ => ih j)
            (P.guessChance_nonneg A)

/-- The guesses in one position cost at most two bits per message. The rest of the proof uses the finer bound above. -/
theorem two_bits_per_message (S : Finset (Fin k → F)) : ((4 : ℝ) ^ (#S - 1))⁻¹ ≤ ∏ P ∈ tree S, P.guessChance A := by
  refine le_trans (inv_anti₀ (pow_pos (Nat.cast_pos.2 (placements_pos A S)) 2) ?_) (guessing_is_cheap A S)
  have : placements A S ^ 2 ≤ (2 ^ (#S - 1)) ^ 2 := Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) 2
  rw [← pow_mul, pow_mul'] at this
  exact_mod_cast this

end RandomLinearCodes
