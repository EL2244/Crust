import Shared.Cryptography.Definitions.Attackers
import Shared.Probability.Concentration.HammingBall
import SparseSearchToDecision.Vote

/-!
# A random selection of positions is often lucky (Lemma 8.3)

The test works only for a fraction `1 / T` of the keys of `2 n` bits. Select `2 n` positions at random from a string of
`3 n` bits. If that string is nearly balanced, then the selection is one of the good keys with probability
`1 / T ^ O(1)`.

The selection depends on the string only through its weight. So the string may as well be uniform among those of its
weight. It then shows a given nearly balanced key at the selected positions as soon as the other `n` bits make up the
weight, which is not too unlikely.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {n T : ℕ} {Λ : ℝ}

/-! ## Nearly balanced strings -/

/-- The number of zeros minus the number of ones. -/
def imbalance (x : α → F2) : ℝ := ∑ v, bitSign (x v)

/-- The weight of `x` differs from `3 n / 2` by `O(√(n log T))`. -/
def NearlyBalanced (T : ℕ) (x : Str (3 * n)) : Prop := imbalance x ^ 2 ≤ 72 * n * Real.log T

theorem imbalance_eq (x : α → F2) : imbalance x = Fintype.card α - 2 * hammingNorm x := by
  have each (v : α) : bitSign (x v) = 1 - 2 * if x v ≠ 0 then (1 : ℝ) else 0 := by
    obtain h | h := F2.eq_zero_or_one (x v) <;> norm_num [h]
  simp only [imbalance, each, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_one, hammingNorm]

/-- By Hoeffding's inequality, a uniform string is rarely far from balanced. -/
theorem pr_imbalanced_le [NeZero n] (two : 2 ≤ T) :
    ((unif (Str n)).pr fun x => 8 * n * Real.log T < imbalance x ^ 2) ≤ 1 / (4 * T) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have two' : (2 : ℝ) ≤ T := mod_cast two
  have log_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [unif_fun]
  calc _ ≤ ((unif F2).iid (Fin n)).pr fun x => √(8 * n * Real.log T) ≤ |∑ v, bitSign (x v)| :=
        Law.pr_mono _ fun x far => (Real.sqrt_le_sqrt far.le).trans_eq (Real.sqrt_sq_eq_abs _)
    _ ≤ 2 * Real.exp (-(√(8 * n * Real.log T) ^ 2 / (2 * n))) :=
        Law.hoeffding_centered_abs (c := fun _ => 1) (fun _ : Fin n => unif F2) univ (fun _ => bitSign)
          (fun _ _ => ex_unif_bitSign) (fun _ _ b => (abs_bitSign b).le) (by simp) (Real.sqrt_nonneg _)
    _ = 2 * Real.exp (-Real.log (T ^ 4)) := by
        rw [Real.sq_sqrt (by positivity), Real.log_pow]
        congr 3
        field_simp
        ring
    _ = 2 / (T ^ 3 * T) := by rw [Real.exp_neg, Real.exp_log (by positivity), ← pow_succ, div_eq_mul_inv]
    _ ≤ 2 / (2 ^ 3 * T) := by gcongr
    _ = 1 / (4 * T) := by field_simp; ring

/-! ## Making up the weight -/

/-- The standard lower bound on a binomial coefficient near the middle. -/
theorem le_mass_binomial_half {j : ℕ} (pos : 0 < n) (le : j ≤ n) :
    Real.exp (-((n - 2 * j) ^ 2 / n)) / (n + 1) ≤ (binomial n (1 / 2)).mass j := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have p_nonneg : (0 : ℝ) ≤ j / n := by positivity
  have p_le : (j / n : ℝ) ≤ 1 := (div_le_one n_pos).2 (mod_cast le)
  have tangent (p : ℝ) : p ≤ 1 / 2 * Real.exp (2 * p - 1) := by linarith [Real.add_one_le_exp (2 * p - 1)]
  have exponent : j * (2 * (j / n) - 1) + (n - j : ℕ) * (2 * (1 - j / n) - 1) = ((n - 2 * j) ^ 2 / n : ℝ) := by
    rw [Nat.cast_sub le]
    field_simp
    ring
  rw [Real.exp_neg, div_eq_mul_inv, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc ((n : ℝ) + 1)⁻¹ ≤ n.choose j * ((j / n) ^ j * (1 - j / n) ^ (n - j)) :=
        (inv_le_mass_binomial_mean le).trans_eq (mass_binomial p_nonneg p_le n j)
    _ ≤ n.choose j * ((1 / 2 * Real.exp (2 * (j / n) - 1)) ^ j *
          (1 / 2 * Real.exp (2 * (1 - j / n) - 1)) ^ (n - j)) := by
        have := sub_nonneg.2 p_le
        gcongr _ * (?_ ^ j * ?_ ^ (n - j)) <;> exact tangent _
    _ = _ := by
        rw [mass_binomial (by norm_num) (by norm_num), ← exponent, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          mul_pow, mul_pow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        ac_rfl

/-- If two strings have nearly the same imbalance, then uniform bits often make up the difference. -/
theorem le_pr_makes_up (pos : 0 < n) (rest : Fintype.card γ = n) (total : Fintype.card β = Fintype.card α + n)
    (small : Λ ≤ n) {X : α → F2} {x : β → F2} (near : (imbalance x - imbalance X) ^ 2 ≤ Λ * n) :
    Real.exp (-Λ) / (n + 1) ≤ (unif (γ → F2)).pr fun R => imbalance X + imbalance R = imbalance x := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have difference : imbalance x - imbalance X = n - 2 * (hammingNorm x - hammingNorm X) := by
    rw [imbalance_eq, imbalance_eq, total, Nat.cast_add]
    ring
  obtain ⟨lower, upper⟩ := abs_le_of_sq_le_sq' (near.trans ((mul_le_mul_of_nonneg_right small n_pos.le).trans_eq
    (sq _).symm)) n_pos.le
  obtain ⟨j, weight⟩ := Nat.exists_eq_add_of_le
    (Nat.cast_le.1 (by linarith : (hammingNorm X : ℝ) ≤ hammingNorm x))
  rw [weight, Nat.cast_add, add_sub_cancel_left] at difference
  calc _ ≤ Real.exp (-((n - 2 * j) ^ 2 / n)) / (n + 1) := by
        gcongr
        rwa [div_le_iff₀ n_pos, ← difference]
    _ ≤ (binomial n (1 / 2)).mass j := le_mass_binomial_half pos (Nat.cast_le.1 (by linarith : (j : ℝ) ≤ n))
    _ ≤ _ := by
        rw [← rest, ← law_hammingNorm]
        refine (unif (γ → F2)).pr_mono (E := fun R => hammingNorm R = j) fun R right => ?_
        rw [imbalance_eq R, rest, right]
        linarith

/-- A uniform string often shows a good key at the positions `ι`, and has the weight of `x`. -/
theorem le_pr_good_and_same_weight (pos : 0 < n) (total : Fintype.card β = Fintype.card α + n) (small : Λ ≤ n)
    (good : (α → F2) → Prop) (x : β → F2) (ι : α ↪ β) :
    ((unif (α → F2)).pr fun X => good X ∧ (imbalance x - imbalance X) ^ 2 ≤ Λ * n) * (Real.exp (-Λ) / (n + 1)) ≤
      (unif (β → F2)).pr fun y => good (y ∘ ι) ∧ imbalance y = imbalance x := by
  classical
  obtain ⟨γ, _, e, left⟩ : ∃ (γ : Type) (_ : Fintype γ) (e : α ⊕ γ ≃ β), ∀ a, ι a = e (.inl a) :=
    ⟨{v // v ∉ Set.range ι}, inferInstance,
      ((Equiv.ofInjective ι ι.injective).sumCongr (.refl _)).trans (Equiv.sumCompl (· ∈ Set.range ι)), fun _ => rfl⟩
  have rest : Fintype.card γ = n := by simpa [total] using Fintype.card_congr e
  have split : unif (β → F2) = (unif (α → F2)).bind fun X => (unif (γ → F2)).map fun R => Sum.elim X R ∘ e.symm := by
    simp only [unif_fun, Law.iid]
    rw [← Law.pi_map_comp (fun _ : α ⊕ γ => unif F2) e.symm.injective, Law.pi_sumElim]
    rfl
  rw [split, Law.pr_bind, ← ex_ind, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun X => ?_
  by_cases h : good X ∧ (imbalance x - imbalance X) ^ 2 ≤ Λ * n
  · rw [ind_pos h, one_mul, Law.pr_map]
    refine (le_pr_makes_up pos rest total small h.2).trans (Law.pr_mono _ fun R sum => ⟨?_, ?_⟩)
    · simpa [comp_def, left] using h.1
    · exact ((e.symm.sum_comp fun v => bitSign (Sum.elim X R v)).trans (Fintype.sum_sum_type _)).trans sum
  · rw [ind_neg h, zero_mul]
    exact Law.pr_nonneg _ _

/-! ## Random selections -/

/-- Strings of the same weight are rearrangements of each other, so a random selection does not tell them apart. -/
theorem pr_selection_congr [Nonempty β] [Nonempty (α ↪ β)] (good : (α → F2) → Prop) {x y : β → F2}
    (same : imbalance y = imbalance x) :
    ((unif (α ↪ β)).pr fun ι => good (y ∘ ι)) = (unif (α ↪ β)).pr fun ι => good (x ∘ ι) := by
  have mean (x : β → F2) : meanSign (law x) = imbalance x / Fintype.card β := ex_unif β _
  obtain ⟨σ, rearranges⟩ := exists_perm_of_law_eq (X := y) (Y := x) (meanSign_injective (by rw [mean, mean, same]))
  rw [← funext rearranges]
  exact pr_unif_equiv (Equiv.embeddingCongr (.refl α) σ) fun ι => good (x ∘ ι)

instance : Nonempty (Fin (2 * n) ↪ Fin (3 * n)) :=
  Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin]; omega)

/-- Most of the good keys have nearly the same imbalance as a nearly balanced string. -/
theorem le_pr_good_and_near [NeZero n] (two : 2 ≤ T) {good : Str (2 * n) → Prop}
    (dense : 1 / T ≤ (unif (Str (2 * n))).pr good) {x : Str (3 * n)} (balanced : NearlyBalanced T x) :
    1 / (2 * T) ≤ (unif (Str (2 * n))).pr fun X => good X ∧ (imbalance x - imbalance X) ^ 2 ≤ 176 * Real.log T * n := by
  have rare := pr_imbalanced_le (n := 2 * n) two
  have cases := (unif (Str (2 * n))).pr_le_add (E := good)
    (F := fun X => 8 * (2 * n : ℕ) * Real.log T < imbalance X ^ 2)
    (G := fun X => good X ∧ (imbalance x - imbalance X) ^ 2 ≤ 176 * Real.log T * n)
    fun X hX => (lt_or_ge _ _).imp_right fun typical => ⟨hX, by
      rw [NearlyBalanced] at balanced
      push_cast at typical
      linarith [sq_nonneg (imbalance x + imbalance X)]⟩
  have nonneg : (0 : ℝ) ≤ 1 / T := by positivity
  rw [← one_div_mul_one_div] at rare ⊢
  linarith

/-- **Lemma 8.3.** If a fraction `1 / T` of the keys of `2 n` bits are good, then a random selection from a nearly
balanced string of `3 n` bits is good with probability `1 / T ^ O(1)`. -/
theorem le_pr_selection_good [NeZero n] (n_lt : n < T) (T_le : T ^ 176 ≤ 2 ^ n) {good : Str (2 * n) → Prop}
    (dense : 1 / T ≤ (unif (Str (2 * n))).pr good) {x : Str (3 * n)} (balanced : NearlyBalanced T x) :
    1 / T ^ 179 ≤ (unif (Fin (2 * n) ↪ Fin (3 * n))).pr fun ι => good (x ∘ ι) := by
  have n_pos := NeZero.pos n
  have two : (2 : ℝ) ≤ T := mod_cast (by omega : 2 ≤ T)
  have n_lt' : (n + 1 : ℝ) ≤ T := mod_cast n_lt
  have log_pow : 176 * Real.log T = Real.log (T ^ 176) := by rw [Real.log_pow, Nat.cast_ofNat]
  have small : 176 * Real.log T ≤ n :=
    calc _ ≤ Real.log (2 ^ n) := log_pow ▸ Real.log_le_log (by positivity) (mod_cast T_le)
      _ ≤ n * 1 := by rw [Real.log_pow]; gcongr; linarith [Real.log_le_sub_one_of_pos two_pos]
      _ = n := mul_one _
  have each (ι : Fin (2 * n) ↪ Fin (3 * n)) :
      1 / T ^ 179 ≤ (unif (Str (3 * n))).pr fun y => good (y ∘ ι) ∧ imbalance y = imbalance x :=
    calc (1 / T ^ 179 : ℝ) = 1 / (T * T) * (Real.exp (-(176 * Real.log T)) / T) := by
          rw [log_pow, Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
      _ ≤ 1 / (2 * T) * (Real.exp (-(176 * Real.log T)) / (n + 1)) := by gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_pr_good_and_near (by omega) dense balanced) (by positivity)).trans
          (le_pr_good_and_same_weight n_pos (by simp only [Fintype.card_fin]; omega) small good x ι)
  calc _ ≤ (unif (Fin (2 * n) ↪ Fin (3 * n))).ex fun ι =>
          (unif (Str (3 * n))).ex fun y => ind (good (y ∘ ι) ∧ imbalance y = imbalance x) := Law.const_le_ex _ each
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine Law.ex_le_const _ fun y => ?_
        by_cases same : imbalance y = imbalance x
        · simpa only [same, and_true, ex_ind] using (pr_selection_congr good same).le
        · simpa only [same, and_false, ind_false, Law.ex_const] using Law.pr_nonneg _ _

end SparseSearchToDecision.Recovery
