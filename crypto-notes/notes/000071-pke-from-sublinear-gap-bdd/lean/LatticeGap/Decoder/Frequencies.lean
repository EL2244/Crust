import LatticeGap.Definitions.Algorithms
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding
/-!
# Reading parities from frequencies (Proposition 9.4)

For each setting `c`, the distinguisher accepts with a probability that depends only on the parity that was asked about,
and for some setting it does depend on it. The zero query has parity 0. So a parity is 1 exactly if, for some setting,
its frequency of acceptance differs from that of the zero query. This comparison takes the place of the paper's bit `θ`.
-/
noncomputable section
namespace LatticeGap
open Complexity Finset Real

variable {ι C : Type} [Fintype ι] [Fintype C] {N M : ℕ}

/-- The share of ones among some answers. -/
def frequency (answers : Fin N → F2) : ℚ := (#{i | answers i = 1} : ℕ) / (N : ℚ)

/-- The parities that the answers suggest. The index `none` stands for the zero query, and `1 / M` is the accuracy. -/
def readParities (M : ℕ) (answers : (Option ι × C) × Fin N → F2) (a : ι) : F2 :=
  if ∃ c, 4 / (M : ℚ) ≤ |frequency (fun i => answers ((some a, c), i)) - frequency fun i => answers ((none, c), i)|
  then 1 else 0

/-- If all frequencies are accurate, all parities are read correctly. -/
theorem readParities_eq {answers : (Option ι × C) × Fin N → F2} {accepts : C → F2 → ℝ} {parity : ι → F2}
    (accurate : ∀ o c, |(frequency fun i => answers ((o, c), i) : ℚ) - accepts c (o.elim 0 parity)| < 2 * (1 / M))
    (notices : ∃ c, 8 * (1 / M) ≤ |accepts c 0 - accepts c 1|) : readParities M answers = parity := funext fun a => by
  have asked (c) := abs_lt.1 (accurate (some a) c)
  have zero (c) := abs_lt.1 (accurate none c)
  simp only [readParities, ← Rat.cast_le (K := ℝ), Option.elim] at asked zero ⊢
  push_cast
  rw [← mul_one_div]
  obtain h | h : parity a = 0 ∨ parity a = 1 := by generalize parity a = σ; revert σ; decide
  all_goals rw [h] at asked ⊢
  · refine ite_eq_right fun ⟨c, far⟩ => ?_
    rcases le_abs.1 far with _ | _ <;> linarith [(asked c).1, (asked c).2, (zero c).1, (zero c).2]
  · obtain ⟨c, far⟩ := notices
    refine ite_eq_left ⟨c, le_abs.2 ((le_abs.1 far).symm.imp (fun _ => ?_) fun _ => ?_)⟩ <;>
      linarith [(asked c).1, (asked c).2, (zero c).1, (zero c).2]

/-- With enough repetitions, the parities are read correctly except with probability `2 ^ (-κ)`. -/
theorem pr_readParities_ne_le {test : Option ι × C → Law F2} {accepts : C → F2 → ℝ} {parity : ι → F2} {κ : ℕ}
    (pos : 0 < M) (many : M ^ 2 * (Fintype.card (Option ι × C) + 1 + κ) ≤ N)
    (close : ∀ o c, |(test (o, c)).pr (· = 1) - accepts c (o.elim 0 parity)| ≤ 1 / M)
    (notices : ∃ c, 8 * (1 / M) ≤ |accepts c 0 - accepts c 1|) :
    ((Law.pi fun i : (Option ι × C) × Fin N => test i.1).map (readParities M)).pr (· ≠ parity) ≤ 1 / 2 ^ κ := by
  let bad (j : Option ι × C) (answers : Fin N → F2) := 1 / M ≤ |(frequency answers : ℚ) - (test j).pr (· = 1)|
  have hoeffding (j) : ((test j).iid (Fin N)).pr (bad j) ≤ 2 * exp (-(2 * N * (1 / M) ^ 2)) := by
    simpa only [bad, frequency, Rat.cast_div, Rat.cast_natCast, Fintype.card_fin] using
      (test j).hoeffding_frequency (Fin N) (ε := 1 / M) (· = 1) (by positivity)
  rw [Law.pi_uncurry, Law.pr_map, Law.pr_map]
  calc _ ≤ (Law.pi fun j => (test j).iid (Fin N)).pr fun answers => ∃ j, bad j (answers j) := by
        refine Law.pr_mono _ fun answers wrong => by_contra fun good => wrong (readParities_eq (fun o c => ?_) notices)
        linarith [not_le.1 (not_exists.1 good (o, c)), close o c,
          abs_sub_le ((frequency (answers (o, c)) : ℚ) : ℝ) ((test (o, c)).pr (· = 1)) (accepts c (o.elim 0 parity))]
    _ ≤ Fintype.card (Option ι × C) * (2 * exp (-(2 * N * (1 / M) ^ 2))) :=
        Law.pr_exists_le_card_mul_const _ fun j =>
          (Law.pr_pi_apply (fun j => (test j).iid (Fin N)) j (bad j)).trans_le (hoeffding j)
    _ ≤ 1 / 2 ^ κ := by
        generalize Fintype.card (Option ι × C) = K at many
        have exponent : ((K + 1 + κ : ℕ) : ℝ) ≤ N * (1 / M) ^ 2 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
          exact_mod_cast many
        have power : (2 : ℝ) ^ (K + 1 + κ) ≤ exp (2 * N * (1 / M) ^ 2) :=
          calc _ ≤ exp 1 ^ (K + 1 + κ) := by gcongr; linarith [add_one_le_exp 1]
            _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith [(K + 1 + κ).cast_nonneg (α := ℝ)]
        rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity), one_mul]
        refine le_trans ?_ power
        rw [pow_add, pow_succ]
        gcongr
        exact_mod_cast Nat.lt_two_pow_self.le

end LatticeGap
