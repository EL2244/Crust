import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev
import Shared.LinearAlgebra.Estimates

/-!
# Random queries complete many chains

Each of `m` plaintexts needs one entry in each of `r` rounds. If every round is queried at `m` random points, then about
`m (m / N) ^ r` plaintexts find all their entries. Two plaintexts never need the same entry in the same round, so they are
negatively correlated and Chebyshev's inequality applies.
-/

namespace OneKey.Known
open Finset

variable {X Ω : Type}

/-- The second moment method. -/
theorem le_pr_many_events (μ : Law Ω) (S : Finset X) (E : X → Ω → Prop) [∀ x ω, Decidable (E x ω)] {p : ℝ} {t : ℕ}
    (each : ∀ x, μ.pr (E x) = p) (pairs : ∀ x y, x ≠ y → (μ.pr fun ω => E x ω ∧ E y ω) ≤ p * p) (ht : 1 ≤ t)
    (mean : 16 * t ≤ #S * p) : 3 / 4 ≤ μ.pr fun ω => t ≤ #{x ∈ S | E x ω} := by
  have t1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  have one (x : X) : (μ.ex fun ω => if E x ω then 1 else 0) = p := (μ.pr_eq _).symm.trans (each x)
  have variance : (μ.variance fun ω => ∑ x ∈ S, if E x ω then 1 else 0) ≤ #S * p := by
    refine (μ.variance_sum_le S _ fun x _ y _ ne => ?_).trans ((sum_le_sum fun x _ =>
      (μ.variance_le_ex _ fun ω => by split_ifs <;> norm_num).trans (one x).le).trans (by simp))
    rw [one, one]
    refine le_trans (le_of_eq ?_) (pairs x y ne)
    rw [μ.pr_eq]
    exact μ.ex_congr fun ω => by by_cases hx : E x ω <;> simp [hx]
  have pos : 0 < #S * p / 2 := by linarith
  have rare := (μ.chebyshev_lower (fun ω => ∑ x ∈ S, if E x ω then 1 else 0) pos).trans
    ((div_le_iff₀ (pow_pos pos 2)).2 (variance.trans (by nlinarith)) : _ ≤ (1 / 4 : ℝ))
  rw [Law.ex_sum] at rare
  simp only [one, sum_const, nsmul_eq_mul, sum_boole] at rare
  have := (μ.pr_mono (E := fun ω => ¬t ≤ #{x ∈ S | E x ω}) fun ω few =>
    le_trans (Nat.cast_le.2 (not_le.1 few).le) (by linarith)).trans rare
  rw [Law.pr_not] at this
  linarith

variable [Fintype X] [Nonempty X] [DecidableEq X] {m r : ℕ}

theorem pr_misses (m : ℕ) (A : Finset X) :
    ((unif (Fin m → X)).pr fun L => ∀ l, L l ∉ A) = (1 - #A / Fintype.card X) ^ m := by
  rw [pr_unif_forall (· ∉ A), Law.pr_not, pr_unif_mem, Fintype.card_fin]

theorem pr_hits (m : ℕ) (x : X) : ((unif (Fin m → X)).pr fun L => ∃ l, L l = x) = 1 - (1 - 1 / Fintype.card X) ^ m := by
  have := (unif (Fin m → X)).pr_not fun L => ∀ l, L l ∉ ({x} : Finset X)
  rw [pr_misses] at this
  simpa using this

theorem pr_hits_both {x y : X} (ne : x ≠ y) :
    ((unif (Fin m → X)).pr fun L => (∃ l, L l = x) ∧ ∃ l, L l = y) ≤ (1 - (1 - 1 / Fintype.card X) ^ m) ^ 2 := by
  have either : ((unif (Fin m → X)).pr fun L => (∃ l, L l = x) ∨ ∃ l, L l = y) = 1 - (1 - 2 / Fintype.card X) ^ m := by
    have := (unif (Fin m → X)).pr_not fun L => ∀ l, L l ∉ ({x, y} : Finset X)
    rw [pr_misses, card_pair ne] at this
    simpa only [not_forall, not_not, mem_insert, mem_singleton, exists_or, Nat.cast_ofNat] using this
  have sum := (unif (Fin m → X)).pr_or_add_pr_and (fun L => ∃ l, L l = x) fun L => ∃ l, L l = y
  rw [either, pr_hits, pr_hits] at sum
  have two : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast (card_pair ne).ge.trans (card_le_univ _)
  have : (1 - 2 / Fintype.card X : ℝ) ^ m ≤ ((1 - 1 / Fintype.card X) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one (by linarith)).2 two)) ?_ m
    rw [div_eq_mul_one_div (2 : ℝ)]
    linarith [sq_nonneg (1 / Fintype.card X : ℝ)]
  linarith

/-- If the plaintext `x` needs the input `u j x` in round `j`, then at least `t` plaintexts usually find all their inputs
among the random queries `L j`. -/
theorem le_pr_many_complete (u : Fin r → Equiv.Perm X) (S : Finset X) {t : ℕ} (ht : 1 ≤ t) (few : m ≤ Fintype.card X)
    (enough : 16 * t ≤ #S * (m / (2 * Fintype.card X) : ℝ) ^ r) :
    3 / 4 ≤ (unif (Fin r → Fin m → X)).pr fun L => t ≤ #{x ∈ S | ∀ j, ∃ l, L j l = u j x} := by
  have N0 : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [unif_pi]
  refine le_pr_many_events _ S (fun x (L : Fin r → Fin m → X) => ∀ j, ∃ l, L j l = u j x)
    (p := (1 - (1 - 1 / Fintype.card X) ^ m) ^ r) (fun x => ?_) (fun x y ne => ?_) ht (enough.trans ?_)
  · rw [Law.pr_pi_forall _ fun j (L : Fin m → X) => ∃ l, L l = u j x]
    simp only [pr_hits, prod_const, card_univ, Fintype.card_fin]
  · simp only [← forall_and]
    rw [Law.pr_pi_forall _ fun j (L : Fin m → X) => (∃ l, L l = u j x) ∧ ∃ l, L l = u j y]
    refine (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun j _ => pr_hits_both ((u j).injective.ne ne)).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, sq, mul_pow]
  · have := Real.one_sub_pow_le_one_sub_half (n := m) (one_div_pos.2 N0).le
      (by rw [mul_one_div, div_le_one N0]; exact Nat.cast_le.2 few)
    gcongr _ * ?_ ^ r
    exact le_trans (le_of_eq (by ring)) (le_sub_comm.1 this)

end OneKey.Known
