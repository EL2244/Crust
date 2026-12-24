import RandomLinearCodes.Statements
import Shared.Probability.Basic
import Shared.Probability.Concentration.Moments

/-!
# A completely random code attains both bounds

When the codewords are independent, a union bound over the lists and the received words is enough, and coincidences need not be
counted. In bits per position, each message of a list gains `(R + ε) log q` from its agreements. Naming it costs `R log q`, and
recording where it agrees costs 1, which is why symbols have about `1/ε` bits. The received word costs `log q` for the whole
list, which is why lists have about `1/ε` messages.
-/

open Finset Real

namespace RandomLinearCodes

/-- A union bound over the sets of `m` among independent events. -/
theorem pr_many_le {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] (E : ι → Ω → Prop) [∀ i ω, Decidable (E i ω)] {p : ℝ}
    (h : ∀ i, (unif Ω).pr (E i) ≤ p) (m : ℕ) :
    ((unif (ι → Ω)).pr fun ω => m ≤ #{i | E i (ω i)}) ≤ (Fintype.card ι).choose m * p ^ m :=
  Law.pr_le_card_le_choose_mul _ univ (fun i (ω : ι → Ω) => E i (ω i)) fun T _ size => by
    rw [unif_pi, Law.pr_pi_forall_mem, ← size, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun i _ => h i

variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] {n : ℕ}

/-- A random word agrees with `y` in a fraction `ρ` of the positions with probability at most `2ⁿ q^(-ρ n)`. -/
theorem pr_close_le (hn : 0 < n) (y : Fin n → A) (ρ : ℝ) :
    (unif (Fin n → A)).pr (relDist · y ≤ 1 - ρ) ≤ 2 ^ n * (Fintype.card A : ℝ) ^ (-(ρ * n)) := by
  have hq : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.2 Fintype.card_pos
  calc _ ≤ (unif (Fin n → A)).pr fun c => ⌈ρ * n⌉₊ ≤ #{i | c i = y i} := Law.pr_mono _ fun c close => by
        have total : (#{i | c i = y i} + hammingDist c y : ℝ) = n :=
          mod_cast (card_agree_add_hammingDist c y).trans (Fintype.card_fin n)
        rw [relDist, div_le_iff₀ (Nat.cast_pos.2 hn)] at close
        exact Nat.ceil_le.2 (by linarith)
    _ ≤ n.choose ⌈ρ * n⌉₊ * (Fintype.card A : ℝ) ^ (-⌈ρ * n⌉₊ : ℝ) := by
        simpa using pr_many_le (fun i a => a = y i) (fun i => (pr_unif_eq (y i)).le) ⌈ρ * n⌉₊
    _ ≤ _ := by
        gcongr
        exacts [mod_cast Nat.choose_le_two_pow _ _, Nat.le_ceil _]

theorem completely_random_codes : CompletelyRandomCodes := by
  intro A _ _ _ n k R ε k_pos hk hε large
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp_all
  set q := (Fintype.card A : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have q_pos : 0 < q := one_pos.trans_le hq
  let m := ⌊4 / ε⌋₊ + 1
  have hm : 4 ≤ m * ε := (div_le_iff₀ hε).1 (Nat.lt_succ_floor _).le
  -- The overhead of one bit takes at most half of the surplus.
  have overhead : (2 : ℝ) ^ n ≤ q ^ (ε * n / 2) :=
    calc (2 : ℝ) ^ n = ((2 ^ (2 : ℝ)) ^ (1 / ε)) ^ (ε * n / 2) := by
          rw [← rpow_mul zero_le_two, ← rpow_mul zero_le_two, ← rpow_natCast]
          congr 1
          field_simp
      _ ≤ _ := rpow_le_rpow (by positivity) (le_trans (by norm_num) large) (by positivity)
  have each (y : Fin n → A) :
      ((unif ((Fin k → A) → Fin n → A)).pr fun encode => m ≤ #{x | relDist (encode x) y ≤ 1 - (R + ε)}) ≤ q ^ (-2 * n : ℝ) :=
    calc _ ≤ _ := pr_many_le (fun _ c => relDist c y ≤ 1 - (R + ε)) (fun _ => pr_close_le hn y _) m
      _ ≤ (q ^ k) ^ m * (q ^ (ε * n / 2) * q ^ (-((R + ε) * n))) ^ m := by
          gcongr
          exact (Nat.cast_le.2 (Nat.choose_le_pow _ m)).trans (by simp [q])
      _ ≤ _ := by
          rw [← mul_pow, ← rpow_natCast q, ← rpow_add q_pos, ← rpow_add q_pos, ← rpow_mul_natCast q_pos.le, hk]
          exact rpow_le_rpow_of_exponent_le hq (by linarith [mul_le_mul_of_nonneg_left hm n.cast_nonneg])
  have union : _ ≤ q ^ (-n : ℝ) := (Law.pr_exists_le_card_mul_const _ each).trans_eq <| by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← rpow_natCast, ← rpow_add q_pos]
    ring_nf
  refine (sub_le_sub_left union 1).trans_eq ?_
  rw [← Law.pr_not]
  simp [m, sub_sub, Set.ncard_eq_toFinset_card']

end RandomLinearCodes
