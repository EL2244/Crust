import RefutingSat.Dense.Tests.Refuter
import RefutingSat.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# From a dense formula to a quasirandom system (Section 10.1)

The clauses are sorted into layers in which all variables have equally many equations (`Selection`). One test certifies
that the layers expand (`Expansion`), and another that trees of equations nearly always give a step (`Trees`, `Steps`,
`Failures`). Random layers pass both (`RandomSystems`). With Feige's test, a circuit that recognized solvable systems
would refute (`Refuter`).

It remains to choose the numbers, all powers of two. With `n ^ 1.499` clauses, each variable gets `n ^ 0.4989` equations
in each layer. The trees have `2 ^ 12` leaves, and a state has about `n ^ 0.0024` variables, so that `Λ = n ^ (1 / 380)`
bounds its length. The tolerance is then about `n ^ (-0.1)`.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Filter

variable {e v : ℕ}

/-- Compares two products of powers of two. -/
local macro "exponents" : tactic =>
  `(tactic| (simp only [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)))

theorem eventually_linear_le : ∀ᶠ v : ℕ in atTop, 2 * v ≤ 2 ^ (v / 20000) := by growth

/-- The numbers of the opening comment meet the conditions, for `n = 2 ^ v`. -/
theorem parameters (large : 10 ^ 6 * (e + 1) ≤ v) (linear : 2 * v ≤ 2 ^ (v / 20000)) :
    Parameters 11 (2 ^ e) (2 ^ v) (2 ^ (4989 * v / 10000)) (2 ^ (v + v / 4500 - 2 * (4989 * v / 10000) - 1))
      (2 ^ (v / 4500)) (2 ^ (v / 4)) (2 ^ (v / 380)) where
  pos := by simp only [Nat.two_pow_pos, and_self]
  gain := by
    rw [← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
    exact congrArg _ (by omega)
  few_subtrees := by exponents
  many_trees := by exponents
  sparse := by exponents
  dense := by exponents
  root := by exponents
  few_slots := by exponents
  few_states := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right _ (by omega : v ≤ 2 ^ (v / 20000))).trans ?_)
    exponents

theorem le_dense (v : ℕ) : 2 ^ (1499 * v / 1000) ≤ ⌊dense (2 ^ v)⌋₊ := by
  have : ((1499 * v / 1000 : ℕ) * 1000 : ℝ) ≤ 1499 * v := by exact_mod_cast Nat.div_mul_le_self (1499 * v) 1000
  refine Nat.le_floor ?_
  rw [dense, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num; linarith)

/-- The wrong equations that Feige's test allows are within the tolerance. -/
theorem few_wrong (large : 10 ^ 6 ≤ v) :
    20000 * √((2 ^ (v / 4) : ℕ) * (2 ^ (1499 * v / 1000) : ℕ) * (2 ^ v : ℕ)) ≤
      tolerance (2 ^ (v / 380)) * ((2 ^ v : ℕ) * (2 ^ (4989 * v / 10000) : ℕ)) := by
  have root : √((2 ^ (v / 4) : ℕ) * (2 ^ (1499 * v / 1000) : ℕ) * (2 ^ v : ℕ)) ≤ (2 ^ (138 * v / 100) : ℕ) := by
    refine (Real.sqrt_le_left (Nat.cast_nonneg _)).2 ?_
    exact_mod_cast (by exponents : 2 ^ (v / 4) * 2 ^ (1499 * v / 1000) * 2 ^ v ≤ (2 ^ (138 * v / 100)) ^ 2)
  refine (mul_le_mul (by norm_num : (20000 : ℝ) ≤ (2 ^ 15 : ℕ)) root (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [tolerance, one_div_mul_eq_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Nat.two_pow_pos _)) _)]
  simp only [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
  exponents

/-- If dense formulas are hard to refute, then it is hard to tell solvable systems from those far from a solution. -/
theorem exists_hard_system : ∃ d, ∀ᶠ v : ℕ in atTop,
    ∃ (X I : Type) (_ : Bits X) (_ : Faithful X) (_ : Fintype I) (H : X → System (Fin (2 ^ v)) I),
      Explicit (2 ^ (d * v)) d H ∧
        ∀ S, Hard 3 (2 ^ v) ⌊dense (2 ^ v)⌋₊ (S + 2 ^ (d * v)) → HardToTell (2 ^ (v / 380)) S H := by
  obtain ⟨c, certifiable⟩ := exists_certifiable 11
  obtain ⟨e, he⟩ := eventually_atTop.1 (certifiable.and (eventually_ge_atTop 2000))
  obtain ⟨certifiable, constant⟩ := he (2 ^ e) Nat.lt_two_pow_self.le
  obtain ⟨b, small⟩ := exists_budget_le_two_pow (c + 12)
  refine ⟨(b + 1) * (6 * (c + 12)), ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 6 * (e + 1)), eventually_linear_le] with v large linear
  have par := parameters large linear
  have room {j} (le : j ≤ c + 12) : (2 ^ 3 * (2 ^ v) ^ 3) ^ j ≤ 2 ^ (6 * v * (c + 12)) := by
    simp only [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (by omega) le)
  obtain ⟨P, I, _, _, _, H, few_nodes, explicit, certified⟩ := certifiable par (room (by omega))
  refine ⟨_, I, inferInstance, inferInstance, inferInstance, H,
    explicit _ (Nat.pow_le_pow_right two_pos ?_) _ ?_, fun S hard => ?_⟩
  · nlinarith only [Nat.zero_le (b * (6 * v * (c + 12)))]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ b.succ_pos)
  refine certified.hardToTell (m := 2 ^ (1499 * v / 1000)) (s := 2 ^ (v / 20000)) (θ := (2 ^ (v / 4) : ℕ)) ?_ ?_
    (Nat.two_pow_pos _) ?_ (by exponents) ?_ (Nat.one_le_cast.2 (Nat.two_pow_pos _)) ?_ ?_ (room (by omega))
    (hard.mono (le_dense v) (Nat.add_le_add_left ?_ S))
  all_goals try simp only [Fintype.card_prod, Fintype.card_fin]
  · exact le_trans (by omega) (Nat.pow_le_pow_right two_pos (by omega : e ≤ _))
  · exact Nat.pow_le_pow_right two_pos (by omega)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few_nodes)).trans (by exponents)
  · exact ((Nat.mul_le_mul (by omega : 10 ≤ 2 ^ e) (Nat.mul_le_mul_right _ few_nodes)).trans (by exponents))
  · exact_mod_cast (Nat.mul_le_mul_right _ (constant.trans (Nat.le_mul_self _))).trans par.root
  · exact few_wrong (by omega)
  · exact (small _ (Nat.mul_pos (by omega) (by omega)) _ le_rfl).trans
      (Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.zero_le (6 * v * (c + 12))]))

end RefutingSat.Dense
