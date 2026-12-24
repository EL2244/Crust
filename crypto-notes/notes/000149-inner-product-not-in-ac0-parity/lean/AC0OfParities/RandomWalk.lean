import AC0OfParities.Basic
import Shared.Probability.Part
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.Jensen
import Shared.Probability.Concentration.LittlewoodOfford

/-!
# The random walk in the exponent

A block of variables `B` has one basis function for each `τ : B → ZMod 2`. The constant vectors `0` and `1` stand for the
paper's `u₊` and `u₋`. Multiplication by the sign of the block exchanges these two, dividing the first by `2 ^ (1 / D)` and
multiplying the second by it, and it fixes the others. So for a random basis function of `m` blocks, the net number of divisions
is a symmetric random walk. This file shows that it rarely ends near zero.

For pairs the walk is binomial. For larger blocks we first choose which steps are not zero, and then their signs.
-/

namespace AC0OfParities

open Finset

variable {B : Type} [Fintype B] {m : ℕ} {β : ℝ}

/-! ## Symmetry -/

/-- Flipping all the bits of `τ` reverses the step. -/
theorem step_add_one (τ : B → ZMod 2) : step (τ + 1) = -step τ := by
  simp [step, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

/-- Reversing any set of the steps does not change the law. -/
theorem walk_eq_reversed (ε : Fin m → Bool) :
    walk B m = law fun τ : Fin m → B → ZMod 2 => ∑ i, if ε i then -step (τ i) else step (τ i) := by
  rw [walk, ← law_comp (law_add_right fun i => if ε i then 1 else 0)]
  refine law_congr fun τ => sum_congr rfl fun i _ => ?_
  cases h : ε i <;> simp [h, step_add_one]

theorem pr_walk_neg (E : ℤ → Prop) : ((walk B m).pr fun i => E (-i)) = (walk B m).pr E := by
  conv_rhs => rw [walk_eq_reversed fun _ => true]
  simp [walk]

/-- If no endpoint is likely, the walk rarely ends near zero. -/
theorem pr_abs_walk_le (hβ : ∀ i, (walk B m).mass i ≤ β) (θ : ℕ) : (walk B m).pr (|·| ≤ θ) ≤ (2 * θ + 1) * β := by
  have card : #(Icc (-θ : ℤ) θ) = 2 * θ + 1 := by rw [Int.card_Icc]; omega
  calc (walk B m).pr (|·| ≤ θ) = (walk B m).pr (· ∈ Icc (-θ : ℤ) θ) := Law.pr_congr _ fun i => by rw [abs_le, mem_Icc]
    _ ≤ ∑ _i ∈ Icc (-θ : ℤ) θ, β := (Law.pr_mem _ _).trans_le (sum_le_sum fun i _ => hβ i)
    _ = (2 * θ + 1) * β := by rw [sum_const, card]; simp

/-- A walk that spreads over `4θ + 2` values ends far from zero at least half of the time. -/
theorem pr_abs_walk_le_half {x : ℝ} {θ : ℕ} (spread : ∀ i, (walk B m).mass i ≤ 1 / x) (wide : 4 * θ + 2 ≤ x) :
    (walk B m).pr (|·| ≤ θ) ≤ 1 / 2 := by
  refine (pr_abs_walk_le spread θ).trans ?_
  rw [mul_one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) wide)]
  linarith

/-- By symmetry, the walk ends above `κ` almost half of the time. -/
theorem pr_walk_le (hβ : ∀ i, (walk B m).mass i ≤ β) (κ : ℕ) : (walk B m).pr (· ≤ κ) ≤ 1 / 2 + (κ + 1 / 2) * β := by
  have overlap := ((walk B m).le_pr_and (· ≤ κ) (-· ≤ κ)).trans (Law.pr_mono _ fun _ => abs_le'.2)
  linarith [pr_abs_walk_le hβ κ, pr_walk_neg (B := B) (m := m) (· ≤ κ)]

/-! ## Blocks of two variables -/

theorem step_pair (hB : Fintype.card B = 2) (τ : B → ZMod 2) : step τ = 1 - hammingNorm τ := by
  have zero : τ = 0 ↔ hammingNorm τ = 0 := hammingNorm_eq_zero.symm
  have one : τ = 1 ↔ hammingNorm τ = Fintype.card B := by
    rw [← Cube.card_ones, card_eq_iff_eq_univ, eq_univ_iff_forall, funext_iff]
    simp
  have le : hammingNorm τ ≤ Fintype.card B := card_le_univ _
  simp only [step, zero, one]
  omega

/-- For pairs, `m + δ` is the number of heads in `2m` tosses of a fair coin. -/
theorem walk_pair (hB : Fintype.card B = 2) : walk B m = (binomial (2 * m) (1 / 2)).map fun k : ℕ => (k - m : ℤ) := by
  have card : 2 * m = Fintype.card (Fin m × B) := by simp [hB, Nat.mul_comm]
  rw [walk_eq_reversed fun _ => true, card, ← law_hammingNorm, law_map, ← law_equiv (Equiv.curry _ _ _)]
  refine law_congr fun τ => ?_
  simp only [ite_true, step_pair hB, neg_sub, sum_sub_distrib, hammingNorm_eq_sum, Fintype.sum_prod_type]
  simp

theorem mass_binomial_half (n k : ℕ) : (binomial n (1 / 2)).mass k = n.choose k / 2 ^ n := by
  rw [mass_binomial (by norm_num) (by norm_num)]
  rcases le_or_gt k n with le | lt
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' le, one_div_pow, mul_one_div]
  · simp [Nat.choose_eq_zero_of_lt lt]

/-- Inequality (7.3), case (ii). -/
theorem mass_walk_pair_le (hB : Fintype.card B = 2) (i : ℤ) : (walk B m).mass i ≤ 1 / √(2 * m + 1) :=
  calc (walk B m).mass i ≤ (binomial (2 * m) (1 / 2)).mass (i + m).toNat := by
        rw [walk_pair hB, Law.mass, Law.pr_map]
        exact Law.pr_mono _ fun k hk => by omega
    _ ≤ 1 / √(2 * m + 1) := by
        rw [mass_binomial_half, div_le_iff₀' (by positivity), mul_one_div]
        exact_mod_cast Nat.choose_le_two_pow_div_sqrt (2 * m) _

/-- The exact tail of the walk, as in Lemma 2.3. -/
theorem pr_lt_walk_pair (hB : Fintype.card B = 2) (w : ℕ) :
    (walk B m).pr ((w : ℤ) < ·) = (∑ i ∈ Ioc (m + w) (2 * m), (2 * m).choose i : ℕ) / 2 ^ (2 * m) := by
  rw [walk_pair hB, Law.pr_map, Nat.cast_sum, sum_div]
  simp only [← mass_binomial_half, ← Law.pr_mem]
  refine Law.pr_congr_support _ fun k hk => ?_
  have le := le_of_mem_support_binomial hk
  rw [mem_Ioc]
  omega

/-! ## Larger blocks -/

/-- A sum of `N` nonzero integers with random signs takes any given value with probability at most `1 / √(N + 1)`. -/
theorem pr_signed_sum_le (c : Fin m → ℤ) (t : ℤ) :
    ((unif (Fin m → Bool)).pr fun ε => ∑ i, (if ε i then -c i else c i) = t) ≤ 1 / √(#{i | c i ≠ 0} + 1) := by
  let X (i : ({i | c i ≠ 0} : Finset _)) (b : Bool) : ℝ := (if b then -c i else c i : ℤ)
  have gap (i) : 1 ≤ |X i true - X i false| := by
    have ne := (mem_filter.1 i.2).2
    simp only [X]
    exact_mod_cast Int.one_le_abs (by simp; omega)
  have bound := littlewood_offord_sqrt X gap t
  rw [Fintype.card_coe, ← pr_unif_comp (law_restrict Subtype.val_injective)] at bound
  refine (Law.pr_mono _ fun ε hε => ?_).trans bound
  have sum : ∑ i, X i (ε i) = t := by
    rw [← hε, Int.cast_sum, sum_coe_sort _ fun i => ((if ε i then -c i else c i : ℤ) : ℝ)]
    exact sum_filter_of_ne fun i _ ne zero => ne (by simp [zero])
  exact ⟨sum.ge, sum.trans_lt (lt_add_one _)⟩

/-- For a binomial `N`, the mean of `1 / (N + 1)` is at most `1 / ((m + 1) p)`. -/
theorem ex_binomial_inv_le {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) :
    ((binomial m p).ex fun k : ℕ => 1 / (k + 1 : ℝ)) ≤ 1 / ((m + 1) * p) := by
  have total := ex_binomial h0.le h1 (m + 1) fun _ => 1
  rw [Law.ex_const, sum_range_succ'] at total
  rw [le_div_iff₀ (by positivity), ex_binomial h0.le h1, sum_mul]
  refine (le_add_of_le_of_nonneg (sum_congr rfl fun k _ => ?_).le (by have := sub_nonneg.2 h1; positivity)).trans total.ge
  have choose : (m + 1 : ℝ) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by exact_mod_cast Nat.add_one_mul_choose_eq m k
  rw [Nat.add_sub_add_right]
  field_simp
  linear_combination p ^ (k + 1) * (1 - p) ^ (m - k) * choose

/-- Two of the `2 ^ (D + 1)` basis functions of a block move the walk. -/
theorem pr_step_ne_zero {D : ℕ} (hB : Fintype.card B = D + 1) : (unif (B → ZMod 2)).pr (step · ≠ 0) = 1 / 2 ^ D := by
  classical
  obtain ⟨b⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  have ne : (0 : B → ZMod 2) ≠ 1 := fun h => (by decide : (0 : ZMod 2) ≠ 1) (congrFun h b)
  have moves (τ : B → ZMod 2) : step τ ≠ 0 ↔ τ ∈ ({0, 1} : Finset _) := by
    simp only [step, mem_insert, mem_singleton]
    grind
  rw [Law.pr_congr _ moves, pr_unif_mem, card_pair ne, Fintype.card_fun, hB, ZMod.card]
  push_cast
  rw [pow_succ]
  field_simp

/-- Inequality (7.3), case (i). -/
theorem mass_walk_le {D : ℕ} (hB : Fintype.card B = D + 1) (hm : 1 ≤ m) (i : ℤ) : (walk B m).mass i ≤ 1 / √(m / 2 ^ D) := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have le_one : (1 / 2 ^ D : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  calc (walk B m).mass i
      = (unif (Fin m → Bool)).ex fun ε => (unif (Fin m → B → ZMod 2)).pr fun τ =>
          ∑ j, (if ε j then -step (τ j) else step (τ j)) = i :=
        (Law.ex_const _ _).symm.trans (Law.ex_congr _ fun ε => by rw [walk_eq_reversed ε]; rfl)
    _ ≤ (unif (Fin m → B → ZMod 2)).ex fun τ => 1 / √(#{j | step (τ j) ≠ 0} + 1) :=
        (Law.ex_comm _ _ _).trans_le (Law.ex_mono _ fun τ => pr_signed_sum_le (fun j => step (τ j)) i)
    _ = (binomial m (1 / 2 ^ D)).ex fun k : ℕ => √(1 / (k + 1)) := by
        have count := (unif (B → ZMod 2)).iid_map_count (univ : Finset (Fin m)) (step · ≠ 0)
        rw [pr_step_ne_zero hB, card_univ, Fintype.card_fin, ← unif_fun] at count
        simp only [← count, Law.ex_map]
        simp only [one_div, Real.sqrt_inv]
    _ ≤ √((binomial m (1 / 2 ^ D)).ex fun k : ℕ => 1 / (k + 1)) := Law.jensen_sqrt _ fun _ _ => by positivity
    _ ≤ √(1 / ((m + 1) * (1 / 2 ^ D))) := Real.sqrt_le_sqrt (ex_binomial_inv_le (by positivity) le_one)
    _ ≤ 1 / √(m / 2 ^ D) := by
        rw [mul_one_div, one_div, one_div, Real.sqrt_inv]
        gcongr
        linarith

end AC0OfParities
