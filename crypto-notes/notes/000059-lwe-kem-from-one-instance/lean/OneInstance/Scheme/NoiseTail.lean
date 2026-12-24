import OneInstance.Definitions.LWE
import Shared.Probability.Basic

/-!
# The inner product of a fixed vector with a shuffled one

We bound its tails by Chernoff's method, through the mean of `x` to the power of the inner product. The signs are
independent. The absolute values are not, but they are negatively correlated, so they may be treated as if they were.
-/

noncomputable section
namespace OneInstance
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The entries of a permuted list are negatively correlated -/

section
variable (L : ι → ℕ) {f : ι → ℕ → ℝ} (nonneg : ∀ i b, 0 ≤ f i b) (increasing : ∀ i, Monotone (f i))
include nonneg increasing

/-- Swap the entry at the position `new` with a uniform entry. If this makes it larger, the others can only get smaller. -/
private theorem one_more_entry {S : Finset ι} {new : ι} (outside : new ∉ S) :
    ((unif (Equiv.Perm ι)).ex fun π => f new (L (π new)) * ∏ i ∈ S, f i (L (π i)))
      ≤ (∑ j, f new (L j)) / Fintype.card ι * (unif (Equiv.Perm ι)).ex fun π => ∏ i ∈ S, f i (L (π i)) := by
  have : Nonempty ι := ⟨new⟩
  let others (π : Equiv.Perm ι) := ∏ i ∈ S, f i (L (π i))
  let excess (p : Equiv.Perm ι × ι) := (f new (L (p.1 new)) - f new (L p.2)) * others p.1
  let swap (p : Equiv.Perm ι × ι) : Equiv.Perm ι × ι := (p.1.trans (Equiv.swap (p.1 new) p.2), p.1 new)
  have swapped (p) : (swap p).1 new = p.2 := Equiv.swap_apply_left _ _
  have twice : Function.Involutive swap := fun p => by
    refine Prod.ext (Equiv.ext fun i => ?_) (swapped p)
    show Equiv.swap ((swap p).1 new) (p.1 new) (Equiv.swap (p.1 new) p.2 (p.1 i)) = p.1 i
    rw [swapped, Equiv.swap_comm, Equiv.swap_apply_self]
  have upward (p : Equiv.Perm ι × ι) (larger : L (p.1 new) ≤ L p.2) : excess p + excess (swap p) ≤ 0 := by
    have smaller : others (swap p).1 ≤ others p.1 := by
      refine prod_le_prod₀ (fun i _ => nonneg _ _) fun i inside => increasing i ?_
      show L (Equiv.swap (p.1 new) p.2 (p.1 i)) ≤ L (p.1 i)
      by_cases moved : p.1 i = p.2
      · rwa [moved, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun same => outside ((p.1.injective same : i = new) ▸ inside)) moved]
    show (f new (L (p.1 new)) - f new (L p.2)) * others p.1
      + (f new (L ((swap p).1 new)) - f new (L (p.1 new))) * others (swap p).1 ≤ 0
    rw [swapped]
    nlinarith [mul_nonneg (sub_nonneg.2 (increasing new larger)) (sub_nonneg.2 smaller)]
  have always (p) : excess p + excess (swap p) ≤ 0 := by
    rcases le_total (L (p.1 new)) (L p.2) with larger | smaller
    · exact upward p larger
    · have back := upward (swap p) (by rwa [swapped])
      rwa [twice p, add_comm] at back
  have mean := (unif (Equiv.Perm ι × ι)).ex_le_const always
  rw [Law.ex_add, ex_unif_comp (law_bijective twice.bijective) excess, ex_unif_pair] at mean
  simp only [excess, others, sub_mul, Law.ex_sub, Law.ex_const, Law.ex_mul_const, Law.ex_const_mul] at mean
  rw [← ex_unif ι fun j => f new (L j)]
  linarith

/-- For increasing functions of the entries, the mean of the product is at most the product of the means. -/
theorem ex_prod_permuted_le (S : Finset ι) :
    ((unif (Equiv.Perm ι)).ex fun π => ∏ i ∈ S, f i (L (π i))) ≤ ∏ i ∈ S, (∑ j, f i (L j)) / Fintype.card ι := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert new S outside fewer =>
    simp only [prod_insert outside]
    exact (one_more_entry L nonneg increasing outside).trans
      (mul_le_mul_of_nonneg_left fewer (div_nonneg (sum_nonneg fun _ _ => nonneg _ _) (Nat.cast_nonneg _)))

end

/-! ## Random signs -/

/-- The mean of `x ^ m` and `x ^ (-m)`. It is a hyperbolic cosine, in a form that can be evaluated at a rational `x`. -/
def signedPower {K : Type} [Field K] (x : K) (m : ℕ) : K := (x ^ m + x⁻¹ ^ m) / 2

variable {x : ℝ}

theorem signedPower_eq_cosh (positive : 0 < x) (m : ℕ) : signedPower x m = Real.cosh (m * Real.log x) := by
  rw [← Real.log_pow, Real.cosh_log (by positivity), signedPower, inv_pow]

theorem signedPower_mono (positive : 0 < x) : Monotone (signedPower x) := fun m n le => by
  simp only [signedPower_eq_cosh positive, Real.cosh_le_cosh, abs_mul, Nat.abs_cast]
  gcongr

theorem ex_zpow_dotProduct_le (large : 1 ≤ x) (a : ι → ℤ) (L : ι → ℕ) :
    ((unif (Shuffle ι)).ex fun σ => x ^ (a ⬝ᵥ shuffle σ fun i => (L i : ℤ)))
      ≤ ∏ i, (∑ j, signedPower x ((a i).natAbs * L j)) / Fintype.card ι := by
  have positive : 0 < x := by linarith
  have product (z : ι → ℤ) (S : Finset ι) : x ^ (∑ i ∈ S, z i) = ∏ i ∈ S, x ^ z i := by
    simp only [← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos positive]
  have sign (z : ℤ) : (x ^ z + x ^ (-z)) / 2 = signedPower x z.natAbs := by
    obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp [signedPower, add_comm]
  refine le_of_eq_of_le ?_ (ex_prod_permuted_le L (f := fun i b => signedPower x ((a i).natAbs * b))
    (fun _ _ => by unfold signedPower; positivity)
    (fun i b c le => signedPower_mono positive (Nat.mul_le_mul_left _ le)) univ)
  rw [ex_unif_pair]
  refine Law.ex_congr _ fun π => ?_
  simp only [dotProduct, product, shuffle]
  refine (ex_unif_prod fun i (b : Bool) => x ^ (a i * if b then -(L (π i) : ℤ) else L (π i))).trans
    (prod_congr rfl fun i _ => ?_)
  rw [ex_unif_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_neg, sign, Int.natAbs_mul, Int.natAbs_natCast]

/-- Both tails of the inner product of `a` with a uniform shuffle of `L`. -/
theorem pr_dotProduct_large_le (large : 1 ≤ x) (a : ι → ℤ) (L : ι → ℕ) (B : ℕ) :
    ((unif (Shuffle ι)).pr fun σ => (B : ℤ) ≤ |a ⬝ᵥ shuffle σ fun i => (L i : ℤ)|)
      ≤ 2 * ((∏ i, (∑ j, signedPower x ((a i).natAbs * L j)) / Fintype.card ι) / x ^ B) := by
  have positive : 0 < x := by linarith
  have upper (a : ι → ℤ) : ((unif (Shuffle ι)).pr fun σ => (B : ℤ) ≤ a ⬝ᵥ shuffle σ fun i => (L i : ℤ))
      ≤ (∏ i, (∑ j, signedPower x ((a i).natAbs * L j)) / Fintype.card ι) / x ^ B := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (ex_zpow_dotProduct_le large a L) (pow_pos positive B).le)
    refine le_trans (Law.pr_mono _ fun σ tail => ?_)
      (Law.pr_ge_le _ (fun _ => (zpow_pos positive _).le) (pow_pos positive B))
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ large tail
  have lower := upper (-a)
  simp only [Pi.neg_apply, Int.natAbs_neg, neg_dotProduct] at lower
  rw [two_mul]
  exact (Law.pr_le_add _ fun σ => le_abs.1).trans (add_le_add (upper a) lower)

end OneInstance
