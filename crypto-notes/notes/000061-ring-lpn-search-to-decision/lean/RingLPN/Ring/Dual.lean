import RingLPN.Ring.Ideals
import Shared.Algebra.Codes.Volume
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic

/-!
# The dual of a random quasi-cyclic code is balanced (Lemma 8.3)

A tuple whose components generate an ideal of dimension `h` is in the dual with probability `2 ^ (-h)`. With
`L = log n`, there are only `2 ^ h / (L / 2) ^ (h / L)` such ideals, and each has only `2 ^ O(h / L)` unbalanced
elements.

The paper counts the unbalanced `ξ` by passing to the lighter of `ξ` and `ξ + Φ`. We pass to `(X + 1) ξ`, which is light
in both cases and stays in the ideal.
-/

noncomputable section
namespace RingLPN
open Complexity Filter Finset Real

variable {n ℓ : ℕ} [NeZero n]

/-- The weight of `ξ` is at least `ζ n` away from both `0` and `n`. -/
def R.Balanced (ζ : ℝ) (ξ : R n) : Prop := ζ * n ≤ ξ.weight ∧ ξ.weight ≤ (1 - ζ) * n

/-- `ξ` has components of even weight and is orthogonal to the quasi-cyclic code `{a s}`. -/
def InDual (a ξ : Fin ℓ → R n) : Prop := (∀ i, (ξ i).parity = 0) ∧ ∀ s, ∑ i, (ξ i).coeff ⬝ᵥ (a i * s).coeff = 0

namespace Cyclic
open Classical

/-- If `ξ` is in the dual, then `∑ ξᵢ aᵢ(X⁻¹) = 0`, and this sum is uniform in the ideal that the `ξᵢ` generate. -/
theorem pr_inDual_le (ξ : Fin ℓ → R n) :
    (unif (Fin ℓ → R n)).pr (InDual · ξ) ≤ 1 / 2 ^ dim (Ideal.span (Set.range ξ)) := by
  refine (Law.pr_mono _ fun a dual => ?_).trans (pr_eq_zero_le (fun a : Fin ℓ → R n => ∑ i, ξ i * (a i).reindex (-·))
    (fun a b => by simp [R.reindex_add, mul_add, sum_add_distrib]) fun x mem => ?_)
  · refine R.ext fun k => Eq.trans ?_ (dual.2 (mono k))
    simp only [dotProduct, mul_comm _ (mono k), R.coeff_mono_mul]
    simp [R.coeff_mul]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
    exact ⟨fun i => (a i).reindex (-·), by simp [R.reindex, mul_comm]⟩

/-! ## Unbalanced elements of an ideal -/

variable {I : Ideal (R n)} {ξ : R n} {ζ L : ℝ}

/-- `(X + 1) ξ` marks the positions at which `ξ` changes. -/
def changes (ξ : R n) : R n := mono 1 * ξ + ξ

theorem changes_mem (mem : ξ ∈ I) : changes ξ ∈ I := I.add_mem (I.mul_mem_left _ mem) mem

theorem weight_changes_le (unbalanced : ¬ ξ.Balanced ζ) : (changes ξ).weight ≤ 2 * ζ * n := by
  have twice (x : R n) : ((changes x).weight : ℝ) ≤ x.weight + x.weight := by
    have rotated : (mono 1 * x).weight = x.weight := by
      simpa only [R.weight_eq_sum, R.coeff_mono_mul] using!
        Equiv.sum_comp (Equiv.subRight 1) fun j => if x.coeff j = 1 then 1 else 0
    exact mod_cast (R.weight_add_le ..).trans_eq (by rw [rotated])
  have same : changes (ξ + Φ) = changes ξ := by simp [changes, mul_add, R.mul_Φ, add_add_add_comm]
  have complement : ((ξ + Φ).weight + ξ.weight : ℝ) = n := by
    have bit : ∀ b : F2, (if b + 1 = 1 then 1 else 0) + (if b = 1 then 1 else 0) = 1 := by decide
    norm_cast
    rw [R.weight_eq_sum, R.weight_eq_sum, ← sum_add_distrib]
    exact (sum_congr rfl fun j _ => bit (ξ.coeff j)).trans (by simp)
  by_contra heavy
  exact unbalanced ⟨by linarith [twice ξ], by linarith [same ▸ twice (ξ + Φ)]⟩

theorem card_ball_le (h : ℕ) (k : ℝ) (pos : 0 < L) : #{v : Fin h → F2 | hammingNorm v ≤ k} ≤ exp (k * L + h / L) :=
  calc _ ≤ ∑ v : Fin h → F2, exp (k * L) * (1 / L) ^ hammingDist v 0 := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun v _ => ?_
        split_ifs with light
        · rw [hammingDist_zero_right, one_div_pow, mul_one_div, Nat.cast_one, one_le_div (by positivity)]
          refine (pow_le_pow_left₀ pos.le (by linarith [add_one_le_exp L] : L ≤ exp L) _).trans ?_
          rw [← exp_nat_mul]
          gcongr
        · exact Nat.cast_zero.trans_le (by positivity)
    _ = exp (k * L) * (1 / L + 1) ^ h := by rw [← mul_sum, Code.sum_pow_hammingDist]; simp [add_comm]
    _ ≤ exp (k * L) * exp (1 / L) ^ h := by gcongr; exact add_one_le_exp _
    _ = _ := by rw [← exp_nat_mul, ← exp_add, mul_one_div]

variable [Fact n.Prime] (odd : Odd n)
include odd

theorem eq_zero_of_changes (even : ξ.parity = 0) (constant : changes ξ = 0) : ξ = 0 := by
  simpa using mem_of_rotation_mem (J := ⊥) odd even one_ne_zero (by simpa using! constant)

/-- An ideal with a nonzero unbalanced element has a large dimension. -/
theorem one_le_dim_mul (even : IsEven I) (mem : ξ ∈ I) (nonzero : ξ ≠ 0) (unbalanced : ¬ ξ.Balanced ζ) :
    1 ≤ dim I * (2 * ζ) := by
  have distance : (n : ℝ) ≤ dim I * (changes ξ).weight :=
    mod_cast le_dim_mul_weight (changes_mem mem) (mt (eq_zero_of_changes odd (even ξ mem)) nonzero)
  have light := mul_le_mul_of_nonneg_left (weight_changes_le unbalanced) (dim I).cast_nonneg
  exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 (NeZero.pos n) : (0 : ℝ) < n)

/-- An unbalanced element is determined by a light window of its changes. -/
theorem card_unbalanced_le (even : IsEven I) (pos : 0 < L) :
    #{ξ | ξ ∈ I ∧ ¬ ξ.Balanced (1 / L ^ 2)} ≤ n * exp (3 * (dim I / L)) := by
  choose p share using fun ξ : R n => exists_light_window (dim I) fun _ : Unit => changes ξ
  let ball : Finset (Fin (dim I) → F2) := {v | hammingNorm v ≤ dim I * (2 * (1 / L ^ 2))}
  have count : #{ξ | ξ ∈ I ∧ ¬ ξ.Balanced (1 / L ^ 2)} ≤ #((univ : Finset (ZMod n)) ×ˢ ball) := by
    refine card_le_card_of_injOn (fun ξ => (p ξ, (changes ξ).window (dim I) (p ξ))) (fun ξ mem => ?_)
      fun ξ mem ξ' mem' eq => ?_
    · have window : (n * hammingNorm ((changes ξ).window (dim I) (p ξ)) : ℝ) ≤ dim I * (changes ξ).weight :=
        mod_cast by simpa using share ξ
      have light := mul_le_mul_of_nonneg_left (weight_changes_le (mem_filter.1 mem).2.2) (dim I).cast_nonneg
      exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
        le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 (NeZero.pos n) : (0 : ℝ) < n)⟩⟩
    · obtain ⟨-, mem, -⟩ := mem_filter.1 mem
      obtain ⟨-, mem', -⟩ := mem_filter.1 mem'
      obtain ⟨place, window⟩ := Prod.mk.inj eq
      have same := eq_of_window_eq (changes_mem mem) (changes_mem mem') (window.trans (by rw [place]))
      refine sub_eq_zero.1 (eq_zero_of_changes odd (even _ (I.sub_mem mem mem')) ?_)
      unfold changes at same ⊢
      linear_combination same
  rw [card_product, card_univ, ZMod.card] at count
  calc _ ≤ (n * #ball : ℝ) := mod_cast count
    _ ≤ _ := mul_le_mul_of_nonneg_left ((card_ball_le _ _ pos).trans_eq (congrArg exp (by field_simp; ring))) n.cast_nonneg

/-! ## The union bound -/

omit odd [Fact n.Prime] in
theorem cast_eq_exp_lg : (n : ℝ) = exp (lg n * log 2) := by
  rw [lg, logb, div_mul_cancel₀ _ (log_pos one_lt_two).ne', exp_log (Nat.cast_pos.2 (NeZero.pos n))]

omit odd [Fact n.Prime] in
theorem cast_le_exp_lg (pos : 0 < lg n) : n ≤ exp (lg n) :=
  cast_eq_exp_lg.trans_le (exp_le_exp.2 (mul_le_of_le_one_right pos.le (by linarith [log_le_sub_one_of_pos two_pos])))

/-- Lemma 7.2(b) with real logarithms. -/
theorem card_evenIdeals_le_exp (pos : 0 < lg n) (h : ℕ) :
    #(evenIdeals n h) ≤ 2 ^ h * exp (log (2 / lg n) * (h / lg n)) := by
  have divide (m : ℕ) : (m / leastDim n : ℕ) ≤ m / lg n := Nat.cast_div_le.trans <|
    div_le_div_of_nonneg_left m.cast_nonneg pos (mod_cast (logb_lt_natLog_two_add_one n).le)
  have one : 1 ≤ n / lg n := (one_le_div pos).2 (logb_two_le_self n.cast_nonneg)
  calc _ ≤ ((n / leastDim n : ℕ) + 1 : ℝ) ^ (h / leastDim n) := mod_cast card_evenIdeals_le odd h
    _ ≤ (2 * (n / lg n)) ^ (h / leastDim n) := pow_le_pow_left₀ (by positivity) (by linarith [divide n]) _
    _ ≤ (2 * (n / lg n)) ^ (h / lg n) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le (by linarith) (divide h)
    _ = _ := by
        rw [mul_div_left_comm, mul_rpow n.cast_nonneg (by positivity), rpow_def_of_pos (div_pos two_pos pos),
          cast_eq_exp_lg (n := n), ← exp_mul, show lg n * log 2 * (h / lg n) = h * log 2 by field_simp, exp_nat_mul,
          exp_log two_pos]

/-- The chance that the dual has a tuple of unbalanced elements that generate the ideal `I`. -/
theorem pr_generates_le (even : IsEven I) (pos : 0 < lg n) (large : lg n ≤ 2 * (dim I / lg n)) :
    ((unif (Fin ℓ → R n)).pr fun a =>
      ∃ ξ, Ideal.span (Set.range ξ) = I ∧ InDual a ξ ∧ ∀ i, ¬ (ξ i).Balanced (1 / lg n ^ 2)) ≤
        exp (5 * (dim I / lg n)) ^ ℓ * (1 / 2 ^ dim I) := by
  let U : Finset (R n) := {ξ | ξ ∈ I ∧ ¬ ξ.Balanced (1 / lg n ^ 2)}
  let tuples := {ξ ∈ Fintype.piFinset fun _ : Fin ℓ => U | Ideal.span (Set.range ξ) = I}
  have few : #U ≤ exp (5 * (dim I / lg n)) := by
    refine (card_unbalanced_le odd even pos).trans
      ((mul_le_mul_of_nonneg_right (cast_le_exp_lg pos) (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith)
  have count : (#tuples : ℝ) ≤ #U ^ ℓ := mod_cast (card_filter_le ..).trans_eq (by simp)
  calc _ ≤ (unif (Fin ℓ → R n)).pr fun a => ∃ ξ ∈ tuples, InDual a ξ :=
        Law.pr_mono _ fun a ⟨ξ, spans, dual, unbalanced⟩ => ⟨ξ, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
          mem_filter.2 ⟨mem_univ _, spans ▸ Ideal.mem_span_range_self, unbalanced i⟩, spans⟩, dual⟩
    _ ≤ #tuples * (1 / 2 ^ dim I) := Law.pr_exists_mem_le_card_mul _ _ fun ξ mem => (mem_filter.1 mem).2 ▸ pr_inDual_le ξ
    _ ≤ _ := mul_le_mul_of_nonneg_right (count.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) few ℓ)) (by positivity)

end Cyclic

open Cyclic in
/-- **Lemma 8.3.** But for a negligible probability, every nonzero word of the dual has a balanced component. -/
theorem pr_unbalanced_dual_le (ℓ c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite,
    ((unif (Fin ℓ → R n)).pr fun a => ∃ ξ, ξ ≠ 0 ∧ InDual a ξ ∧ ∀ i, ¬ (ξ i).Balanced (1 / lg n ^ 2)) ≤
      1 / (n : ℝ) ^ c := by
  have grows (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ lg n := by unfold lg; growth
  filter_upwards [(grows (2 / exp (-(5 * ℓ + 2 * (c + 1))))).primes, (eventually_ne_atTop 2).primes] with n large ne
  have pos : 0 < lg n := lt_of_lt_of_le (by positivity) large
  have odd : Odd n.val := n.2.odd_of_ne_two ne
  have saving : log (2 / lg n) ≤ -(5 * ℓ + 2 * (c + 1)) :=
    (log_le_iff_le_exp (by positivity)).2 ((div_le_comm₀ (exp_pos _) pos).1 large)
  let dims : Finset ℕ := {h ∈ Icc 1 n | lg n ≤ 2 * (h / lg n)}
  calc _ ≤ (unif (Fin ℓ → R n)).pr fun a => ∃ h ∈ dims, ∃ I ∈ evenIdeals n h,
          ∃ ξ, Ideal.span (Set.range ξ) = I ∧ InDual a ξ ∧ ∀ i, ¬ (ξ i).Balanced (1 / lg n ^ 2) := by
        refine Law.pr_mono _ fun a ⟨ξ, nonzero, dual, unbalanced⟩ => ?_
        obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
        have even := isEven_span (s := Set.range ξ) (Set.forall_mem_range.2 dual.1)
        have big := one_le_dim_mul odd even Ideal.mem_span_range_self hi (unbalanced i)
        refine ⟨_, mem_filter.2 ⟨mem_Icc.2 ⟨?_, dim_le _⟩, ?_⟩, _, mem_evenIdeals.2 ⟨even, rfl⟩, ξ, rfl, dual, unbalanced⟩
        · exact Nat.pos_of_ne_zero fun zero => by norm_num [zero] at big
        · exact (le_mul_of_one_le_right pos.le big).trans_eq (by field_simp)
    _ ≤ #dims * (1 / n ^ (c + 1)) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun h mem => ?_
        have big := (mem_filter.1 mem).2
        calc _ ≤ #(evenIdeals n h) * (exp (5 * (h / lg n)) ^ ℓ * (1 / 2 ^ h)) :=
              Law.pr_exists_mem_le_card_mul _ _ fun I mem => by
                obtain ⟨even, rfl⟩ := mem_evenIdeals.1 mem
                exact pr_generates_le odd even pos big
          _ ≤ _ := mul_le_mul_of_nonneg_right (card_evenIdeals_le_exp odd pos h) (by positivity)
          _ = exp (log (2 / lg n) * (h / lg n) + ℓ * (5 * (h / lg n))) := by rw [exp_add, exp_nat_mul]; field_simp
          _ ≤ exp (-((c + 1 : ℕ) * lg n)) := exp_le_exp.2 <| by
              push_cast
              linarith [mul_le_mul_of_nonneg_right saving (by positivity : 0 ≤ h / lg n),
                mul_le_mul_of_nonneg_left big (by positivity : (0 : ℝ) ≤ c + 1)]
          _ ≤ _ := by
              rw [exp_neg, exp_nat_mul, ← one_div]
              exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.2 n.2.pos) _)
                (pow_le_pow_left₀ n.val.cast_nonneg (cast_le_exp_lg pos) _)
    _ ≤ n * (1 / n ^ (c + 1)) :=
        mul_le_mul_of_nonneg_right (mod_cast (card_filter_le ..).trans_eq (by simp)) (by positivity)
    _ = _ := by
        have := (Nat.cast_pos.2 n.2.pos : (0 : ℝ) < n)
        rw [pow_succ]
        field_simp

end RingLPN
