import CoinFlipping.Teams.Basic
import Shared.Probability.Concentration.Jensen

/-!
# A hypercontractive inequality for predictable maps (Section 8.2)

This is the usual induction on the coordinates, with one change. At an unlisted coordinate we average over the bit, and
lose a factor 3. At a listed one the coalition chooses the bit, so we take a maximum and lose nothing.

The paper's weight `v` is written `√u`. We stay on one cube, and enlarge the set of variables on which `g` may depend.
-/

noncomputable section

namespace CoinFlipping

open Finset Cube

variable {n : ℕ}

/-- `M_Q u`: the maximum of `u` on the `Q`-fiber. -/
private def fiberMax (Q : Finset (Fin n)) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ := ⨆ y : fiber Q x, u y

private theorem le_fiberMax {Q : Finset (Fin n)} (u : (Fin n → Bool) → ℝ) {x y : Fin n → Bool} (h : y ∈ fiber Q x) :
    u y ≤ fiberMax Q u x :=
  Finite.le_ciSup (fun y : fiber Q x => u y) ⟨y, h⟩

private theorem fiberMax_le {Q : Finset (Fin n)} {u : (Fin n → Bool) → ℝ} {x : Fin n → Bool} {c : ℝ}
    (h : ∀ y ∈ fiber Q x, u y ≤ c) : fiberMax Q u x ≤ c :=
  have : Nonempty (fiber Q x) := ⟨x, self_mem_fiber Q x⟩
  ciSup_le fun y => h y y.2

private theorem ex_average_flipAt (i : Fin n) (φ : (Fin n → Bool) → ℝ) :
    ((unif _).ex fun x => (φ x + φ (flipAt i x)) / 2) = (unif _).ex φ := by
  rw [Law.ex_div_const, Law.ex_add, ex_unif_comp (law_flipAt i) φ, add_self_div_two]

/-- Cauchy–Schwarz and `E g⁴ ≤ (a² + 3b²)²`, for the function `g = a ± b` of one bit. -/
private theorem two_point (a b s t : ℝ) :
    ((a + b) ^ 2 * s + (a - b) ^ 2 * t) / 2 ≤ (a ^ 2 + 3 * b ^ 2) * √((s ^ 2 + t ^ 2) / 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ a ^ 2 + 3 * b ^ 2), ← Real.sqrt_mul (sq_nonneg _)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  linarith [sq_nonneg ((a + b) ^ 2 * t - (a - b) ^ 2 * s), sq_nonneg (b ^ 2 * s), sq_nonneg (b ^ 2 * t)]

/-- The step for one coordinate. The new weight is the maximum over the bit if the coordinate is listed, and the average
if it is not. -/
private theorem one_coordinate (i : Fin n) (listed : Prop) [Decidable listed] {u : (Fin n → Bool) → ℝ}
    (hu : ∀ x, 0 ≤ u x) : ∃ u' : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ u' x) ∧
      (∀ Q, (listed → i ∈ Q) → (unif _).ex (fiberMax Q u') ≤ (unif _).ex (fiberMax Q u)) ∧
      ∀ x a b, ((a + b) ^ 2 * √(u x) + (a - b) ^ 2 * √(u (flipAt i x))) / 2 ≤
        (a ^ 2 + (if listed then 1 else 3) * b ^ 2) * √(u' x) := by
  split_ifs with h
  · refine ⟨fun x => max (u x) (u (flipAt i x)), fun x => le_max_of_le_left (hu x), fun Q hQ => ?_, fun x a b => ?_⟩
    · refine Law.ex_mono _ fun x => fiberMax_le fun y hy => max_le (le_fiberMax u hy) (le_fiberMax u ?_)
      exact fiber_trans (fiber_mono (singleton_subset_iff.2 (hQ h)) (mem_fiber_singleton.2 ⟨_, rfl⟩)) hy
    · linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left (u x) (u (flipAt i x)))) (sq_nonneg (a + b)),
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right (u x) (u (flipAt i x)))) (sq_nonneg (a - b))]
  · refine ⟨fun x => (u x + u (flipAt i x)) / 2, fun x => by linarith [hu x, hu (flipAt i x)], fun Q _ => ?_,
      fun x a b => by simpa only [Real.sq_sqrt (hu _)] using two_point a b √(u x) √(u (flipAt i x))⟩
    -- A maximum of averages is at most the average of the maxima.
    rw [← ex_average_flipAt i (fiberMax Q u)]
    refine Law.ex_mono _ fun x => fiberMax_le fun y hy => ?_
    have flipped : flipAt i y ∈ fiber Q (flipAt i x) := fun j hj => by
      rcases eq_or_ne j i with rfl | ne <;> simp [flipAt, hy j hj, *]
    linarith [le_fiberMax u hy, le_fiberMax u flipped]

/-- Equation (8.1), for the function of the variables in `A` whose Fourier coefficients are `c`. -/
private theorem weighted_hypercontractivity (A : Finset (Fin n)) {C : Finset (Fin n) → Finset (Fin n)}
    (hC : Predictable C) (c : Finset (Fin n) → ℝ) {u : (Fin n → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ((unif _).ex fun x => (∑ S ∈ A.powerset, c S * chi S x) ^ 2 * √(u x)) ≤
      ∑ S ∈ A.powerset, 3 ^ #(S \ C S) * c S ^ 2 * √((unif _).ex (fiberMax (C S) u)) := by
  induction A using Finset.induction_on_min generalizing C c u with
  | empty =>
    simp only [powerset_empty, sum_singleton, chi_empty, mul_one, Law.ex_const_mul, empty_sdiff, card_empty, pow_zero,
      one_mul]
    refine mul_le_mul_of_nonneg_left ((Law.jensen_sqrt _ fun x _ => hu x).trans ?_) (sq_nonneg _)
    exact Real.sqrt_le_sqrt (Law.ex_mono _ fun x => le_fiberMax u (self_mem_fiber _ x))
  | insert i A first ih =>
    have fresh {S} (hS : S ∈ A.powerset) : i ∉ S := fun h => lt_irrefl i (first i (mem_powerset.1 hS h))
    -- Whether the first coordinate is listed does not depend on `S`.
    have listed {S} (hS : S ⊆ insert i A) : i ∈ C S ↔ i ∈ C ∅ := hC i S ∅ fun j hj =>
      iff_of_false (fun h => (mem_insert.1 (hS h)).elim hj.ne fun h => lt_asymm hj (first j h)) (notMem_empty j)
    obtain ⟨u', hu', smaller, step⟩ := one_coordinate i (i ∈ C ∅) hu
    -- Write the function as `g₀ + xᵢ g₁`.
    let g₀ (x : Fin n → Bool) := ∑ S ∈ A.powerset, c S * chi S x
    let g₁ (x : Fin n → Bool) := ∑ S ∈ A.powerset, c (insert i S) * chi S x
    have split (x y : Fin n → Bool) (same : ∀ j ≠ i, y j = x j) :
        ∑ S ∈ (insert i A).powerset, c S * chi S y = g₀ x + bitSign (y i) * g₁ x := by
      simp only [sum_powerset_insert (fresh (mem_powerset_self A)), g₀, g₁, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      rw [chi_insert (fresh hS), chi_congr fun j hj => same j (ne_of_mem_of_not_mem hj (fresh hS))]
      ring
    have hC₁ : Predictable fun S => C (insert i S) := fun l S T h => hC l _ _ fun j hj => by simp [h j hj]
    calc _ ≤ ((unif _).ex fun x => g₀ x ^ 2 * √(u' x)) +
            (if i ∈ C ∅ then 1 else 3) * (unif _).ex fun x => g₁ x ^ 2 * √(u' x) := by
          rw [← Law.ex_const_mul, ← Law.ex_add, ← ex_average_flipAt i]
          refine Law.ex_mono _ fun x => ?_
          have sign : bitSign (flipAt i x i) = -bitSign (x i) := by
            rw [flipAt, Function.update_self]; exact bitSign_not _
          have := step x (g₀ x) (bitSign (x i) * g₁ x)
          rw [mul_pow, bitSign_sq] at this
          rw [split x x fun _ _ => rfl, split x (flipAt i x) fun j hj => Function.update_of_ne hj _ _, sign]
          linarith
      _ ≤ _ := add_le_add (ih hC c hu')
          (mul_le_mul_of_nonneg_left (ih hC₁ (fun S => c (insert i S)) hu') (by split_ifs <;> norm_num))
      _ ≤ _ := by
          rw [sum_powerset_insert (fresh (mem_powerset_self A)), mul_sum]
          refine add_le_add (sum_le_sum fun S hS => ?_) (sum_le_sum fun S hS => ?_)
          · have := smaller _ (listed ((mem_powerset.1 hS).trans (subset_insert i A))).2
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by positivity)
          · have listed := listed (insert_subset_insert i (mem_powerset.1 hS))
            have surprise : (3 : ℝ) ^ #(insert i S \ C (insert i S)) =
                (if i ∈ C ∅ then 1 else 3) * 3 ^ #(S \ C (insert i S)) := by
              split_ifs with h
              · rw [insert_sdiff_of_mem _ (listed.2 h), one_mul]
              · rw [insert_sdiff_of_notMem _ (mt listed.1 h), card_insert_of_notMem (by simp [fresh hS]), pow_succ']
            rw [← mul_assoc, ← mul_assoc, ← surprise]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (smaller _ listed.2)) (by positivity)

/-- **Lemma 8.4.** Hypercontractivity in which only the surprises cost a factor 3. -/
theorem Predictable.hypercontractivity {C : Finset (Fin n) → Finset (Fin n)} (hC : Predictable C)
    (g : (Fin n → Bool) → ℝ) (W : Set (Fin n → Bool)) :
    (unif (Fin n → Bool)).ex (W.indicator fun x => g x ^ 2) ≤
      ∑ S, 3 ^ (S \ C S).card * Cube.coeff g S ^ 2 * √((unif (Fin n → Bool)).pr (· ∈ reach (C S) W)) := by
  classical
  have := weighted_hypercontractivity univ hC (coeff g) (u := fun x => if x ∈ W then 1 else 0)
    fun x => by split_ifs <;> norm_num
  simp only [powerset_univ, sum_coeff_mul_chi] at this
  refine le_trans (Law.ex_mono _ fun x => ?_) (this.trans (sum_le_sum fun S _ => ?_))
  · by_cases h : x ∈ W <;> simp [h]
  · rw [Law.pr_eq]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Law.ex_mono _ fun x => fiberMax_le fun y hy => ?_))
      (by positivity)
    by_cases h : y ∈ W
    · rw [ite_eq_left h, ite_eq_left ⟨y, hy, h⟩]
    · rw [ite_eq_right h]; split_ifs <;> norm_num

end CoinFlipping
