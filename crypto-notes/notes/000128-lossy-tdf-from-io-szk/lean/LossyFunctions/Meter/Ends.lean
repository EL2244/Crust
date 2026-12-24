import LossyFunctions.Meter.Reweighted
import LossyFunctions.Meter.Pairwise
import LossyFunctions.Meter.Tools

/-!
# The weights leave the two extremes as they are

Lemma 9.9. The only danger is that the weighted sampler might nearly always fail. But each value has a weight of
`1 / 4m` or more with probability at least 1/2, and by Chebyshev's inequality such values carry their share of the
probability.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- The weight is at least `1 / 4m`. -/
def Heavy {m : ℕ} (j : ℕ) (ρ : Fin m → Str m) : Prop := 2 ^ m ≤ 4 * m * wait j ρ

/-- A weight is heavy with probability at least 1/2. -/
theorem half_le_pr_heavy {j m : ℕ} (two : 2 ≤ m) (le : j ≤ m) : 1 / 2 ≤ (unif (Fin m → Str m)).pr (Heavy j) := by
  unfold Heavy
  have large : 2 * m ≤ 2 ^ m := Nat.mul_le_pow (by omega) m
  have below := Nat.mul_div_le (2 ^ m) (2 * m)
  have above := Nat.lt_mul_div_succ (2 ^ m) (b := 2 * m) (by omega)
  have pos := Nat.div_pos large (by omega)
  have le_all := Nat.div_le_self (2 ^ m) (2 * m)
  generalize 2 ^ m / (2 * m) = A at below above pos le_all
  have tail : ((unif (Fin m → Str m)).pr fun ρ => A ≤ wait j ρ) = (1 - A / (2 ^ m : ℕ)) ^ j := by
    rw [← pr_le_firstBus (Nat.two_pow_pos m) le_all, Law.pr_eq, Law.pr_eq, ← ex_wait le]
  refine le_trans ?_ (Law.pr_mono _ (E := fun ρ => A ≤ wait j ρ) fun ρ h => le_trans ?_ (Nat.mul_le_mul_left _ h))
  · have total : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
    have one : (A / (2 ^ m : ℕ) : ℝ) ≤ 1 := (div_le_one total).2 (Nat.cast_le.2 le_all)
    have few : 2 * j * (A / (2 ^ m : ℕ) : ℝ) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one total]
      exact_mod_cast (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 le)).trans below
    rw [tail, sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) j)
  · linarith [Nat.le_mul_of_pos_right (2 * m) pos]

theorem centered_heavy_le {j m : ℕ} (two : 2 ≤ m) (le : j ≤ m) (ρ : Fin m → Str m) :
    1 / 2 + IsPRF.centered (Heavy j) ρ ≤ 4 * m * weight j ρ := by
  have half := half_le_pr_heavy two le
  rw [IsPRF.centered]
  split_ifs with heavy
  · have : 1 ≤ 4 * m * weight j ρ := by
      rw [weight, ← mul_div_assoc, one_le_div (by positivity)]
      exact_mod_cast heavy
    linarith
  · linarith [show 0 ≤ m * weight j ρ by unfold weight; positivity]

variable [Regime] [Attackers] {u ℓ n m : Scale} {γ : Index → ℝ} {Y : Index → Type} [∀ i, Bits (Y i)]
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {G : ∀ i, (Y i → ℝ) → ℝ} {buses : ∀ i, Y i → ℕ} {k : Index → ℕ}
  {f : ∀ i, Str (k i) → Y i → Fin (m i) → Str (m i)} {μ : ∀ i, Y i → ℝ}

namespace IsWeighting
variable [∀ i, Data (Y i)] (W : IsWeighting u ℓ n m γ G buses f)
include W

/-- **Lemma 9.9,** at the bottom of the ladder. -/
theorem few {S : ∀ i, Finset (Y i)} (hμ : Sampled m μ) (hS : Exp ℓ fun i => (S i).card)
    (zero : ∀* i, ∀ y ∉ S i, μ i y = 0) : (fun i => weighted (G i) (buses i) (f i) (μ i)) ~[u] fun _ => 0 :=
  .ex_const _ fun key =>
    W.test.few (Samples.div_four (W.sampled hμ key)) hS (zero.mono fun i h y out => by simp [h y out])

/-- **Lemma 9.9,** at the top. -/
theorem many (un : u ≪ n) (hY : Short n Y) (hμ : Sampled m μ) (unlikely : ∀* i, ∀ y, μ i y ≤ 1 / 2 ^ (3 * n i))
    {M : Index → ℕ} (hM : Poly m M) (often : ∀* i, 1 ≤ M i * ∑ y, μ i y) :
    (fun i => weighted (G i) (buses i) (f i) (μ i)) ~[u] γ := by
  -- The heavy values almost always carry their share of the probability.
  let deviation (i key) : ℝ := ∑ y, μ i y * IsPRF.centered (Heavy (buses i y)) (f i key y)
  have variance := W.prf.variance (E := fun i y => Heavy (buses i y)) (μ := μ) un hY (by small [W.buses_small])
    ((unlikely.and (Samples.mem_unit hμ)).mono fun i h y => ⟨(h.2 () y).1,
      (h.1 y).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))⟩)
    ((Samples.sum_le_one hμ).mono fun _ h => h ())
  have rare := variance.markov (fun _ _ => sq_nonneg _) (fun i => (4 * M i) ^ 2) (by small)
    (bad := fun i key => 1 ≤ 4 * M i * -deviation i key) fun i key h =>
      (one_le_pow₀ (n := 2) h).trans (by push_cast; rw [mul_pow _ (-_), neg_sq])
  obtain ⟨B, hB, bound⟩ := W.test.bounded
  refine .ex_const_unless _ _ rare hB (bound.mono fun _ h _ => h _) fun key good => ?_
  -- Then the weighted sampler still succeeds often, and its values are still unlikely.
  refine W.test.many (M := fun i => 64 * M i * m i) (Samples.div_four (W.sampled hμ key)) ?unlikely (by small) ?often
  case unlikely =>
    filter_upwards [unlikely, Samples.mem_unit hμ] with i unlikely mem y
    have one : weight (buses i y) (f i (key i) y) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast wait_le _ _)
    linarith [unlikely y, (mem () y).1, mul_le_of_le_one_right (mem () y).1 one]
  case often =>
    filter_upwards [good, often, Samples.mem_unit hμ, m.two_le] with i good often mem two
    have total : (∑ y, μ i y) / 2 + deviation i (key i) ≤
        16 * m i * ∑ y, μ i y * weight (buses i y) (f i (key i) y) / 4 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      linarith [mul_le_mul_of_nonneg_left (centered_heavy_le two (W.buses_le i y) (f i (key i) y)) (mem () y).1]
    push_cast
    linarith [mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α := ℝ) (M i)), not_le.1 good]

end IsWeighting

end LossyFunctions.Meter
