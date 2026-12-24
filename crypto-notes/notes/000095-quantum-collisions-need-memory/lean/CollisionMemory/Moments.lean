import CollisionMemory.Statements
import CollisionMemory.Clusters.Tiers
import CollisionMemory.Moments.Repeats
import CollisionMemory.Moments.Resampling
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Sums

/-!
# Moments of iterated differences (Lemmas 6.3 and 10.6)

A quantum search reacts to the value that it is looking for as if it had read `d²` positions. But it can favor only a small
fraction of the values that strongly. The proof plays a bound that holds on average against one that always holds.

- `Moments/Energy` and `Run` write the state and its differences as sums over histories.
- `OneQuery` has the two bounds for one query at one position, and `Blocks` adds them up over queries and tuples.
- `Fourier`, `Logarithm` and `Interpolation` bound a difference by their geometric mean.
- `Resampling` draws the conclusion for a uniform input, and `Repeats` and this file pass to values in tiers.
-/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum Moments
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype E] {B : ℕ}

namespace Moments

/-- A bound on the total rate of the clusters in tier `l`. -/
def tierRate (B l : ℕ) : ℝ := if 5 * B ≤ l then (l : ℝ)⁻¹ else 0

theorem tierRate_nonneg (B l : ℕ) : 0 ≤ tierRate B l := by unfold tierRate; split_ifs <;> positivity

theorem sum_tierRate_le (many_tiers : 1000 ≤ B) : ∑ l : Fin (6 * B), tierRate B l ≤ 0.1824 := by
  have top : (range (6 * B)).filter (5 * B ≤ ·) = Ioc (5 * B - 1) (6 * B - 1) := by
    ext l
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have low : (0 : ℝ) < (5 * B - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have high : (0 : ℝ) < (6 * B - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have ratio : ((20000 * (6 * B - 1) : ℕ) : ℝ) ≤ (24001 * (5 * B - 1) : ℕ) := Nat.cast_le.2 (by omega)
  have series : 24001 / 20000 ≤ Real.exp 0.1824 := by numerical
  rw [Fin.sum_univ_eq_sum_range (tierRate B)]
  simp only [tierRate]
  rw [← sum_filter, top]
  refine (Real.sum_Ioc_inv_le_log_sub_log (by omega) (by omega)).trans ?_
  rw [← Real.log_div high.ne' low.ne', Real.log_le_iff_le_exp (div_pos high low)]
  refine le_trans ((div_le_iff₀ low).2 ?_) series
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ratio
  linarith

/-- Within a tier, the rates of the values are at most uniform. -/
theorem sum_rates_le [NeZero B] (many_tiers : 1000 ≤ B) {k : ℕ} {H : (Fin k → Rank Y B) → ℝ} {bound : ℝ}
    (nonneg : ∀ y, 0 ≤ H y) (bound_nonneg : 0 ≤ bound)
    (h : ∀ l : Fin k → Fin (6 * B), ((unif (Fin k → Y)).ex fun y => H fun i => rank (l i, y i)) ≤ bound) :
    ∑ y, (∏ i, (tiers Y B).rate (y i)) * H y ≤ 0.1824 ^ k * bound := by
  have rate (l : Fin (6 * B)) (y : Y) : (tiers Y B).rate (rank (l, y)) ≤ tierRate B l / Fintype.card Y := by
    unfold tierRate
    split_ifs with top
    · exact (rate_le l y).trans_eq (by rw [← div_div, one_div])
    · rw [rate_of_low (not_le.1 top), zero_div]
  let split : (Fin k → Fin (6 * B)) × (Fin k → Y) ≃ (Fin k → Rank Y B) :=
    ⟨fun p i => rank (p.1 i, p.2 i), fun y => (fun i => (rank.symm (y i)).1, fun i => (rank.symm (y i)).2),
      fun _ => by simp, fun _ => by simp⟩
  rw [← split.sum_comp, Fintype.sum_prod_type]
  calc _ ≤ ∑ l : Fin k → Fin (6 * B), (∏ i, tierRate B (l i)) * bound := by
        refine sum_le_sum fun l _ => le_trans ?_ (mul_le_mul_of_nonneg_left (h l) (prod_nonneg fun _ _ => tierRate_nonneg _ _))
        rw [ex_unif, sum_div, mul_sum]
        refine sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right
          (prod_le_prod₀ (fun _ _ => (tiers Y B).rate_nonneg _) fun i _ => rate (l i) (y i)) (nonneg _)).trans_eq ?_
        rw [prod_div_distrib, prod_const, Fintype.card_fun, Nat.cast_pow, div_mul_eq_mul_div, mul_div_assoc]
        rfl
    _ = (∑ l : Fin (6 * B), tierRate B l) ^ k * bound := by
        rw [← sum_mul, ← Fin.prod_const k, Fintype.prod_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => tierRate_nonneg _ _) (sum_tierRate_le many_tiers) k) bound_nonneg

/-- Joining a cluster either leaves the value of a position alone or replaces it. So `Σ_k` is at most the sum of the
differences that always replace it. -/
theorem exists_sensitivity_le (Ψ : HistorySum X Y E) {k : ℕ} (y : Fin k → Rank Y B) :
    ∃ new : Finset (Fin k) → Y, (∀ A, A ≠ ∅ → ∃ i ∈ A, new A = (rank.symm (y i)).2) ∧ ∀ g : X → Rank Y B,
      sensitivity k y (fun g => Ψ (product fun j => always (values g j))) g ≤
        ∑ J : Fin k → X, normSq (Ψ (product (changed (values g) new J))) := by
  have pick (A : Finset (Fin k)) : ∃ v : Y, A ≠ ∅ → ∃ i ∈ A, v = (rank.symm (y i)).2 ∧ lowest y A = y i := by
    by_cases h : A = ∅
    · exact ⟨Classical.arbitrary Y, fun ne => absurd h ne⟩
    · obtain ⟨i, mem, eq⟩ := exists_mem_eq_inf A (nonempty_iff_ne_empty.2 h) fun i => (y i : WithTop (Rank Y B))
      exact ⟨_, fun _ => ⟨i, mem, rfl, eq⟩⟩
  choose new spec using pick
  refine ⟨new, fun A h => (spec A h).imp fun i hi => ⟨hi.1, hi.2.1⟩, fun g => ?_⟩
  refine (sensitivity_le Ψ k y (fun _ r => always (rank.symm r).2) g).trans
    (sum_le_sum fun J _ => normSq_product_le Ψ fun j => ?_)
  by_cases h : block J j = ∅
  · exact ⟨1, norm_one.le, by rw [changed, ite_eq_left h, h, one_smul]; rfl⟩
  obtain ⟨i, -, value, low⟩ := spec _ h
  rw [changed, ite_eq_right h, value, low]
  change ∃ s : ℂ, ‖s‖ ≤ 1 ∧ always (rank.symm (max (g j) (y i))).2 - always (rank.symm (g j)).2 = _
  rcases le_total (g j) (y i) with le | le
  · exact ⟨1, norm_one.le, by rw [max_eq_right le, one_smul]; rfl⟩
  · exact ⟨0, by simp, by rw [max_eq_left le, sub_self, zero_smul]⟩

theorem sensitivity_nonneg {Γ : Type} [LinearOrder Γ] (k : ℕ) (y : Fin k → Γ) (G : (X → Γ) → Ket E) (g : X → Γ) :
    0 ≤ sensitivity k y G g := by
  induction k generalizing G with
  | zero => exact normSq_nonneg _
  | succ k ih => exact sum_nonneg fun _ _ => ih _ _

end Moments

/-- **In root mean square, `d` queries depend on the input as if they had read `d Λ(d)` positions.** The number 0.1824 is the
total rate of the clusters. The memory is not bounded here: `S` only sets how large a factor we are willing to lose. -/
theorem QueryState.hasMoments {d D S B : ℕ} [NeZero B] {G : (X → Y) → Ket E} (state : QueryState d D G)
    (S_pos : 1 ≤ S) (S_le : S ≤ d) (many_tiers : 1000 ≤ B) :
    (tiers Y B).HasMoments (√0.1824 * d * Λ d S) (Real.exp (S / 160)) fun g => G (values g) := by
  obtain ⟨A, t, V, t_le, -, isometry, rfl⟩ := state
  intro k
  choose new chosen bound using exists_sensitivity_le (B := B) (k := k) (V.mulVecLin.comp (run A t))
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, isometry.normSq_mulVec, run_always] at bound
  refine (sum_rates_le many_tiers (bound := Real.exp (S / 40) * ((d * Λ d S) ^ 2) ^ k)
    (fun y => Law.ex_nonneg _ _ fun _ => sq_nonneg _) (by positivity) fun l => ?_).trans_eq ?_
  · have moment := ex_sum_changed_sq_le A t_le S_pos S_le (new := fun y : Fin k → Y => new fun i => rank (l i, y i))
      fun y A h => by simpa only [Equiv.symm_apply_apply] using chosen (fun i => rank (l i, y i)) A h
    have uniform : law (values : (X → Rank Y B) → X → Y) = unif (X → Y) := by
      have : Nonempty (Fin (6 * B)) := ⟨⟨0, by omega⟩⟩
      refine (law_pi_eq_pi fun (_ : X) (r : Rank Y B) => (rank.symm r).2).trans
        ((congrArg Law.pi (funext fun _ => Law.ext' fun φ => ?_)).trans (unif_fun X Y).symm)
      rw [ex_law, ex_unif_equiv rank.symm fun p : Fin (6 * B) × Y => φ p.2, ex_unif_pair]
      exact Law.ex_const _ ((unif Y).ex φ)
    rw [Fintype.card_fin] at moment
    refine le_trans (Law.ex_mono _ fun y => ?_) moment
    rw [← ex_unif_comp uniform]
    exact Law.ex_mono _ fun g => pow_le_pow_left₀ (Moments.sensitivity_nonneg _ _ _ _) (bound _ g) 2
  · rw [← Real.exp_nat_mul, pow_mul, mul_assoc (√0.1824), mul_pow (√0.1824), Real.sq_sqrt (by norm_num), mul_pow (0.1824 : ℝ),
      mul_left_comm]
    congr 2
    push_cast
    ring

end CollisionMemory
