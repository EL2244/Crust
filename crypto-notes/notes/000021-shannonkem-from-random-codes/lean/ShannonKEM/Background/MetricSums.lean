import ShannonKEM.Background.TermOfSum
import ShannonKEM.Specification.Sampler.FirstPassingDraw
/-! The total metric of a codeword is a sum of independent metrics, one for each inner block. The mean
of a function of that total is bounded by adding the blocks one at a time (`chain`). -/
noncomputable section
namespace ShannonKEM.Tables.Metrics
open Classical Counting
variable {Ξ : Type} {s θ : ℚ}
theorem back (st : s * θ = 1) (k : ℕ) : s ^ k * θ ^ k = 1 := by rw [← mul_pow, st, one_pow]
variable [Finite Ξ] [Nonempty Ξ]
/-- Add up independent metrics, one for each block in `W`. If adding any one of them turns `ψ k`
into at most `ψ (k + 1)` on average, then `ψ 0` of the total has mean at most `ψ (cn W) 0`. -/
theorem chain : ∀ {n : ℕ} (W : Fin n → Prop) [DecidablePred W] (sc : Fin n → Ξ → ℕ) (ψ : ℕ → ℕ → ℚ), (∀ k i y, W i → (avg fun x => ψ k (sc i x + y)) ≤ ψ (k + 1) y) →
    (avg fun g : Fin n → Ξ => ψ 0 (∑ i, if W i then sc i (g i) else 0)) ≤ ψ (cn W) 0
  | 0, W, _, _, ψ, _ => by rw [avg_nil _ Fin.elim0, cn_nil]; exact Rat.le_refl
  | n + 1, W, _, sc, ψ, h => by
    rw [avg_cons, cn_succ]
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    by_cases w : W 0
    · simp only [ite_eq_left w]
      exact Rat.le_trans (avg_le fun G => h 0 0 _ w) (chain (fun i => W i.succ) (fun i => sc i.succ) (fun k => ψ (k + 1)) fun k i y => h (k + 1) i.succ y)
    · simp only [ite_eq_right w, Nat.zero_add, avg_const, Nat.add_zero]
      exact chain (fun i => W i.succ) (fun i => sc i.succ) ψ fun k i y => h k i.succ y
omit [Finite Ξ] [Nonempty Ξ] in
theorem Bn_nn (N : ℕ) {f : ℕ → ℚ} (h : ∀ j, 0 ≤ f j) : 0 ≤ Bn (1 / 2) (1 / 2) N f := by
  have := Bn_le (u := 1 / 2) (v := 1 / 2) (by norm_num) (by norm_num) N (f := fun _ => 0) fun j _ => h j
  rwa [Bn_const, Rat.mul_zero] at this
end ShannonKEM.Tables.Metrics
