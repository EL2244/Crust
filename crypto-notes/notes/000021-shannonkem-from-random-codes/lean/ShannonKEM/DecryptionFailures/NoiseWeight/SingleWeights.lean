import ShannonKEM.DecryptionFailures.OneBlock.Moments.NearCodewords
/-! This file turns bounds on the probability that a weight `w` lies in an interval into bounds on
the probability of each single weight. The main result, `point`, shows that if `z` has `l + 1`
entries and `WeightBounds` holds for the one-point intervals `pts 0 z`, then `w` is at most `l` and
takes each value `v` with probability at most `z.getD v 0 / 2 ^ s`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting
/-- The list `pts v z` consists of the triples `(v + i, v + i, τ)`, where `τ` is entry `i` of `z`,
counting from 0. -/
def pts : ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | v, τ :: z => (v, v, τ) :: pts (v + 1) z
/-- Each entry of `z` gives one of these intervals. -/
theorem mem_pts : ∀ (z : List ℕ) v i, i < z.length → (v + i, v + i, z.getD i 0) ∈ pts v z
  | _ :: _, _, 0, _ => List.mem_cons_self
  | _ :: z, v, i + 1, q => List.mem_cons_of_mem _ (by have := mem_pts z (v + 1) i (Nat.lt_of_succ_lt_succ q); rwa [Nat.add_right_comm] at this)
/-- Bounds on all intervals of one point are bounds on the probability of each weight. -/
theorem point {Ω : Type} [Fintype Ω] {w : Ω → ℕ} {l s : ℕ} {z : List ℕ} (h : WeightBounds w l s (pts 0 z)) (q : z.length = l + 1) : Point l w fun v => (z.getD v 0 : ℕ) / (2 ^ s : ℕ) := ⟨h.1, fun v => by
  have p : (0 : ℚ) < (2 ^ s : ℕ) := Rat.natCast_pos.2 (Nat.two_pow_pos _)
  refine Rat.le_of_mul_le_mul_right ?_ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p), Nat.cast_pow]
  by_cases e : v ≤ l
  · exact Rat.le_trans (le_of_eq (congrArg (· * _) (avg_congr fun ω => ind_congr (by dsimp only; omega)))) (h.2 _ (mem_pts z 0 v (by omega)))
  · rw [Pr, avg_congr (g := fun _ => 0 * 0) fun ω => (ind_neg (by have := h.1 ω; omega)).trans (Rat.zero_mul _).symm, avg_mul, Rat.zero_mul, Rat.zero_mul]
    exact Rat.natCast_nonneg⟩
end ShannonKEM.Slots
