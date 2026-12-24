import Shared.Complexity.Math.Log2
import Shared.Cryptography.Levels
import WeightedVote.Definitions.Security
import WeightedVote.Definitions.Trees

/-!
# Every attacker has a tree of the right height

In a tree that is too short, queries collide. In one that is too tall, the dimension is so small that the assumption no
longer protects it. A constant height is right against an attacker of polynomial size, and a height of order `lg lg N`
against one of quasi-polynomial size.
-/

namespace WeightedVote
open Complexity Cryptography Filter

/-- With indices of `l` bits, the height `h` is right for attackers of size `S`. The table at the root has `(2 ^ l) ^ 2 ^ h`
entries, `P` is the security of the weak function, and `c` leaves room for polynomial losses on both sides. -/
structure RightHeight (P : ℕ → ℕ → ℝ → Prop) (c l S h : ℕ) : Prop where
  pos : 0 < h
  occurs : h * h ≤ l
  tall : (S * 2 ^ l) ^ c ≤ (2 ^ l) ^ 2 ^ h
  secure : P (2 ^ (l / h)) (((2 ^ l) ^ 2 ^ h) ^ c) (1 / (((2 ^ l) ^ 2 ^ h) ^ c : ℕ))

variable {P : ℕ → ℕ → ℝ → Prop} {l h : ℕ}

theorem le_two_pow_indexLength (N : ℕ) : N ≤ 2 ^ indexLength N := Nat.lt_log2_self.le

theorem tendsto_indexLength : Tendsto indexLength atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun N le =>
    (Nat.pow_le_pow_iff_right one_lt_two).1 (le.trans (le_two_pow_indexLength N))⟩

/-- In every tree, the logarithm `l / h` of the dimension is at least of order `√l`. -/
theorem le_of_height (pos : 0 < h) (occurs : h * h ≤ l) : l ≤ 2 * h * (l / h) ∧ l ≤ 2 * (l / h) * (l / h) := by
  have le : h ≤ l / h := (Nat.le_div_iff_mul_le pos).2 occurs
  have first : l ≤ 2 * h * (l / h) :=
    calc l ≤ h * (l / h + 1) := (Nat.lt_mul_div_succ l pos).le
      _ ≤ h * (2 * (l / h)) := Nat.mul_le_mul_left h (by omega)
      _ = _ := by ring
  exact ⟨first, first.trans (by gcongr)⟩

/-- So the dimensions of all the trees tend to infinity. -/
theorem eventually_all_dimensions {p : ℕ → Prop} (hp : ∀ᶠ M in atTop, p M) :
    ∀ᶠ l in atTop, ∀ h, 0 < h → h * h ≤ l → p (2 ^ (l / h)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_gt_atTop (2 * b * b)] with l large h pos occurs
  refine hb _ (le_trans (not_lt.1 fun lt => large.not_ge ?_) Nat.lt_two_pow_self.le)
  exact (le_of_height pos occurs).2.trans (by gcongr)

/-- Against size `N ^ d`, a constant height is right. -/
theorem rightHeight_polynomially (secure : Polynomially P) (mono : Monotonic P) (c d : ℕ) :
    ∀ᶠ N in atTop, ∃ h, RightHeight P c (indexLength N) (N ^ d) h := by
  obtain ⟨h, pos, tall⟩ : ∃ h, 0 < h ∧ (d + 1) * c ≤ 2 ^ h :=
    ⟨(d + 1) * c + 1, Nat.succ_pos _, (Nat.le_succ _).trans Nat.lt_two_pow_self.le⟩
  filter_upwards [tendsto_indexLength.eventually (eventually_all_dimensions (secure (2 * h * 2 ^ h * c))),
    tendsto_indexLength.eventually (eventually_ge_atTop (h * h))] with N secure occurs
  have hN := le_two_pow_indexLength N
  generalize indexLength N = l at *
  refine ⟨h, pos, occurs, ?_, mono.of_le (secure h pos occurs) (by positivity) ?_⟩
  · calc (N ^ d * 2 ^ l) ^ c ≤ ((2 ^ l) ^ d * 2 ^ l) ^ c := by gcongr
      _ = (2 ^ l) ^ ((d + 1) * c) := by rw [← pow_succ, ← pow_mul (2 ^ l)]
      _ ≤ _ := Nat.pow_le_pow_right l.two_pow_pos tall
  · simp only [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    calc l * 2 ^ h * c ≤ 2 * h * (l / h) * 2 ^ h * c := by gcongr; exact (le_of_height pos occurs).1
      _ = _ := by ring

/-- A height with about `l ^ d` leaves occurs for all large `l`. -/
theorem eventually_height_with_leaves {d : ℕ} (pos : 0 < d) :
    ∀ᶠ l in atTop, ∃ h, 0 < h ∧ h * h ≤ l ∧ l ^ d ≤ 2 ^ h ∧ 2 ^ h ≤ (2 * l) ^ d := by
  filter_upwards [eventually_exists_log 3 (2 * d * (2 * d) + 1), eventually_gt_atTop 0] with l ⟨g, large, le, cube⟩ hl
  have log : 2 ^ l.log2 ≤ l := Nat.log2_self_le hl.ne'
  have short : l.log2 + 1 ≤ 2 * g := by
    have := (Nat.pow_le_pow_iff_right one_lt_two).1 (log.trans le)
    omega
  refine ⟨(l.log2 + 1) * d, Nat.mul_pos (Nat.succ_pos _) pos, ?_, pow_le_two_pow_log2 l d, ?_⟩
  · calc _ ≤ 2 * g * d * (2 * g * d) := by gcongr
      _ = g ^ 2 * (2 * d * (2 * d)) := by ring
      _ ≤ g ^ 2 * g := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := cube
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) d

/-- Against size `2 ^ (lg N) ^ d`, a height with about `(lg N) ^ (d + 1)` leaves is right. -/
theorem rightHeight_quasiPolynomially (secure : QuasiPolynomially P) (mono : Monotonic P) (c d : ℕ) :
    ∀ᶠ N in atTop, ∃ h, RightHeight P c (indexLength N) (2 ^ N.log2 ^ d) h := by
  filter_upwards [tendsto_indexLength.eventually (eventually_all_dimensions (secure (4 * (d + 3)))),
    tendsto_indexLength.eventually (eventually_height_with_leaves (d := d + 1) d.succ_pos),
    tendsto_indexLength.eventually (eventually_ge_atTop (2 * c + 3))] with N secure ⟨h, pos, occurs, many, few⟩ large
  have hN : N.log2 ≤ indexLength N := Nat.le_succ _
  generalize indexLength N = l at *
  refine ⟨h, pos, occurs, ?_, mono.of_le (secure h pos occurs) (by positivity) ?_⟩
  · simp only [← pow_add, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have a : N.log2 ^ d ≤ l ^ (d + 1) := (Nat.pow_le_pow_left hN d).trans (Nat.pow_le_pow_right (by omega) d.le_succ)
    have b : l ≤ l ^ (d + 1) := Nat.le_self_pow d.succ_ne_zero l
    calc (N.log2 ^ d + l) * c ≤ 2 * 2 ^ h * c := Nat.mul_le_mul_right c (by omega)
      _ = 2 * c * 2 ^ h := by ring
      _ ≤ l * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
  · simp only [Nat.log2_two_pow, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have root := (le_of_height pos occurs).2
    generalize l / h = m at root
    have two : 2 ≤ m := by
      by_contra lt
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      all_goals omega
    calc l * 2 ^ h * c ≤ 2 * l * (2 * l) ^ (d + 1) * (2 * l) := by gcongr <;> omega
      _ = (2 * l) ^ (d + 3) := by ring
      _ ≤ (m * (m * m * m)) ^ (d + 3) := Nat.pow_le_pow_left (Nat.mul_le_mul two (root.trans (by gcongr))) _
      _ = m ^ (4 * (d + 3)) := by rw [pow_mul]; congr 1; ring

end WeightedVote
