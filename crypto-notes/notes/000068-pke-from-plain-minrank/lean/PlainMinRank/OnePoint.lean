import PlainMinRank.OnePoint.Recursion
import PlainMinRank.Rules.Monotone

/-!
# Common-support pads from one point (Section 9)

The recursion works when a step produces more members than it consumes. For support learning with `v` noisy codewords that means
`K < v²` and `K < n`. For plain MinRank, `v` is replaced by almost `n / r`, which gives the hypothesis of Theorem 1.2.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Filter

/-- Support learning is hard at `(x, y, z)`, at every scale. -/
def SupportHardAt (l : Filter Scale) (x y z : ℝ) : Prop :=
  ∀ n k r v : ℕ, 0 < n → x * n ≤ k → y * n ≤ r → v ≤ z * n →
    ∀ᶠ s in l, s.tests.Near s.ε (supportLearning (s.q ^ n) (s.q ^ n) (s.q ^ k) (s.q ^ r) (s.q ^ v)) (unif _)

theorem eventually_forall_le {α : Type} {l : Filter α} {P : ℕ → α → Prop} (d : ℕ) (h : ∀ n ≤ d, ∀ᶠ s in l, P n s) :
    ∀ᶠ s in l, ∀ n ≤ d, P n s := (Set.finite_le_nat d).eventually_all.2 h

/-- Proposition 9.4, with constant exponents. -/
theorem hasPadsOfAllShapes_of_instances {l : Filter Scale} [Regime l] {A V : ℕ} (hA : 2 * V + 3 ≤ A)
    (hard : ∀ u, 0 < u → ∀ᶠ s in l, s.tests.HasInstance s.ε s.q A V u) :
    HasPadsOfAllShapes l (6 * A) (2 * A * (V + 2)) (V + 2) := by
  intro p d g hg hd hp
  refine Regime.absorb (3 * p) ?_
  filter_upwards [Regime.large (l := l) (p + 2), eventually_forall_le p fun n _ => Regime.hasTiling l n,
    eventually_forall_le d fun u _ => hard (u + 1) u.succ_pos] with s large tiling hard
  refine Tests.familyPad_of_instances (T := s.q) (by omega) hA (by omega) (le_trans (Nat.mul_le_mul_right g (by omega)) hd) hp
    (fun n hn => pow_succ' s.q n ▸ tiling n hn) ?_ fun u hu le => ?_
  · exact (Nat.mul_le_mul_right s.q (show p ≤ s.q by omega)).trans
      ((sq s.q).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ u by omega)
    exact hard u (by omega)

/-- Rational exponents between `x / 2` and the smaller of `z` and `1 / 2`. -/
theorem exists_exponents {x z : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hz : x / 2 < z) (bound : ℝ) :
    ∃ A V : ℕ, bound ≤ A ∧ 2 * V + 3 ≤ A ∧ x * A ≤ 2 * V + 1 ∧ V + 2 ≤ z * A := by
  obtain ⟨A, hA⟩ := exists_nat_ge (max bound (max (5 / (1 - x)) (3 / (z - x / 2))))
  rw [max_le_iff, max_le_iff, div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)] at hA
  have below := Nat.le_ceil (x * A / 2)
  have above := Nat.ceil_lt_add_one (show 0 ≤ x * A / 2 by positivity)
  exact ⟨A, ⌈x * A / 2⌉₊, hA.1, (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith [hA.2.1]), by linarith, by linarith [hA.2.2]⟩

/-- Support learning with few matrices and more than `√K` noisy codewords gives common-support pads of all shapes. -/
theorem pads_of_supportLearning {x y z : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hy : y < 1) (hz : x / 2 < z) :
    ∃ ρ lam g₀, ∀ l, Regime l → SupportHardAt l x y z → HasPadsOfAllShapes l ρ lam g₀ := by
  obtain ⟨A, V, large, hA, few, many⟩ := exists_exponents hx hx₁ hz (1 / (1 - y))
  rw [div_le_iff₀ (by linarith)] at large
  refine ⟨_, _, _, fun l _ hard => hasPadsOfAllShapes_of_instances hA fun u hu => ?_⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ A by omega)
  have hr' : (A : ℝ) = r + 1 := by exact_mod_cast hr
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg u)
  exact (hard (A * u) ((2 * V + 1) * u) (r * u) ((V + 1) * u) (Nat.mul_pos (by omega) hu) (by push_cast; linarith [scale few])
    (by push_cast; linarith [scale (show y * A ≤ r by linarith)])
    (by push_cast; linarith [scale (show V + 1 ≤ z * A by linarith)])).mono fun s h =>
    ⟨r * u, _, 0, zero_add _, by rw [hr]; linarith, h⟩

/-- **One hard point with few matrices gives common-support pads of all shapes.** -/
theorem pads_of_fewMatrices {x y : ℝ} (point : FewMatrices x y) :
    ∃ ρ lam g₀, ∀ l, Regime l → HardAt l x y → HasPadsOfAllShapes l ρ lam g₀ := by
  obtain ⟨hx, -, hx₁, below⟩ := point
  obtain ⟨A, V, -, hA, few, many⟩ := exists_exponents (z := 1 - y) hx hx₁ (by linarith) 0
  refine ⟨_, _, _, fun l _ hard => hasPadsOfAllShapes_of_instances hA fun u hu => ?_⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show V + 2 ≤ A by omega)
  have hr' : (A : ℝ) = r + (V + 2) := by exact_mod_cast hr
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg u)
  exact (hard (A * u) ((2 * V + 1) * u) (r * u) (Nat.mul_pos (by omega) hu) (by push_cast; linarith [scale few])
    (by push_cast; linarith [scale (show y * A ≤ r by linarith)])).mono fun s h =>
    ⟨r * u, 0, (V + 1) * u, rfl, by rw [hr]; linarith, near_minRank_iff.1 h⟩

end PlainMinRank
