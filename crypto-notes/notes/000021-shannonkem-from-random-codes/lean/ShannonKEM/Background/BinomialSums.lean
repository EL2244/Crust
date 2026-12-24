import ShannonKEM.Background.TailBounds
/-! This file defines by recursion the binomial sum `Bn u v N f`, the sum of C(N, j) u^j v^(N - j)
f(j) over j ≤ N, and proves basic properties such as linearity in `f`. It also proves that a
monotone predicate on a finite range has a threshold, and a variant of Bernoulli's inequality. -/
noncomputable section
namespace ShannonKEM
open Classical
variable {Ξ : Type} {u v p p' : ℚ} {f g : ℕ → ℚ}

/-- The sum of C(N, j) u^j v^(N - j) f(j) over j ≤ N. For `v = 1 - u` it is the mean of `f` under
the binomial distribution Bin(N, u). -/
def Bn (u v : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | N + 1, f => u * Bn u v N (fun j => f (j + 1)) + v * Bn u v N f
/-- For nonnegative weights, the binomial sum is monotone in `f`. -/
theorem Bn_le (hu : 0 ≤ u) (hv : 0 ≤ v) (N : ℕ) : ∀ {f g : ℕ → ℚ}, (∀ j ≤ N, f j ≤ g j) → Bn u v N f ≤ Bn u v N g := by
  induction N with
  | zero => exact fun h => h 0 (Nat.le_refl _)
  | succ N ih =>
    intro f g h
    have a := Rat.mul_le_mul_of_nonneg_left (ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) fun j q => h _ (by omega)) hu
    have b := Rat.mul_le_mul_of_nonneg_left (ih (f := f) (g := g) fun j q => h _ (by omega)) hv
    exact add_le_add a b
/-- Only the values of `f` up to `N` matter. -/
theorem Bn_congr (N : ℕ) : ∀ {f g : ℕ → ℚ}, (∀ j ≤ N, f j = g j) → Bn u v N f = Bn u v N g := by
  induction N with
  | zero => exact fun h => h 0 (Nat.le_refl _)
  | succ N ih =>
    intro f g h
    rw [Bn, Bn, ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) fun j q => h _ (by omega), ih (f := f) (g := g) fun j q => h _ (by omega)]
theorem Bn_lin (c : ℚ) (N : ℕ) : ∀ f g : ℕ → ℚ, Bn u v N (fun j => c * f j + g j) = c * Bn u v N f + Bn u v N g := by
  induction N with
  | zero => exact fun _ _ => rfl
  | succ N ih => intro f g; simp only [Bn]; rw [ih, ih]; ring
/-- The binomial theorem. -/
theorem Bn_const (c : ℚ) (N : ℕ) : Bn u v N (fun _ => c) = (u + v) ^ N * c := by
  induction N with
  | zero => simp [Bn]
  | succ N ih => simp only [Bn]; rw [ih, pow_succ]; ring
theorem Bn_mul (c : ℚ) (N : ℕ) (f : ℕ → ℚ) : Bn u v N (fun j => c * f j) = c * Bn u v N f := by
  have := Bn_lin (u := u) (v := v) c N f fun _ => 0
  simpa only [Rat.add_zero, Bn_const, Rat.mul_zero] using this
/-- The weights can be moved into the function. -/
theorem Bn_one (N : ℕ) : ∀ f : ℕ → ℚ, Bn u v N f = Bn 1 1 N fun j => u ^ j * v ^ (N - j) * f j := by
  induction N with
  | zero => intro f; simp [Bn]
  | succ N ih =>
    intro f
    simp only [Bn]
    rw [ih, ih f, ← Bn_mul, ← Bn_mul, Rat.one_mul, Rat.one_mul]
    congr 1 <;> refine Bn_congr N fun j q => ?_
    · rw [Nat.add_sub_add_right, pow_succ]; ring
    · rw [Nat.succ_sub q, pow_succ]; ring

/-- The mean of a function with two values. -/
theorem avg_ite [Finite Ξ] [Nonempty Ξ] (a : Ξ → Prop) (x y : ℚ) : (avg fun w => if a w then x else y) = Pr a * x + (1 - Pr a) * y := by
  rw [avg_congr (g := fun w => ind (a w) * (x - y) + y) fun w => by unfold ind; split <;> ring, avg_add, avg_mul', avg_const, Pr]; ring
/-- A property that stays true once it holds, on the numbers up to `N`, holds exactly from some
threshold `τ` on. -/
theorem first (A : ℕ → Prop) (N : ℕ) (h : ∀ j, j < N → A j → A (j + 1)) : ∃ τ ≤ N + 1, ∀ j ≤ N, (τ ≤ j ↔ A j) := by
  induction N with
  | zero =>
    by_cases q : A 0
    · exact ⟨0, by omega, fun j e => by obtain rfl : j = 0 := by omega
                                        simp [q]⟩
    · exact ⟨1, by omega, fun j e => by obtain rfl : j = 0 := by omega
                                        simp [q]⟩
  | succ N ih =>
    obtain ⟨τ, h1, h2⟩ := ih fun j q => h j (by omega)
    by_cases q : A (N + 1)
    · refine ⟨τ, by omega, fun j e => ?_⟩
      by_cases e' : j ≤ N
      · exact h2 j e'
      · obtain rfl : j = N + 1 := by omega
        simp [q, h1]
    · have : ¬ τ ≤ N := fun e => q (h N (by omega) ((h2 N (by omega)).1 e))
      refine ⟨N + 2, by omega, fun j e => ⟨by omega, fun a => ?_⟩⟩
      by_cases e' : j ≤ N
      · have := (h2 j e').2 a; omega
      · obtain rfl : j = N + 1 := by omega
        exact absurd a q
/-- For `0 ≤ x ≤ 1`, the power `(1 - x) ^ U` is at most `1 / (1 + U * x)`. -/
theorem bern {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (U : ℕ) : (1 - x) ^ U * (1 + U * x) ≤ 1 :=
  have h2 : 0 ≤ 1 - x := by linarith
  calc (1 - x) ^ U * (1 + U * x) ≤ (1 - x) ^ U * (1 + x) ^ U :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) U) (by positivity)
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith)
end ShannonKEM
