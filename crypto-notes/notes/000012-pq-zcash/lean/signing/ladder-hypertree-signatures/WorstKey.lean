import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Finset
namespace LadderHypertree

/-! The last two steps of Theorem 4, on finite probability spaces. -/

/-- the mean of M independent copies of Y has variance at most E[Y²]/M -/
theorem mean_variance {A : Type} [Fintype A] (M : ℕ) (hM : 0 < M) (p Y : A → ℝ) (p1 : ∑ a, p a = 1)
    (σ : ℝ) (h : ∑ a, p a * Y a ^ 2 ≤ σ) :
    ∑ f : Fin M → A, (∏ i, p (f i)) * ((∑ i, Y (f i)) / M - ∑ a, p a * Y a) ^ 2 ≤ σ / M := by
  classical
  set m := ∑ a, p a * Y a with hm
  set v := ∑ a, p a * (Y a - m) ^ 2 with hv
  have z : ∑ a, p a * (Y a - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p1]; ring
  have vσ : v ≤ σ := by
    have : v = ∑ a, p a * Y a ^ 2 - m ^ 2 := by
      have : ∀ a, p a * (Y a - m) ^ 2 = p a * Y a ^ 2 - 2 * m * (p a * Y a) + m ^ 2 * p a := fun a => by ring
      simp only [hv, this, sum_add_distrib, sum_sub_distrib, ← mul_sum, p1, ← hm]; ring
    nlinarith [sq_nonneg m]
  have key : ∀ n : ℕ, (∑ f : Fin n → A, ∏ i, p (f i)) = 1 ∧
      (∑ f : Fin n → A, (∏ i, p (f i)) * ∑ i, (Y (f i) - m)) = 0 ∧
      (∑ f : Fin n → A, (∏ i, p (f i)) * (∑ i, (Y (f i) - m)) ^ 2) = n * v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      have sp : ∀ F : (Fin (n+1) → A) → ℝ, ∑ f, F f = ∑ a, ∑ g : Fin n → A, F (Fin.cons a g) := fun F => by
        rw [← (Fin.consEquiv fun _ => A).sum_comp, Fintype.sum_prod_type]; rfl
      refine ⟨?_, ?_, ?_⟩ <;> rw [sp] <;>
        simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      · simp only [← mul_sum, i0, mul_one, p1]
      · have : ∀ a (g : Fin n → A), p a * (∏ i, p (g i)) * (Y a - m + ∑ i, (Y (g i) - m)) =
            p a * (Y a - m) * (∏ i, p (g i)) + p a * ((∏ i, p (g i)) * ∑ i, (Y (g i) - m)) := fun a g => by ring
        simp only [this, sum_add_distrib, ← mul_sum, i0, i1, mul_one, mul_zero, z, sum_const_zero, add_zero]
      · have : ∀ a (g : Fin n → A), p a * (∏ i, p (g i)) * (Y a - m + ∑ i, (Y (g i) - m)) ^ 2 =
            p a * (Y a - m) ^ 2 * (∏ i, p (g i)) + 2 * (p a * (Y a - m)) * ((∏ i, p (g i)) * ∑ i, (Y (g i) - m))
              + p a * ((∏ i, p (g i)) * (∑ i, (Y (g i) - m)) ^ 2) := fun a g => by ring
        simp only [this, sum_add_distrib, ← mul_sum, i0, i1, i2, mul_one, mul_zero, sum_const_zero, add_zero,
          ← sum_mul, p1, ← hv]
        push_cast; ring
  have c : (0:ℝ) < M := by exact_mod_cast hM
  have e : ∀ f : Fin M → A, (∏ i, p (f i)) * ((∑ i, Y (f i)) / M - m) ^ 2 =
      (∏ i, p (f i)) * (∑ i, (Y (f i) - m)) ^ 2 / (M:ℝ) ^ 2 := fun f => by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  simp only [e, ← sum_div, (key M).2.2]
  rw [div_le_div_iff₀ (by positivity) c]; nlinarith [mul_le_mul_of_nonneg_left vσ (mul_pos c c).le]

/-- the worst key: any choice u(ω) of the key, and no independence between keys -/
theorem worst_key {Ω U : Type} [Fintype Ω] [Fintype U] (p : Ω → ℝ) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (X : U → Ω → ℝ) (b v : ℝ) (hb : ∀ u, ∑ a, p a * X u a ≤ b)
    (hv : ∀ u, ∑ a, p a * (X u a - ∑ a', p a' * X u a') ^ 2 ≤ v) (u : Ω → U) :
    ∑ a, p a * max 0 (X (u a) a - b) ≤ √(Fintype.card U * v) := by
  apply Real.le_sqrt_of_sq_le
  calc (∑ a, p a * max 0 (X (u a) a - b)) ^ 2
      ≤ (∑ a, p a) * ∑ a, p a * (max 0 (X (u a) a - b)) ^ 2 :=
        sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun a _ => p0 a)
          (fun a _ => mul_nonneg (p0 a) (sq_nonneg _)) (fun a _ => by ring)
    _ ≤ ∑ a, ∑ w, p a * (X w a - ∑ a', p a' * X w a') ^ 2 := by
        rw [p1, one_mul]
        refine sum_le_sum fun a _ => le_trans (mul_le_mul_of_nonneg_left ?_ (p0 a))
          (single_le_sum (f := fun w => p a * (X w a - ∑ a', p a' * X w a') ^ 2)
            (fun w _ => mul_nonneg (p0 a) (sq_nonneg _)) (mem_univ (u a)))
        have := hb (u a)
        rcases le_total 0 (X (u a) a - b) with h | h
        · rw [max_eq_right h]; exact pow_le_pow_left₀ h (by linarith) 2
        · rw [max_eq_left h]; simpa using sq_nonneg _
    _ ≤ _ := by rw [sum_comm]; simpa using sum_le_sum (s := univ) fun w _ => hv w
#print axioms mean_variance
#print axioms worst_key
end LadderHypertree
