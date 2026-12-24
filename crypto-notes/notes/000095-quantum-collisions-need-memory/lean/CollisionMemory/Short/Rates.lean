import CollisionMemory.Analysis.GramOrder

/-!
# Changing the rate at which one position joins clusters

If a position joins each cluster at the rate `p'` instead of `p ≤ p'`, then each of its values becomes more likely by a
factor of at most `p'/p`, whatever the clusters are. This is because a maximum is due to a single cluster. It is our
reason for taking the maximum: a sum can depend on any number of clusters.

Here `k y` is the kernel of the clusters with the value `y` on the other positions, and `a` is the threshold of a character
at this position.
-/

noncomputable section
namespace CollisionMemory.Short
open Finset ComplexConjugate
variable {α Γ : Type} [LinearOrder Γ]

/-- The chance of joining at least one of `n` clusters is a concave function of the rate. -/
theorem join_concave {r p p' : ℝ} (pos : 0 < p) (le : p ≤ p') (le_r : p' ≤ r) (n : ℕ) :
    r ^ n - (r - p') ^ n ≤ p' / p * (r ^ n - (r - p) ^ n) := by
  have secants := (convexOn_pow n).secant_mono (a := r) (x := r - p') (y := r - p) (pos.le.trans (le.trans le_r))
    (sub_nonneg.2 le_r) (sub_nonneg.2 (le.trans le_r)) (by linarith) (by linarith) (by linarith)
  simp only [sub_sub_cancel_left, div_neg, ← neg_div, neg_sub] at secants
  exact ((div_le_iff₀ (pos.trans_le le)).1 secants).trans_eq (by ring)

theorem rate_comparison {k : Γ → α → α → ℂ} (gram : ∀ y, IsGram (k y)) (a : α → Γ) {r p p' : ℝ} (pos : 0 < p)
    (le : p ≤ p') (le_r : p' ≤ r) (s : Finset Γ) :
    (fun u v => Complex.exp (∑ y ∈ s, (if y ≤ a u ∧ y ≤ a v then r else r - p' : ℝ) * k y u v)) ≼
      fun u v => (p' / p : ℝ) * Complex.exp (∑ y ∈ s, (if y ≤ a u ∧ y ≤ a v then r else r - p : ℝ) * k y u v) := by
  have ratio : 1 ≤ p' / p := (one_le_div pos).2 le
  have below (y : Γ) : IsGram fun u v => if y ≤ a u ∧ y ≤ a v then 1 else 0 :=
    (IsGram.rankOne fun u => if y ≤ a u then 1 else 0).congr fun u v => by
      by_cases hu : y ≤ a u <;> by_cases hv : y ≤ a v <;> simp [hu, hv]
  induction s using Finset.induction_on_max with
  | empty => exact (isGram_one.smul (sub_nonneg.2 ratio)).congr fun _ _ => by simp
  | insert y s top ih =>
    have rest : IsGram fun u v => Complex.exp (∑ y ∈ s, (if y ≤ a u ∧ y ≤ a v then r else r - p' : ℝ) * k y u v) :=
      (IsGram.sum s fun y _ => (((gram y).smul (sub_nonneg.2 le_r)).add
        (((below y).mul (gram y)).smul (pos.le.trans le))).congr fun u v => by split_ifs <;> push_cast <;> ring).exp
    -- Either the position joins no cluster with the highest value `y`, which is more likely at the lower rate,
    have rarer := (gram y).exp_combination ![1, -1] ![r - p, r - p'] fun n => by
      simpa [Fin.sum_univ_two] using pow_le_pow_left₀ (sub_nonneg.2 le_r) (sub_le_sub_left le r) n
    have misses := (rarer.mul rest).add (((gram y).smul (sub_nonneg.2 (le.trans le_r))).exp.mul ih)
    -- or it joins one, and then the lower values do not matter.
    have concave := (gram y).exp_combination ![p' / p - 1, -(p' / p), 1] ![r, r - p, r - p'] fun n => by
      have := join_concave pos le le_r n
      simp [Fin.sum_univ_three]
      linarith
    have joins := ((below y).mul concave).mul
      (IsGram.sum s fun y _ => (gram y).smul (show 0 ≤ r by linarith)).exp
    refine (misses.add joins).congr fun u v => ?_
    simp only [sum_insert fun mem => lt_irrefl y (top y mem), Complex.exp_add, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    by_cases h : y ≤ a u ∧ y ≤ a v
    · have lower (x : ℝ) : ∑ z ∈ s, (if z ≤ a u ∧ z ≤ a v then r else x : ℝ) * k z u v = ∑ z ∈ s, r * k z u v :=
        sum_congr rfl fun z mem => by rw [ite_eq_left ⟨(top z mem).le.trans h.1, (top z mem).le.trans h.2⟩]
      simp only [ite_eq_left h, lower]
      push_cast
      ring
    · simp only [ite_eq_right h, Complex.ofReal_one, Complex.ofReal_neg]
      ring

end CollisionMemory.Short
