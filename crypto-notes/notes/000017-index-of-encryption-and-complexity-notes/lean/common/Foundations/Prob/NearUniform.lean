import Mathlib
import Foundations.Prob.Independent
import Foundations.Prob.Sample

/-! Functions of uniform coins under which each value has at least a fixed fraction of the probability it has
under the uniform law. -/

noncomputable section

namespace Pke

variable {Ξ Ξ' Ω Ω' : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ξ'] [Nonempty Ξ']

/-- An event that holds on the range of an injection `κ → Ξ` has uniform probability at least `|κ| / |Ξ|`. -/
theorem div_le_pr_unif {κ : Type} {σ : κ → Ξ} (inj : Function.Injective σ) {E : Ξ → Prop} (h : ∀ k, E (σ k)) :
    (Nat.card κ : ℝ) / Nat.card Ξ ≤ (unif Ξ).pr E := by
  classical
  have := Fintype.ofFinite Ξ
  rw [pr_unif, Nat.card_eq_fintype_card (α := Ξ), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := Subtype E)]
  gcongr
  exact Nat.card_le_card_of_injective (fun k => ⟨σ k, h k⟩) fun _ _ eq => inj (congrArg Subtype.val eq)

/-- If each of `s` classes receives `N / s` of `N` points and `s * (R + 1) ≤ N`, a class holds at least the
fraction `(1 - 1 / (R + 1)) / s` of the points. -/
theorem share_le_div {s R N : ℕ} (pos : 0 < s) (le : s * (R + 1) ≤ N) :
    (1 - 1 / (R + 1) : ℝ) / s ≤ (N / s : ℕ) / N := by
  have s0 : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have le' : (s : ℝ) * (R + 1) ≤ N := by exact_mod_cast le
  have N0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) le'
  have floor : (N : ℝ) ≤ s * ((N / s : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ N pos).le
  have rest : (s : ℝ) ≤ 1 / (R + 1) * N := by rwa [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [div_le_div_iff₀ s0 N0]
  linarith

theorem share_nonneg (R : ℕ) : (0 : ℝ) ≤ 1 - 1 / (R + 1) :=
  sub_nonneg.2 (div_le_one_of_le₀ (le_add_of_nonneg_left R.cast_nonneg) (by positivity))

/-- A lower bound, by Bernoulli's inequality, on the product of the shares of `k` factors. -/
theorem share_le_pow (k R : ℕ) : (1 - 1 / (R + 1) : ℝ) ≤ (1 - 1 / ((k * (R + 1) : ℕ) + 1)) ^ k := by
  have := one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (share_nonneg (k * (R + 1)))) k
  refine le_trans ?_ this
  rw [sub_sub_cancel_left, mul_neg, ← sub_eq_add_neg, mul_one_div]
  gcongr 1 - ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

/-- For two draws made with independent coins, the shares multiply. -/
theorem share_le_pr_pair {X : Ξ → Ω} {X' : Ξ' → Ω'} {c : ℝ} (c0 : 0 ≤ c) {ω : Ω × Ω'}
    (h : c / Nat.card Ω ≤ (unif Ξ).pr fun y => X y = ω.1) (h' : c / Nat.card Ω' ≤ (unif Ξ').pr fun y => X' y = ω.2) :
    c ^ 2 / Nat.card (Ω × Ω') ≤ (unif (Ξ × Ξ')).pr fun y => (X y.1, X' y.2) = ω := by
  simpa only [Prod.ext_iff, Nat.card_prod, Nat.cast_mul, sq, div_mul_div_comm] using
    mul_le_pr_unif_and h h' (by positivity)

/-- For a finite family of draws made with independent coins, the shares multiply. -/
theorem share_le_pr_pi {ι : Type} [Fintype ι] {Ξ Ω : ι → Type} [∀ i, Finite (Ξ i)] [∀ i, Nonempty (Ξ i)]
    {X : ∀ i, Ξ i → Ω i} {c : ℝ} (c0 : 0 ≤ c) {ω : ∀ i, Ω i}
    (h : ∀ i, c / Nat.card (Ω i) ≤ (unif (Ξ i)).pr fun y => X i y = ω i) :
    c ^ Fintype.card ι / Nat.card (∀ i, Ω i) ≤ (unif (∀ i, Ξ i)).pr fun y => (fun i => X i (y i)) = ω := by
  have := pr_unif_forall_mem (fun i y => X i y = ω i) .univ
  simp only [Finset.mem_univ, forall_const] at this
  simp only [funext_iff]
  rw [this, Nat.card_pi, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i

/-- If each point has at least `c` times its uniform probability under `μ`, so does each event. -/
theorem mul_pr_unif_le [Finite Ω] [Nonempty Ω] {μ : Law Ω} {c : ℝ} (h : ∀ ω, c / Nat.card Ω ≤ μ.pr (· = ω))
    (E : Ω → Prop) : c * (unif Ω).pr E ≤ μ.pr E := by
  classical
  have := Fintype.ofFinite Ω
  rw [Law.pr_eq _ E, Law.pr_eq _ E, Law.ex_eq_sum, Law.ex_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [pr_unif_eq, ← mul_assoc, mul_one_div, ← Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right (h ω) (by positivity)

/-- It is rare that an event of probability at least 1/4 occurs in none of `3 J + 1` independent trials. -/
theorem rare_forall_not {E : Ξ → Prop} (h : 1 / 4 ≤ (unif Ξ).pr E) (J : ℕ) :
    Rare J fun y : Fin (3 * J + 1) → Ξ => ∀ j, ¬E (y j) :=
  calc _ = (1 - (unif Ξ).pr E) ^ (3 * J + 1) := by rw [pr_unif_forall fun ξ => ¬E ξ, Law.pr_not, Fintype.card_fin]
    _ ≤ (3 / 4) ^ (3 * J + 1) := pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one ..)) (by linarith) _
    _ ≤ ((3 / 4) ^ 3) ^ J := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    _ ≤ (1 / 2) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 1 / 2 ^ J := one_div_pow ..

end Pke
