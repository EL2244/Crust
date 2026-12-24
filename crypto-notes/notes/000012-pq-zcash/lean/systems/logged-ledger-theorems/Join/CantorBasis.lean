import Mathlib
/-! The points om and the basis N: degrees, distinct points, and cell_sum_last (the sum is the coefficient k - 1). -/
open Finset Polynomial
namespace LoggedLedger.ApprovalProof
variable {B : Type} [Field B]
/-- N_i = X^(i mod 2) N_(i div 2)(X² + X), so N_(2^j) = W_j and N_i is the product of the W_j over the bits of i. -/
noncomputable def nov (B : Type) [Field B] (i : ℕ) : B[X] :=
  if i = 0 then 1 else X ^ (i % 2) * (nov B (i / 2)).comp (X ^ 2 + X)
decreasing_by omega
theorem nov_eq (i : ℕ) : nov B i = X ^ (i % 2) * (nov B (i / 2)).comp (X ^ 2 + X) := by
  rcases eq_or_ne i 0 with rfl | h
  · rw [nov]; simp
  · rw [nov, ite_eq_right h]
theorem nov_monic (i : ℕ) : (nov B i).Monic ∧ (nov B i).natDegree = i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases eq_or_ne i 0 with rfl | h
  · rw [nov]; simp
  obtain ⟨a, b⟩ := ih (i / 2) (by omega)
  have m : (X ^ 2 + X : B[X]).Monic := by monicity!
  have d : (X ^ 2 + X : B[X]).natDegree = 2 := by compute_degree!
  have c := a.comp m (by omega)
  rw [nov_eq]
  exact ⟨(monic_X_pow _).mul c, by rw [(monic_X_pow _).natDegree_mul c, natDegree_X_pow, natDegree_comp, b, d]; omega⟩
theorem nov_zero (i : ℕ) : (nov B i).eval 0 = if i = 0 then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases eq_or_ne i 0 with rfl | h
  · rw [nov]; simp
  rw [nov_eq, eval_mul, eval_comp, ite_eq_right h]
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · simp [ih (i / 2) (by omega), show i / 2 ≠ 0 by omega]
  · simp [e]
/-- The points below n: om 0 = 0, om (2p+1) = om (2p) + 1, om (2p)² + om (2p) = om p. -/
def Cantor (om : ℕ → B) (n : ℕ) : Prop :=
  om 0 = 0 ∧ ∀ p, 2 * p < n → om (2 * p + 1) = om (2 * p) + 1 ∧ om (2 * p) ^ 2 + om (2 * p) = om p
variable [CharP B 2] {om : ℕ → B} {n : ℕ} (h : Cantor om n)
include h
theorem Cantor.half {p : ℕ} (hp : p < n) : om p ^ 2 + om p = om (p / 2) := by
  obtain ⟨a, b⟩ := h.2 (p / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one p with e | e
  · rwa [show 2 * (p / 2) = p by omega] at b
  · rw [show 2 * (p / 2) + 1 = p by omega] at a
    rw [a, ← b]
    linear_combination (om (2 * (p / 2)) + 1) * (CharTwo.two_eq_zero : (2 : B) = 0)
theorem Cantor.inj : ∀ p < n, ∀ q < n, om p = om q → p = q := by
  suffices ∀ s p q, p + q = s → p < n → q < n → om p = om q → p = q from fun p hp q hq => this _ p q rfl hp hq
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro p q e hp hq w
  rcases Nat.eq_zero_or_pos s with z | z
  · omega
  have k : p / 2 = q / 2 := ih _ (by omega) _ _ rfl (by omega) (by omega) (by rw [← h.half hp, ← h.half hq, w])
  by_contra ne
  have a := (h.2 (p / 2) (by omega)).1
  rcases Nat.mod_two_eq_zero_or_one p with e | e
  · rw [show 2 * (p / 2) + 1 = q by omega, show 2 * (p / 2) = p by omega, w] at a; simp at a
  · rw [show 2 * (p / 2) + 1 = p by omega, show 2 * (p / 2) = q by omega, w] at a; simp at a
theorem Cantor.sum_nov (ka : ℕ) (hk : 2 ^ ka ≤ n) (i : ℕ) :
    ∑ p ∈ range (2 ^ ka), (nov B i).eval (om p) = if i = 2 ^ ka - 1 then 1 else 0 := by
  induction ka generalizing i with
  | zero => simp [h.1, nov_zero]
  | succ ka ih =>
    have two : (2 : B) = 0 := CharTwo.two_eq_zero
    have sp : ∀ (f : ℕ → B) m, ∑ p ∈ range (2 * m), f p = ∑ p ∈ range m, (f (2 * p) + f (2 * p + 1)) := fun f m => by
      induction m with
      | zero => simp
      | succ m e => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, e, sum_range_succ, add_assoc]
    have pos : 0 < 2 ^ ka := by positivity
    rw [pow_succ'] at hk ⊢
    rw [sp, sum_congr rfl (g := fun p => (i % 2 : ℕ) * (nov B (i / 2)).eval (om p)) fun p hp => ?_, ← mul_sum,
      ih (by omega)]
    · rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [e, ite_eq_right (show i ≠ 2 * 2 ^ ka - 1 by omega)]; simp
      · rw [e, Nat.cast_one, one_mul]; exact if_congr (by omega) rfl rfl
    have lt := mem_range.1 hp
    have a := h.half (p := 2 * p) (by omega)
    have b := h.half (p := 2 * p + 1) (by omega)
    rw [show 2 * p / 2 = p by omega] at a
    rw [show (2 * p + 1) / 2 = p by omega] at b
    rw [nov_eq]
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_add, a, b]
    rw [(h.2 p (by omega)).1]
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
    · linear_combination (nov B (i / 2)).eval (om p) * two
    · push_cast; linear_combination om (2 * p) * (nov B (i / 2)).eval (om p) * two
/-- cell_sum_last: the sum of V over the k cells is V[k-1]. -/
theorem Cantor.cell_sum_last (ka : ℕ) (hk : 2 ^ ka ≤ n) {A : ℕ} (hA : 2 ^ ka ≤ A) (v : ℕ → B) :
    ∑ p ∈ range (2 ^ ka), (∑ i ∈ range A, C (v i) * nov B i).eval (om p) = v (2 ^ ka - 1) := by
  have pos : 0 < 2 ^ ka := by positivity
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [sum_comm]
  simp only [← mul_sum, h.sum_nov ka hk, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  exact ite_eq_left (by omega)
end LoggedLedger.ApprovalProof
