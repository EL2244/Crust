import NoAdvice.Method.Negligible

/-! # Time bounds

The input of a reduction is a number B in unary: the security parameter t if the adversary runs in polynomial time, and
2^t if it runs in time 2^O(t). The assumption can be used at the key length 2^v if it allows the adversary time
polynomial in B there. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

/-- A time bound `T v` for keys of 2^v bits. It grows with v, and is far below 2^2^v. -/
structure Regime (T : ℕ → ℕ) : Prop where
  mono : Monotone T
  small : ∀ c, ∃ N, ∀ v ≥ N, T v ^ c ≤ 2 ^ 2 ^ v

/-- The assumption holds against every polynomial in T and the key length. -/
def HardAgainst (Hard : (ℕ → ℕ) → Prop) (T : ℕ → ℕ) : Prop :=
  ∀ c, ∃ T', Hard T' ∧ ∃ N, ∀ v ≥ N, (T v + 2 ^ v) ^ c ≤ T' v

variable {α : Type} [HasInput α] {T : ℕ → ℕ} {v w : α → ℕ}

/-- Every input is a number in unary, at most the time bound for keys of 2^v bits. -/
def WithinBudget (T : ℕ → ℕ) (v : α → ℕ) : Prop := ∀ a, ∃ B : ℕ, B ≤ T (v a) ∧ input a = enc B

theorem WithinBudget.mono (h : WithinBudget T v) (hT : Regime T) (le : ∀ a, v a ≤ w a) : WithinBudget T w :=
  fun a => (h a).imp fun _ ⟨small, eq⟩ => ⟨small.trans (hT.mono (le a)), eq⟩

theorem WithinBudget.size_le (h : WithinBudget T v) (a : α) : (input a).size ≤ 2 * T (v a) + 1 := by
  obtain ⟨B, small, eq⟩ := h a
  rw [eq, size_enc_nat]
  omega

theorem WithinBudget.eventually_large (h : WithinBudget T v) (hT : Regime T) (e : α → Unif.Tree) (N : ℕ) :
    ∀ᶠ a in findable e, N ≤ v a :=
  (eventually_long_input e (2 * T N + 2)).mono fun a long => not_lt.1 fun lt => by
    have := h.size_le a
    have := hT.mono lt.le
    omega

/-- A quantity is negligible if it is below every inverse polynomial in the length of the input. -/
theorem Negligible.of_input {e : α → Unif.Tree} {f : α → ℝ} (pos : ∀ a, 0 ≤ f a)
    (h : ∀ c, ∃ N, ∀ a, N ≤ (input a).size → (((input a).size + 1) ^ c : ℕ) * f a ≤ 1) : Negligible e f := by
  refine eventually_findable.2 fun F C _ => ?_
  obtain ⟨B, hB, le⟩ := F.exists_bound (ptime_withInput_var (e := e) (ι := fun _ => ℕ)).pbound
  obtain ⟨c, hc⟩ := PTime.pbound hB
  obtain ⟨N, small⟩ := h c
  refine ⟨N, fun i long => ?_⟩
  dsimp only
  rw [pr_eq_zero, mul_zero]
  · exact zero_le_one
  rintro ω ⟨p, rfl, found, bad⟩
  exact bad ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((le p ω found).trans (hc _))) (pos _)).trans (small p.1 long))

/-- The probability of guessing a key is negligible. -/
theorem WithinBudget.negligible (h : WithinBudget T v) (hT : Regime T) (e : α → Unif.Tree) :
    Negligible e fun a => 1 / 2 ^ 2 ^ v a := by
  refine .of_input (fun _ => by positivity) fun c => ?_
  obtain ⟨N, small⟩ := hT.small (3 * c)
  refine ⟨2 * T N + 4, fun a long => ?_⟩
  have size := h.size_le a
  have large : N ≤ v a := not_lt.1 fun lt => by have := hT.mono lt.le; omega
  have two : 2 ≤ T (v a) := by omega
  have cube : (input a).size + 1 ≤ T (v a) ^ 3 := by
    have := Nat.mul_le_mul_right (T (v a)) (Nat.pow_le_pow_left two 2)
    rw [← pow_succ] at this
    norm_num at this
    omega
  have le := ((Nat.pow_le_pow_left cube c).trans_eq (pow_mul ..).symm).trans (small _ large)
  rw [mul_one_div, div_le_one (by positivity)]
  exact_mod_cast le

end NoAdvice
