import CollisionMemory.Analysis.Gram

/-!
# Multipliers

Step 2 of Lemma 6.10 measures a function of four characters by its Fourier ℓ¹ norm. The proof uses only one property of
that norm: multiplying by the function increases a bound that holds for all states by at most that factor. We take this
property as the definition. The set `tests` will hold the coefficients of those states.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Filter
variable {Q κ : Type} [Fintype Q]

/-- The pairing of `ψ` with every test is at most `c`. -/
def Small (tests : Set (Q → ℂ)) (ψ : Q → ℂ) (c : ℝ) : Prop := ∀ t ∈ tests, ‖∑ a, t a * ψ a‖ ≤ c

/-- Multiplying by `φ` increases such a bound by a factor of at most `c`. -/
structure Multiplier (tests : Set (Q → ℂ)) (φ : Q → ℂ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  small : ∀ ψ d, 0 ≤ d → Small tests ψ d → Small tests (fun a => φ a * ψ a) (c * d)

namespace Multiplier
variable {tests : Set (Q → ℂ)} {φ φ' : Q → ℂ} {c c' : ℝ}

theorem mono (h : Multiplier tests φ c) (le : c ≤ c') : Multiplier tests φ c' :=
  ⟨h.nonneg.trans le, fun ψ d hd hψ t ht => (h.small ψ d hd hψ t ht).trans (mul_le_mul_of_nonneg_right le hd)⟩

theorem congr (h : Multiplier tests φ c) (eq : ∀ a, φ a = φ' a) : Multiplier tests φ' c := funext eq ▸ h

theorem const {z : ℂ} (hz : ‖z‖ ≤ c) : Multiplier tests (fun _ => z) c := by
  refine ⟨(norm_nonneg z).trans hz, fun ψ d _ hψ t ht => ?_⟩
  simp only [mul_left_comm _ z, ← mul_sum, norm_mul]
  exact mul_le_mul hz (hψ t ht) (norm_nonneg _) ((norm_nonneg z).trans hz)

theorem add (h : Multiplier tests φ c) (h' : Multiplier tests φ' c') :
    Multiplier tests (fun a => φ a + φ' a) (c + c') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, fun ψ d hd hψ t ht => ?_⟩
  simp only [add_mul, mul_add, sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (h.small ψ d hd hψ t ht) (h'.small ψ d hd hψ t ht))

theorem mul (h : Multiplier tests φ c) (h' : Multiplier tests φ' c') :
    Multiplier tests (fun a => φ a * φ' a) (c * c') := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg, fun ψ d hd hψ => ?_⟩
  simp only [mul_assoc]
  exact h.small _ _ (mul_nonneg h'.nonneg hd) (h'.small ψ d hd hψ)

theorem const_mul (h : Multiplier tests φ c) {z : ℂ} (hz : ‖z‖ ≤ c') : Multiplier tests (fun a => z * φ a) (c' * c) :=
  (const hz).mul h

theorem sub (h : Multiplier tests φ c) (h' : Multiplier tests φ' c') :
    Multiplier tests (fun a => φ a - φ' a) (c + c') :=
  ((h.add (h'.const_mul (z := -1) (c' := 1) (by simp))).congr fun a => by ring).mono (by rw [one_mul])

theorem sum (s : Finset κ) {φ : κ → Q → ℂ} {c : κ → ℝ} (h : ∀ k, Multiplier tests (φ k) (c k)) :
    Multiplier tests (fun a => ∑ k ∈ s, φ k a) (∑ k ∈ s, c k) := by
  classical
  refine Finset.induction_on s ?_ fun k s new ih => ?_
  · simp only [sum_empty]
    exact const norm_zero.le
  · simp only [sum_insert new]
    exact (h k).add ih

theorem pow (h : Multiplier tests φ c) (n : ℕ) : Multiplier tests (fun a => φ a ^ n) (c ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const norm_one.le
  | succ n ih => simp only [pow_succ]; exact ih.mul h

/-- The exponential series, without its first `n` terms. -/
theorem exp_tail (h : Multiplier tests φ c) (n : ℕ) :
    Multiplier tests (fun a => Complex.exp (φ a) - ∑ m ∈ range n, φ a ^ m / m.factorial)
      (Real.exp c - ∑ m ∈ range n, c ^ m / m.factorial) := by
  have term (m : ℕ) : Multiplier tests (fun a => φ a ^ m / m.factorial) (c ^ m / m.factorial) := by
    simp only [div_eq_mul_inv]
    exact (h.pow m).mul (const (by simp))
  refine ⟨sub_nonneg.2 (Real.sum_le_exp_of_nonneg h.nonneg n), fun ψ d hd hψ t ht => ?_⟩
  refine le_of_tendsto (tendsto_finsetSum univ fun a _ =>
    (((tendsto_exp_series (φ a)).sub_const _).mul_const (ψ a)).const_mul (t a)).norm ?_
  filter_upwards [eventually_ge_atTop n] with N le
  have truncated := sum (Ico n N) term
  simp only [sum_Ico_eq_sub _ le] at truncated
  exact (truncated.mono (sub_le_sub_right (Real.sum_le_exp_of_nonneg h.nonneg N) _)).small ψ d hd hψ t ht

theorem exp (h : Multiplier tests φ c) : Multiplier tests (fun a => Complex.exp (φ a)) (Real.exp c) := by
  simpa using h.exp_tail 0

theorem exp_sub_linear (h : Multiplier tests φ c) (le : c ≤ 1) :
    Multiplier tests (fun a => Complex.exp (φ a) - (1 + φ a)) (c ^ 2) := by
  refine ((h.exp_tail 2).congr fun a => by simp [sum_range_succ]).mono ?_
  simpa [sum_range_succ, sub_sub] using le_of_abs_le (Real.abs_exp_sub_one_sub_id_le ((abs_of_nonneg h.nonneg).trans_le le))

theorem exp_sub_quadratic (h : Multiplier tests φ c) (le : c ≤ 1) :
    Multiplier tests (fun a => Complex.exp (φ a) - (1 + φ a + φ a ^ 2 / 2)) (c ^ 3) := by
  refine ((h.exp_tail 3).congr fun a => by simp [sum_range_succ]).mono ?_
  have bound := Real.exp_bound' h.nonneg le (n := 3) (by decide)
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at bound
  push_cast at bound
  linarith [pow_nonneg h.nonneg 3]

end Multiplier
end CollisionMemory.Surroundings
