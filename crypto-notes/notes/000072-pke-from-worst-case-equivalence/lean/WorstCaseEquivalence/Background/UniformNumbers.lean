import WorstCaseEquivalence.Background.PolyTime
import Shared.Cryptography.Approximate.Permutations

/-! Drawing a uniform number below a bound that is written in binary: take the remainder of a much longer random number. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Finset

private theorem ex_binary (K : ℕ) (φ : ℕ → ℝ) :
    ((unif (Str K)).ex fun ρ => φ (∑ i, (ρ i).val * 2 ^ i.val)) = (∑ x ∈ range (2 ^ K), φ x) / 2 ^ K := by
  refine (ex_unif_equiv (Ω' := Str K) (finFunctionFinEquiv (m := 2)) fun x => φ x.val).trans ?_
  simp [ex_unif, Fin.sum_univ_eq_sum_range φ]

private theorem sum_range_mod (L : ℕ) (φ : ℕ → ℝ) (a : ℕ) : ∑ x ∈ range (L * a), φ (x % L) = a * ∑ x ∈ range L, φ x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_one_mul]
    exact congrArg _ (sum_congr rfl fun x hx => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hx)])

private theorem close_remainder (K w : ℕ) : Close ((w + 1) / 2 ^ K) (law fun ρ : Str K => (∑ i, (ρ i).val * 2 ^ i.val) % (w + 1))
    (law fun s : Fin (w + 1) => s.val) := by
  classical
  intro E
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, φ = fun x => if E x then 1 else 0 := ⟨_, rfl⟩
  have between (N : ℕ) (f : ℕ → ℕ) : 0 ≤ ∑ x ∈ range N, φ (f x) ∧ ∑ x ∈ range N, φ (f x) ≤ N := by
    subst hφ
    exact ⟨sum_nonneg fun _ _ => by dsimp only; split_ifs <;> simp,
      (sum_le_card_nsmul _ _ 1 fun _ _ => by dsimp only; split_ifs <;> simp).trans (by simp)⟩
  rw [Law.pr_eq, Law.pr_eq, ← hφ, ex_law, ex_law, ex_binary K fun x => φ (x % (w + 1)), ex_unif, Fin.sum_univ_eq_sum_range φ,
    Fintype.card_fin, Nat.cast_succ]
  obtain ⟨a, r, hr, division⟩ : ∃ a r, r < w + 1 ∧ 2 ^ K = (w + 1) * a + r :=
    ⟨_, _, Nat.mod_lt _ w.succ_pos, (Nat.div_add_mod _ _).symm⟩
  have division' : (2 : ℝ) ^ K = (w + 1) * a + r := by exact_mod_cast division
  have hr' : (r : ℝ) ≤ w + 1 := by exact_mod_cast hr.le
  obtain ⟨p, p0, p1, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∑ x ∈ range (w + 1), φ x = p * (w + 1) :=
    ⟨(∑ x ∈ range (w + 1), φ x) / (w + 1), div_nonneg (between _ id).1 (by positivity),
      (div_le_one (by positivity)).2 (by simpa using (between (w + 1) id).2), by field_simp⟩
  have pos : (0 : ℝ) < 2 ^ K := by positivity
  rw [division, sum_range_add, sum_range_mod, hp, mul_div_cancel_right₀ _ (by positivity), div_sub' pos.ne', abs_div,
    abs_of_pos pos]
  refine div_le_div_of_nonneg_right (abs_le.2 ?_) pos.le
  obtain ⟨lower, upper⟩ := between r fun x => ((w + 1) * a + x) % (w + 1)
  rw [division']
  constructor <;> linarith [mul_nonneg r.cast_nonneg p0, mul_le_of_le_one_right r.cast_nonneg p1]

variable {α : Type} {e : α → Tree} {w : α → ℕ}

/-- A uniform number from `0` to `w`, in binary. -/
theorem papprox_uniform_binary (hw : BTime e w) : PApprox e fun a => law fun s : Fin (w a + 1) => Binary.mk s.val := by
  obtain ⟨K, hK, lt⟩ := hw.exists_length
  refine ⟨fun p => law fun ρ : Str (K p.1 + p.2) => Binary.mk ((∑ i, (ρ i).val * 2 ^ i.val) % (w p.1 + 1)),
    .law (.cube (by ptime)) (by polytime), fun p => ((close_remainder _ _).map Binary.mk).mono ?_⟩
  rw [pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by exact_mod_cast lt p.1)) (by positivity)

end WorstCaseEquivalence
