import Nechiporuk.Multilinear.LookUp
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# A multilinear polynomial that needs Ω(n^(3/2)) occurrences (Theorem 9.1)

The polynomial `lookUp` and its lower bound are in `Multilinear/LookUp.lean`. It has 10 c 2^c variables and c 2^(3c)
monomials. Here we choose `c` as large as `n` variables allow, and list the monomials in polynomial time.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Filter Complexity

namespace Multilinear

/-- The largest `c` for which there are at most `n` variables. -/
def level (n : ℕ) : ℕ := Nat.findGreatest (fun c => 10 * (c * 2 ^ c) ≤ n) n

theorem level_fits (n : ℕ) : 10 * (level n * 2 ^ level n) ≤ n :=
  Nat.findGreatest_spec (P := fun c => 10 * (c * 2 ^ c) ≤ n) n.zero_le n.zero_le

theorem le_level {n c : ℕ} (fits : 10 * (c * 2 ^ c) ≤ n) : c ≤ level n :=
  have : c ≤ c * 2 ^ c := Nat.le_mul_of_pos_right _ c.two_pow_pos
  Nat.le_findGreatest (by omega) fits

/-- A constant fraction of the variables is used. -/
theorem le_mul_level {n : ℕ} (pos : 1 ≤ level n) : n ≤ 40 * (level n * 2 ^ level n) :=
  calc n ≤ 10 * ((level n + 1) * 2 ^ (level n + 1)) := le_of_not_ge fun h => Nat.not_succ_le_self _ (le_level h)
    _ ≤ 10 * ((level n + level n) * 2 ^ (level n + 1)) := by gcongr
    _ = _ := by ring

/-- **The monomials can be listed in polynomial time**, because 2^c is at most about `n`. -/
theorem exists_formula : ∃ formula : (n : ℕ) → List (Finset (Fin n)), PolyTime formula ∧
    ∀ n, ∃ name : Variable (level n) ↪ Fin n, ∀ (K : Type) [Field K],
      sumOfProducts K (formula n) = lookUp fun i => MvPolynomial.X (name i) := by
  have level_ptime : PTime enc level := by polytime
  have small : PBound enc fun n => 2 ^ level n := (PTime.pbound (n := fun n => n + 1) (by polytime)).of_le fun n => by
    have := level_fits n
    obtain zero | pos := (level n).eq_zero_or_pos
    · simp [zero]
    · have := Nat.le_mul_of_pos_left (2 ^ level n) pos
      omega
  have words : Listed enc fun n => Word (level n) := .words level_ptime small
  obtain ⟨name, name_ptime⟩ := Listed.exists_embedding (e := enc) (ι := fun n => Variable (level n)) (κ := Fin)
    (by polytime) (by polytime) fun n => by
      simpa only [Nat.card_eq_fintype_card, card_variable, Fintype.card_fin] using level_fits n
  refine ⟨fun n => (allOf (Word (level n) × Query (level n))).map fun t => (term t.1 t.2).image fun i => name n i,
    by polytime, fun n => ⟨name n, fun K _ => ?_⟩⟩
  simp only [sumOfProducts, List.map_map, Function.comp_def, prod_image (name n).injective.injOn]
  rw [← List.sum_toFinset _ nodup_allOf, eq_univ_of_forall fun t => List.mem_toFinset.2 (mem_allOf t), lookUp]

end Multilinear

open Multilinear in
/-- **Theorem 9.1.** -/
theorem multilinear_polynomial_is_hard : MultilinearPolynomialIsHard := by
  obtain ⟨formula, fast, is_lookUp⟩ := exists_formula
  refine ⟨formula, fast, 1 / 2000, by norm_num, (eventually_ge_atTop 640).mono fun n large K _ P computes => ?_⟩
  obtain ⟨name, is_lookUp⟩ := is_lookUp n
  refine le_trans ?_ (le_occurrences P name (computes.trans (is_lookUp K)))
  -- With N = c 2^c ≥ n / 40, the bound is 0.27 N^(3/2) - 2^c.
  have four : 4 ≤ level n := le_level large
  have used := le_mul_level (n := n) (by omega)
  generalize level n = c at four used
  have sixteen : (2 : ℝ) ^ 4 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two four
  replace four : (4 : ℝ) * 2 ^ c ≤ c * 2 ^ c := by gcongr; exact_mod_cast four
  replace used : (n : ℝ) ≤ 40 * (c * 2 ^ c) := by exact_mod_cast used
  have root : √n ≤ 7 * √(c * 2 ^ c) := sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt (by positivity)]; linarith⟩
  have eight : (c * 2 ^ c : ℝ) * 8 ≤ c * 2 ^ c * √(c * 2 ^ c) := by gcongr; exact le_sqrt_of_sq_le (by linarith)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' n.cast_nonneg (by norm_num), ← sqrt_eq_rpow, rpow_one]
  linarith [mul_le_mul used root (sqrt_nonneg _) (by positivity)]

end Nechiporuk
