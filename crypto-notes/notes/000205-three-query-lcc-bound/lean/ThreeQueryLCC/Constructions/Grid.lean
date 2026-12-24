import ThreeQueryLCC.Constructions.Repeat
import ThreeQueryLCC.Statements

/-!
# A code over every field (Theorem 1.5)

The codewords are the tables of the linear forms on an integer grid of side `N²` in `k` dimensions. A short step from a
random point usually stays in the grid, and every point is a combination `z = u + N w` of two short steps. So the values
at `a`, `a + u` and `a + w` give the value at `z`.
-/

namespace ThreeQueryLCC

open Finset

namespace Constructions

variable (F : Type) [Field F] (k : ℕ) {N : ℕ}

/-- The table of the linear form with given coefficients, on the grid of side `N²`. -/
def gridTable (N : ℕ) : (Fin k → F) →ₗ[F] (Fin k → Fin (N * N)) → F :=
  Matrix.mulVecLin (.of fun z j => ((z j : ℕ) : F))

theorem gridTable_apply (c : Fin k → F) (z : Fin k → Fin (N * N)) :
    gridTable F k N c z = ∑ j, ((z j : ℕ) : F) * c j := rfl

/-- The grid contains the standard basis. -/
theorem gridTable_injective (hN : 2 ≤ N) : Function.Injective (gridTable F k N) := fun c c' eq => funext fun i => by
  have := congrFun eq fun j => ⟨if j = i then 1 else 0, by split_ifs <;> nlinarith⟩
  simpa [gridTable_apply] using this

theorem hasChecks_grid (hN : 0 < N) :
    HasChecks 3 ((N * N - N) ^ k) (LinearMap.range (gridTable F k N) : Set ((Fin k → Fin (N * N)) → F)) := fun z => by
  let step (u : Fin k → Fin N) (a : Fin k → Fin (N * N - N)) (j : Fin k) : Fin (N * N) := ⟨a j + u j, by omega⟩
  let steps : Fin 3 → Fin k → Fin N := ![fun _ => ⟨0, hN⟩, fun j => (z j).modNat, fun j => (z j).divNat]
  have identity (c a) :
      let f (h : Fin 3) := gridTable F k N c (step (steps h) a)
      gridTable F k N c z = (f 1 - f 0) + N * (f 2 - f 0) := by
    simp only [gridTable_apply, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have digits : ((z j : ℕ) : F) = (z j % N : ℕ) + N * (z j / N : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    rw [digits]
    simp [step, steps]; ring
  refine ⟨_, inferInstance, fun h => step (steps h), by simp, fun h a a' eq => funext fun j => ?_, ?_⟩
  · exact Fin.ext (Nat.add_right_cancel (Fin.ext_iff.1 (congrFun eq j)))
  · rintro a _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ agree
    rw [identity c a, identity c' a]
    simp only [agree]

/-- With `N = 2 k`, each query ranges over at least half of the grid. -/
theorem half_grid (hk : 0 < k) : (2 * k * (2 * k)) ^ k ≤ 2 * (2 * k * (2 * k) - 2 * k) ^ k := by
  have one : (1 : ℝ) ≤ k := mod_cast hk
  have bernoulli : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * k)) ^ k := calc
    _ = 1 + k * (1 - 1 / (2 * k : ℝ) - 1) := by field_simp; ring
    _ ≤ _ := one_add_mul_sub_le_pow (by field_simp; linarith) k
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub (Nat.le_mul_self (2 * k))]
  rw [show (2 * k * (2 * k) - 2 * k : ℝ) = 2 * k * (2 * k) * (1 - 1 / (2 * k)) by field_simp, mul_pow _ (1 - _)]
  linarith [mul_le_mul_of_nonneg_left bernoulli (show (0 : ℝ) ≤ (2 * k * (2 * k)) ^ k by positivity)]

end Constructions

open Constructions in
/-- **Theorem 1.5.** -/
theorem codesOverEveryField : CodesOverEveryField := fun F _ _ k hk => by
  have : NeZero (2 * k * (2 * k)) := ⟨by positivity⟩
  have length : (2 * k) ^ (2 * k) = (2 * k * (2 * k)) ^ k := by rw [pow_mul, sq]
  obtain ⟨C, dim, checks⟩ := (hasChecks_grid F k (N := 2 * k) (by omega)).exists_repeat (n := (2 * k) ^ (2 * k))
    one_pos one_pos (by simp [length])
  have half := length ▸ half_grid k hk
  have pos : 0 < (2 * k) ^ (2 * k) := by positivity
  refine ⟨C, ?_, fun ρ => checks.isLCC (by omega) fun hρ => ?_⟩
  · rw [dim, one_mul]
    exact (LinearMap.finrank_range_of_inj (gridTable_injective F k (by omega))).trans (by simp)
  · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 half) hρ
    rw [Fintype.card_fin]
    push_cast at this ⊢
    linarith

end ThreeQueryLCC
