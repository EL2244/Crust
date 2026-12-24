import AlekhnovichSize.Keys.EverySparse.Variance

/-!
# Sums of rows are almost as good as uniform rows (Lemma B.2, Step 1, and the five steps together)

Replace uniform rows by random sums of the rows of `H`, one at a time. If a test does noticeably worse at the end, it does so at
some step. One row matters little, so this happens only if the sums often fall in a small set, which is true of very few `H`.

The paper's circuit multiplies by a uniform invertible matrix, to make the test invariant under row operations. That does not change
the distribution of the sums, so here it is done in the analysis only.
-/

noncomputable section
namespace AlekhnovichSize.EverySparse
open Complexity Cryptography Finset Matrix
open Function (update)

variable {m N r s : ℕ} {ρ μ q : ℝ}

/-! ## Row operations

An invertible matrix `S` acts on a list `P` of rows, and `S • P` is the list of the rows of `S P`.
-/

open scoped Matrix.Module

theorem smul_rowSums (S : GL (Fin r) F2) (U : Fin r → Str m) (H : Matrix (Fin m) (Fin N) F2) :
    S • rowSums U H = rowSums (S • U) H :=
  ((H.vecMulLinear.mapMatrixModule (Fin r)).map_smul S.val U).symm

theorem exists_smul_eq_add {j l : Fin r} (ne : l ≠ j) :
    ∃ S : GL (Fin r) F2, ∀ P : Fin r → Str N, S • P = update P j (P j + P l) := by
  refine ⟨.mkOfDetNeZero (transvection j l 1) (by simp [ne.symm]), fun P => funext fun i => ?_⟩
  by_cases h : i = j <;> simp [Units.smul_def, transvection, add_smul, -Matrix.Module.smul_apply, h]

namespace RowTest
variable (g : RowTest r N)

/-- The test, applied after a uniform invertible row operation. -/
def symmetrize : RowTest r N where
  deleted := g.deleted
  value D P := (unif (GL (Fin r) F2)).ex fun S => g.value D (S • P)
  nonneg _ _ := Law.ex_nonneg _ _ fun _ => g.nonneg ..
  le_one _ _ := Law.ex_le_const _ fun _ => g.le_one ..
  ignores D hD P P' agree := Law.ex_congr _ fun S => g.ignores D hD _ _ fun i c hc => by simp [Units.smul_def, agree _ c hc]

theorem invariant_symmetrize : g.symmetrize.Invariant := fun D P j l ne => by
  obtain ⟨T, hT⟩ := exists_smul_eq_add (N := N) ne
  simp only [symmetrize, ← hT, ← mul_smul]
  exact ex_unif_comp (law_mul_right T) fun S => g.value D (S • P)

/-- Symmetrizing changes no mean over a distribution that is itself invariant. -/
theorem ex_symmetrize (X : (Fin r → Str m) → Fin r → Str N) (commutes : ∀ (S : GL (Fin r) F2) U, S • X U = X (S • U)) :
    ((unif _).ex fun U => g.symmetrize.mean (X U)) = (unif _).ex fun U => g.mean (X U) := by
  simp only [mean, symmetrize, Law.ex_comm (unif (Fin r → Str m)), commutes]
  refine Law.ex_congr _ fun D => ?_
  simp only [fun S : GL (Fin r) F2 => ex_unif_comp (law_bijective (MulAction.bijective S)) fun U => g.value D (X U), Law.ex_const]

/-! ## The hybrid argument -/

/-- **Step 1.** If the mean falls by `r γ` when all rows are replaced, then it falls by `γ` at one of them. -/
theorem exists_drop {H : Matrix (Fin m) (Fin N) F2} {γ : ℝ}
    (falls : ((unif _).ex fun U => g.mean (rowSums U H)) + r * γ < (unif _).ex g.mean) :
    ∃ j, ((unif _).ex fun U => (unif _).ex fun u => g.probe j (rowSums U H) (u ᵥ* H)) + γ ≤
      (unif _).ex fun U => (unif _).ex (g.probe j (rowSums U H)) := by
  let hybrid (j : ℕ) := (unif _).ex fun U => (unif _).ex fun Q => g.mean (splice j (rowSums U H) Q)
  have resample {a : ℕ} (j : Fin r) (φ : (Fin r → Str a) → ℝ) :
      (unif _).ex φ = (unif _).ex fun P => (unif _).ex fun x => φ (update P j x) := by
    rw [unif_fun (Fin r)]
    exact Law.ex_pi_update _ j φ
  have before (j : Fin r) : hybrid j = (unif _).ex fun U => (unif _).ex (g.probe j (rowSums U H)) := by
    refine Law.ex_congr _ fun U => (resample j _).trans ((Law.ex_comm ..).trans ?_)
    refine Law.ex_congr _ fun x => Law.ex_congr _ fun Q => congrArg g.mean (funext fun i => ?_)
    by_cases h : i = j <;> simp [splice, h]
  have after (j : Fin r) : hybrid (j + 1) = (unif _).ex fun U => (unif _).ex fun u => g.probe j (rowSums U H) (u ᵥ* H) := by
    refine (resample j _).trans (Law.ex_congr _ fun U => Law.ex_congr _ fun u => Law.ex_congr _ fun Q => ?_)
    refine congrArg g.mean (funext fun i => ?_)
    by_cases h : i = j
    · simp [splice, rowSums, h]
    · have : i.val < j + 1 ↔ i.val < j := by have := Fin.val_ne_of_ne h; omega
      simp only [splice, rowSums, this, Function.update_of_ne h]
  by_contra! steady
  have total (j) (le : j ≤ r) : hybrid 0 ≤ hybrid j + j * γ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := steady ⟨j, le⟩
      rw [← before, ← after] at this
      push_cast
      linarith [ih (by omega)]
  have := total r le_rfl
  unfold hybrid splice at this
  simp only [Nat.not_lt_zero, Fin.is_lt, ite_true, ite_false, Law.ex_const] at this
  exact falls.not_ge this

/-- For very few matrices does the test do noticeably worse on sums of their rows than on uniform rows. -/
theorem pr_falls_le (hits : g.Hits ρ) (pos : 0 < q) (long : 2 ^ (0.469 * N : ℝ) * (2 / 2 ^ r) ≤ ρ)
    (small : ρ ≤ 16 * (q ^ 3 * μ)) (room : 2 ^ (r + s) / 2 ^ m ≤ μ) :
    ((unif (Matrix (Fin m) (Fin N) F2)).pr fun H =>
      HasDistance H ∧ ((unif _).ex fun U => g.mean (rowSums U H)) + r * (8 * q) < (unif _).ex g.mean) ≤ r * (μ / q) ^ s := by
  have step (j : Fin r) := pr_drop_le (φ := g.symmetrize.probe j)
    (fun _ _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => g.symmetrize.nonneg ..)
    (fun _ _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => g.symmetrize.le_one ..) room pos
  refine le_trans (Law.pr_mono _ fun H ⟨distance, falls⟩ => ?_) ((Law.pr_exists_le_card_mul_const _ step).trans_eq (by simp))
  rw [← g.ex_symmetrize (rowSums · H) (smul_rowSums · · H), ← g.ex_symmetrize (fun P => P) fun _ _ => rfl] at falls
  obtain ⟨j, drop⟩ := g.symmetrize.exists_drop falls
  exact ⟨j, (ex_variance_probe_le g.invariant_symmetrize hits long distance j).trans (by linarith), drop⟩

end RowTest
end AlekhnovichSize.EverySparse
