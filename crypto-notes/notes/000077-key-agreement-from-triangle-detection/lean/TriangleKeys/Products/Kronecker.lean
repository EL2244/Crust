import TriangleKeys.Cost.Samples

/-!
# Applying a Kronecker power of a fixed matrix

The `k`-th Kronecker power of a matrix acts on tables that are indexed by words of length `k`. Yates' algorithm applies the
matrix to one letter of the words after another, so it costs `k` passes over the table.
-/

noncomputable section
namespace TriangleKeys
open Finset Function
set_option synthInstance.maxSize 1024

section
variable {k : ℕ} {R C S : Type} [Fintype C] [Fintype S] [DecidableEq S]

/-- The Kronecker power of `M`, applied to `x`. -/
def kroneckerPower (M : R → C → F2) (x : (Fin k → C) → F2) (r : Fin k → R) : F2 := ∑ c, (∏ j, M (r j) (c j)) * x c

/-- The table after `M` has been applied to the first `done` letters. -/
private def partly (M : S → S → F2) (x : (Fin k → S) → F2) (done : ℕ) (s : Fin k → S) : F2 :=
  ∑ t, (∏ j : Fin k, if j < done then M (s j) (t j) else if s j = t j then 1 else 0) * x t

private theorem partly_zero (M : S → S → F2) (x : (Fin k → S) → F2) : partly M x 0 = x := by
  funext s
  simp [partly, Fintype.prod_boole, ← funext_iff]

private theorem partly_succ (M : S → S → F2) (x : (Fin k → S) → F2) (j : Fin k) (s : Fin k → S) :
    partly M x (j + 1) s = ∑ u, M (s j) u * partly M x j fun i => if i.val = j then u else s i := by
  simp only [partly, mul_sum, ← mul_assoc]
  refine (sum_congr rfl fun t _ => ?_).trans sum_comm
  simp only [← mul_prod_erase univ _ (mem_univ j), lt_irrefl, Nat.lt_succ_self, ite_true, ite_false]
  rw [Fintype.sum_eq_single (t j) fun u ne => by simp [ne], ite_eq_left rfl, one_mul]
  congr 2
  refine prod_congr rfl fun i other => ?_
  have ne : i.val ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase other)
  simp only [ne, ite_false, Nat.lt_succ_iff_lt_or_eq, or_false]

end

variable {m : Model} {k : ℕ → ℕ} {d : ℝ} {R C : Type} [Fintype R] [Written R] [Full R] [Fintype C] [Written C] [Full C]

/-- Words of logarithmic length over a fixed alphabet. -/
theorem Index.words (C : Type) [Fintype C] [Written C] [Full C] (h : Width k d) :
    Index (fun n => Fin (k n) → C) (length C * d) :=
  of_full ⟨(Param.pow (N := fun n => 2 ^ k n) (length C)).congr fun _ => by rw [length_array, pow_mul]⟩

theorem Index.strings (α : ℕ) (h : Width k d) : Index (fun n => Fin (k n) → Str α) (α * d) := (words _ h).mono (by simp)

/-- Yates' algorithm, for a square matrix. -/
private theorem yates {ρ : ℕ} (h : Width k d) (M : Str ρ → Str ρ → F2) :
    Computes m (ρ * d) fun n => kroneckerPower (k := k n) M := by
  have := Index.strings ρ h
  refine (Computes.loop h.param (fun n x => partly (k := k n) M x)
    (fun _ j y s => ∑ u, M (padded s j) u * y fun i => if i.val = j then u else s i)
    (.congr (f := fun _ x => x) .of_local fun _ => partly_zero M) fun n x j lt => funext fun s => ?_).congr fun n x => ?_
  · rw [partly_succ M x ⟨j, lt⟩, ← padded_rank s, rank_fin]
  · funext s
    simp [partly, kroneckerPower]

/-- A matrix with at most `2 ^ ρ` rows and columns is padded to a square one. -/
theorem computes_kroneckerPower [Nonempty R] [Nonempty C] {ρ : ℕ} (h : Width k d) (M : R → C → F2) (rows : length R ≤ ρ)
    (columns : length C ≤ ρ) : Computes m (ρ * d) fun n => kroneckerPower (k := k n) M := by
  have fits (A : Type) [Fintype A] [Written A] [Full A] [Nonempty A] (le : length A ≤ ρ) :
      Index (fun _ => A) 0 ∧ Index (fun n => Fin (k n) → A) (ρ * d) ∧ ∃ code : A → Str ρ, HasLeftInverse code := by
    obtain ⟨code⟩ : Nonempty (A ↪ Str ρ) := Embedding.nonempty_of_card_le <| by
      rw [← Nat.card_eq_fintype_card, Full.card]
      simpa using Nat.pow_le_pow_right two_pos le
    exact ⟨.of_full (.const _), (Index.words A h).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) h.nonneg), code,
      code.injective.hasLeftInverse⟩
  obtain ⟨_, _, rowCode, row, row_code⟩ := fits R rows
  obtain ⟨_, _, columnCode, column, column_code⟩ := fits C columns
  have := Index.strings ρ h
  have square := yates (m := m) h fun s t => if columnCode (column t) = t then M (row s) (column t) else 0
  refine ((square.call (a := ρ * d) fun n (x : (Fin (k n) → C) → F2) t => x fun j => column (t j)).step
    fun n _ y (r : Fin (k n) → R) => y fun j => rowCode (r j)).congr fun n x => funext fun r => ?_
  refine Fintype.sum_of_injective (columnCode ∘ ·) column_code.injective.comp_left _ _ (fun t outside => ?_) fun c => ?_
  · rw [Fintype.prod_ite_zero]
    exact mul_eq_zero_of_left (ite_eq_right fun codes => outside ⟨column ∘ t, funext codes⟩) _
  · simp [row_code _, column_code _]

end TriangleKeys
