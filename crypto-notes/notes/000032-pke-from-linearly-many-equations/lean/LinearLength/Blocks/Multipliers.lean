import LinearLength.Background.LocalCodes
import LinearLength.Blocks.Shape

/-!
# Multipliers on `H (q, s, m)`

A multiplier is a function on the blocks that is a polynomial of low degree around every unknown. That there are many of
them is Theorem 5.3 (a) of note 000203 on Tanner codes, the one deep result behind the scheme.
-/

noncomputable section

namespace LinearLength.Blocks
open Finset LinearCode Tanner.LargeGirth

variable {F : Type} [Field F] [Fintype F] {s m : ℕ} {θ : Fin s → F}

section
variable {h : Fin s → ℕ} (factorization : ∏ i, h i = Fintype.card F)
include factorization

/-- The inequality (3.1), for any factorization of `q`. In part `i`, the degree is less than `l i` plus the offset. -/
theorem le_dim_code {o l : Fin s → ℕ} (offsets : ∀ i, Tanner.offset h i ≤ o i)
    (range : ∀ i, 1 ≤ l i ∧ l i ≤ Fintype.card F) (S : Finset (group m θ)) :
    (∏ i, (l i / Fintype.card F : ℝ)) * #S ≤ (restricted (code m θ h fun i => l i + o i - 1) S).dim :=
  dim_restricted (code m θ h _) S ▸ Tanner.hereditary_rate F s m θ h factorization o l offsets range S

/-- The blocks around an unknown have distinct evaluation points. -/
theorem point_injective (g : group m θ) (i : Fin s) : (point m θ h i ∘ star g i).Injective := fun t t' same => by
  simp only [Function.comp, star_apply, point_mul_steps factorization, add_right_inj] at same
  rw [← pow_pow_twist factorization i t, same, pow_pow_twist factorization]

end

omit [Fintype F] in
theorem comp_star_mem {h d : Fin s → ℕ} {β : group m θ → F} (hβ : β ∈ code m θ h d) (g : group m θ) (i : Fin s) :
    β ∘ star g i ∈ reedSolomon (point m θ h i ∘ star g i) (d i + 1) := hβ (i, g)

theorem dim_code_edgesAt_le (h : Fin s → ℕ) (d : ℕ) (v : (blocks θ m).Unknown) :
    (restricted (code m θ h fun _ => d) ((blocks θ m).edgesAt v)).dim ≤ d + 1 := by
  obtain ⟨g, i, rfl⟩ := exists_unknown_eq v
  rw [edgesAt_eq, dim_restricted_map, restricted_univ]
  calc ((code m θ h fun _ => d).restrict (star g i)).dim ≤ (reedSolomon (point m θ h i ∘ star g i) (d + 1)).dim :=
        Submodule.finrank_mono fun _ mem => by
          obtain ⟨β, hβ, rfl⟩ := mem_restrict.1 mem
          exact comp_star_mem hβ g i
    _ ≤ d + 1 := (dim_ofGenerator_le _).trans_eq (Fintype.card_fin _)

/-- With equal factors, the offsets are at most `3 q / h`. -/
theorem offset_le {h : ℕ} (large : 3 ≤ h) (i : Fin (s + 1)) : Tanner.offset (fun _ => h) i ≤ 3 * h ^ s := by
  rw [(Tanner.offset_bounds _ i).2]
  clear i
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_Ico_succ_top (by omega), pow_succ']
    linarith [Nat.mul_le_mul_right (h ^ s) large]

/-- The receiver's multipliers: the functions of degree less than `4 q / h` around every unknown, where `q = h ^ 15`. -/
abbrev multipliers (θ : Fin 15 → F) (h m : ℕ) : LinearCode F (blocks θ m).Edge :=
  code m θ (fun _ => h) fun _ => h ^ 14 + 3 * h ^ 14 - 1

/-- They are `(1 / q, 60 / h)`-multipliers. There are `15 M / q` unknowns, with dimension at most `4 q / h` each. -/
theorem hasMultipliers (θ : Fin 15 → F) {h : ℕ} (large : 3 ≤ h) (size : Fintype.card F = h ^ 15) (m : ℕ) :
    (blocks θ m).HasMultipliers (multipliers θ h m) (1 / h ^ 15) (60 / h) := by
  have pos : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have one : 1 ≤ h ^ 14 := Nat.pow_pos (by omega)
  constructor
  · intro S
    refine le_of_eq_of_le ?_ (le_dim_code (h := fun _ => h) (by simp [size]) (offset_le large)
      (fun _ => ⟨one, size ▸ Nat.pow_le_pow_right (by omega) (by omega)⟩) S)
    rw [prod_const, size, card_univ, Fintype.card_fin]
    push_cast
    field_simp
  · have unknowns : (Fintype.card (blocks θ m).Unknown * h ^ 15 : ℝ) = 15 * (blocks θ m).M := by
      exact_mod_cast size ▸ card_unknown_mul (θ := θ) (m := m)
    calc _ ≤ ∑ _v : (blocks θ m).Unknown, (4 * h ^ 14 : ℝ) := sum_le_sum fun v _ => by
          exact_mod_cast (dim_code_edgesAt_le _ _ v).trans (show _ ≤ 4 * h ^ 14 by omega)
      _ = 60 / h * (blocks θ m).M := by
          rw [sum_const, card_univ, nsmul_eq_mul, div_mul_eq_mul_div, eq_div_iff pos.ne']
          linear_combination 4 * unknowns

end LinearLength.Blocks
