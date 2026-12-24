import CipherToDecoding.Cycle.Closing
import CipherToDecoding.Cycle.Compress
import CipherToDecoding.Cycle.Masked
import CipherToDecoding.Cycle.Seal
import CipherToDecoding.Reduction.Tables

/-!
# The cycle: a matrix that looks uniform although a few of its columns add up to zero

Section 11. Masks make any matrix look uniform but leave terms over, and each block of the matrix cancels the terms that
the next one leaves (`Cycle/Matrix.lean`). The last block must cancel those of the first, although it may not depend on
their keys. So the first masks are encrypted under a short seed (`Cycle/Seal.lean`), and the blocks run a program that
decrypts them (`Cycle/Sweeps.lean`). The solution has weight about `W ^ J` for a seed of `J` pieces, which is why the
seed must be short.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Fintype Matrix

/-- **Steps 1 to 3 of Proposition 11.1.** If small programs decrypt the masks of the first sweep from a seed of `J + 1`
pieces, then some cycle closes whenever they decrypt correctly. -/
theorem exists_decrypting_cycle {F Text : ℕ → Type} [∀ s, Fintype (F s)] [hF : Few F] [∀ s, Bits (Text s)]
    {J L W : ℕ → ℕ} (small_J : Small J) (small_stack : Small fun s => (W s + 1) ^ (J s + 1))
    (fits : ∀ᶠ s in atTop, L s ≤ (J s + 1) * (s + 1))
    {dec : ∀ s, Fin (J s + 1) × Str (s + 1) × F s → Str (L s) × Text s → F s → F2}
    (program : ∃ c m, Small c ∧ Feasible m ∧ ∀ᶠ s in atTop, ∀ name, HasProgram (dec s name) (c s) (m s))
    (sparse : ∀ s name z, hammingNorm (dec s name z) ≤ W s) :
    ∃ (ℓ w : ℕ → ℕ) (C : ∀ s, Cycle (Sweeps.Key (ℓ s) (J s) (Fin (s + 1)) (F s)) (F s) (Text s)),
      Small ℓ ∧ Small w ∧ (Few fun s => (C s).Carried) ∧ ∀ᶠ s in atTop, ∀ Φ z, (∀ k, hammingNorm (Φ k) ≤ W s) →
        (∀ name, dec s name z = Φ (0, name)) → (C s).Closes (.of Φ) z.2 (w s) := by
  classical
  have _ (s : ℕ) : Inhabited (F s) := Classical.inhabited_of_nonempty (hF.nonempty s)
  -- pad the seed so that it fills its pieces
  have places (s) : ∃ place : Fin (L s) → Fin (J s + 1) × Fin (s + 1), L s ≤ (J s + 1) * (s + 1) → place.Injective := by
    by_cases fits : L s ≤ (J s + 1) * (s + 1)
    · obtain ⟨place⟩ : Nonempty (Fin (L s) ↪ Fin (J s + 1) × Fin (s + 1)) :=
        Function.Embedding.nonempty_of_card_le (by simpa using fits)
      exact ⟨place, fun _ => place.injective⟩
    · exact ⟨default, fun h => (fits h).elim⟩
  choose place injective using places
  obtain ⟨c, m, small_c, feasible_m, program⟩ := program
  have first := smallProgram_firstStack (dec := fun s name z => dec s name (fun i => z.1 (place s i), z.2)) small_J
    small_stack small_c feasible_m (program.mono fun s program name => (program name).comp_affine (by fun_prop))
    fun s name _ => sparse s name _
  obtain ⟨ℓ, w, C, small_ℓ, small_w, few, closes⟩ :=
    first.exists_cycle (by simp only [card_fin]; small) small_J small_stack
  refine ⟨ℓ, w, C, small_ℓ, small_w, few, ?_⟩
  filter_upwards [fits, closes] with s fits closes Φ z light correct
  refine closes Φ (Function.extend (place s) z.1 0) z.2 light ?_
  simp only [(injective s fits).extend_apply, Prod.mk.eta, correct]

/-- **Steps 4 and 5.** A cycle that closes with probability one half, on a text that hides the keys, gives a planted
system. There are so many features that the noisy equation probably holds for all selected masks, in all rows. -/
theorem Masks.planted_of_cycle {E : Secure} (M : Masks E) {R F Key Text : ℕ → Type} [∀ s, Fintype (R s)]
    [∀ s, Fintype (F s)] [∀ s, Fintype (Key s)] [∀ s, Bits (Text s)] [Few R] [hF : Few F] [Few Key] [Short Text]
    (features : ∀ s, card (R s × Fin (2 ^ s)) * 2 ^ s ≤ card (F s)) (C : ∀ s, Cycle (Key s) (F s) (Text s))
    [Few fun s => (C s).Carried] (texts : ∀ s, Matrix (Key s) (F s) F2 → Law (Text s))
    (hides : ∀ Φ : ∀ s, Matrix (Key s) (F s) F2, (fun s => texts s (Φ s)) ≋ fun s => texts s 0)
    {w : ℕ → ℕ} (small_w : Small w)
    (closes : ∀ᶠ s in atTop, ∀ Φ : Key s → F s → F2, (∀ k, hammingNorm (Φ k) ≤ M.weight s) →
      1 / 2 ≤ (texts s (.of Φ)).pr fun text => (C s).Closes (.of Φ) text (w s)) : Nonempty (Planted R) := by
  obtain ⟨Γ, σ, easy_Γ, sparse, rare⟩ := M.relation F
  refine Planted.of_kernel (M.cycleMatrix_alike (fun s => R s × Fin (2 ^ s)) C Γ σ texts easy_Γ hides)
    (fun s i => (C s).one i.1 * M.unit s i.2) (small_w.mul M.small_mon) ?_
  filter_upwards [rare, closes, (((Small.const 2).mul small_w).mul M.small_loss).le_two_pow] with s rare closes large
  refine M.cycleMatrix_kernel _ C Γ σ texts (by positivity) ?_ rare fun κ =>
    closes (fun k => σ s (κ k)) fun _ => sparse s _
  have : (card (R s × Fin (2 ^ s)) * (2 * w s * M.loss s) : ℝ) ≤ card (F s) := by
    exact_mod_cast (Nat.mul_le_mul_left _ large).trans (features s)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 (card_pos_iff.2 (hF.nonempty s)))]
  linarith

/-- The seed fits into `s ^ (ξ - 1)` pieces of `s` bits. -/
theorem Seed.length_le_pieces {ξ : ℝ} {I : ℕ → Type} [∀ s, Fintype (I s)] (seed : Seed ξ I) :
    ∀ᶠ s : ℕ in atTop, seed.length s ≤ (⌈(s : ℝ) ^ (ξ - 1)⌉₊ + 1) * (s + 1) := by
  filter_upwards [seed.length_le, eventually_gt_atTop 0] with s le pos
  have pos : (0 : ℝ) < s := by exact_mod_cast pos
  have split := Real.rpow_add_one pos.ne' (ξ - 1)
  rw [sub_add_cancel] at split
  have : seed.length s ≤ ⌈(s : ℝ) ^ (ξ - 1)⌉₊ * s := by
    exact_mod_cast (le.trans split.le).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) pos.le)
  exact this.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

/-- **Proposition 11.1 and Corollary 11.2.** If the masks are so sparse that `W ^ J` is small, there is a planted system
with any feasible number of rows. -/
theorem Setting.planted (S : Setting) (M : Masks S.masking)
    (small_stack : Small fun s => (M.weight s + 1) ^ (⌈(s : ℝ) ^ (S.ξ - 1)⌉₊ + 1)) (R : ℕ → Type) [∀ s, Fintype (R s)]
    [Few R] : Nonempty (Planted R) := by
  -- the seed has `J + 1` pieces
  obtain ⟨J, small_stack, fits, small_J⟩ : ∃ J : ℕ → ℕ, (Small fun s => (M.weight s + 1) ^ (J s + 1)) ∧
      (∀ᶠ s in atTop, S.seed.length s ≤ (J s + 1) * (s + 1)) ∧ Small J := by
    refine ⟨fun s => ⌈(s : ℝ) ^ (S.ξ - 1)⌉₊, small_stack, S.seed.length_le_pieces, Small.id.of_le ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact Nat.ceil_le.2 ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs)
      (by linarith [S.budget, S.one_le_ρ])).trans (Real.rpow_one _).le)
  -- there are many more features than rows
  obtain ⟨F, _, _, features⟩ : ∃ (F : ℕ → Type) (_ : ∀ s, Fintype (F s)) (_ : Few F),
      ∀ s, card (R s × Fin (2 ^ s)) * 2 ^ s ≤ card (F s) :=
    ⟨fun s => (R s × Fin (2 ^ s)) × Fin (2 ^ s), inferInstance, inferInstance, fun s => by simp⟩
  have : Few fun s => Fin (J s + 1) := .fin (by feasible) fun _ => Nat.succ_pos _
  have : Few fun s => Str (s + 1) := .of_card (by simp only [card_fun, ZMod.card, card_fin, pow_succ]; feasible)
  -- encrypt the masks of the first sweep under the seed, and let the cycle decrypt them
  obtain ⟨T⟩ := S.masking.tableEncryption (fun s => Fin (J s + 1) × Str (s + 1) × F s) F M.small_weight
  obtain ⟨ℓ, w, C, _, small_w, _, closes⟩ := exists_decrypting_cycle (dec := S.seed.opened T) small_J small_stack fits
    (S.seed.program_opened T) fun s name _ => T.sparse s name _
  have : Few fun s => Fin (ℓ s + 1) := .fin (by feasible) fun _ => Nat.succ_pos _
  refine M.planted_of_cycle features C (fun s Φ => (S.seed.sealed T s fun name => Φ (0, name)).map Prod.snd)
    (fun Φ => S.seed.sealed_hides T fun s name => Φ s (0, name)) small_w ?_
  filter_upwards [closes, S.seed.opened_sealed T] with s closes opens Φ sparse
  rw [Law.pr_map]
  exact (opens (fun name => Φ (0, name)) fun _ => sparse _).trans (Law.pr_mono _ fun z => closes Φ z sparse)

end CipherToDecoding
