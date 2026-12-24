import WorstCaseLpn.Labels.Security

/-! # A key that computes its own labels (Sections 8.3 and 9.2)

* `Labels/Garbling`: the shares of the inputs of a circuit of votes compute noisy labels.
* `Labels/Security`: if the circuit computes pseudorandom masks, and the blocks are hard, then these shares are hard to find.
* `Labels/Clean`: the noisy labels encrypt clean ones. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Labels

variable {I K : Type} [Fintype I] [Fintype K] {B N r l L S : ℕ} {β : ℝ}

set_option synthInstance.maxSize 512 in
/-- **Proposition 8.1 at one length.** The number of voters has to be well above `r ^ 2 * log L`. -/
theorem hardPlanted_of_masks (fits : Fits I K B N (Fin l × K) L) (short : l ≤ L) (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r)
    (voters : 8 * (L : ℝ) ^ 3 ≤ Real.exp ((β / r * β) ^ 2 * Fintype.card K / 2))
    (masks : HasMaskCircuit I K r B N (Fin l × K) β (S + L ^ 40) (1 / 4)) (blocks : HardBlocks N B β (S + L ^ 40) (1 / 4)) :
    HardPlanted (Fintype.card (I × Fin N)) l (L ^ 40) S := by
  have room : S + len (Place I N (Fin l × K) → F2 → F2) + L ^ 18 ≤ S + L ^ 40 :=
    (add_assoc ..).trans_le (Nat.add_le_add_left (by size_bound fits) S)
  obtain ⟨setup, proper, hidden⟩ := noisy_labels_hide_key fits β0 β1 r0
    (masks.imp fun _ => And.imp_right (·.mono room le_rfl)) (blocks.imp fun _ => And.imp_right (·.mono room le_rfl))
  have majorities : Fintype.card (Fin B × Fin N) + Fintype.card ((I × Fin N) × Fin l) ≤ L ^ 3 + L ^ 3 :=
    add_le_add (by size_bound fits) (by size_bound fits)
  have mostly_right : (setup.bind fun q => garble β (β / r) q.1 q.2).pr (¬MostlyRight evaluate ·) ≤ 1 / 4 :=
    setup.ex_le_const_support fun q possible =>
      (evaluate_is_mostly_right β0.le β1 (by positivity) ((div_le_self β0.le (by exact_mod_cast r0)).trans β1)
        (proper q possible).1 (proper q possible).2).trans <| by
        replace majorities := (Nat.cast_le (α := ℝ)).2 majorities
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow] at majorities
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
  exact .of_planted ((clean_labels_hide_key hidden mostly_right).mono le_rfl (by norm_num))
    ((hasCirc_decrypt (hasCirc_evaluate fits) fits.voters).mono (by size_bound fits)) (by size_bound fits)

end WorstCaseLpn
