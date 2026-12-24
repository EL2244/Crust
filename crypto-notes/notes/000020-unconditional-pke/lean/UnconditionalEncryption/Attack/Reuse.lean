import UnconditionalEncryption.Attack.Circuits
import UnconditionalEncryption.Attack.EncryptionCost

/-!
# The gap disappears if a key is used for many messages

Three costs are compared with the number `k N ν` of bits in the look-ups of one word length. A sender needs `Ω(k N ν)` gates.
Eve writes out the tables, once, with `O(p k N ν)` gates. She then decrypts with far fewer than `k N ν` gates.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter
set_option synthInstance.maxSize 2048

/-- Eve's two circuits, as lists of gates that read the bits of the public key and of the ciphertext. -/
theorem Implementation.exists_attack {ℓ s s' : ℕ} {D : Design ℓ} {S : Scheme ℓ} (I : Implementation D S)
    (expanding : HasCirc D.expand s)
    (decrypting : HasCirc (fun x : D.Expanded × D.Ciphertext => D.decryptFromTables x.1 x.2) s') :
    ∃ (t : ℕ) (prepare : Netlist (Fin S.pkLength) (Fin t)) (decrypt : Netlist (Fin t ⊕ Fin S.ctLength) (Fin ℓ)),
      (∀ x m y, decrypt.run (Sum.elim (prepare.run (S.publicKey x)) (S.encrypt (S.publicKey x) m y)) = m) ∧
      gates prepare = s ∧ gates decrypt = s' := by
  obtain ⟨t, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Idx D.Expanded)
  obtain ⟨key, text, keyWires, textWires, correct⟩ := I.exists_readers
  obtain ⟨tables, tableWires, tables_eq⟩ := exists_reader σ.symm
  have writing : IsProj (listBits σ.symm) := .pi fun _ => IsProj.id.bit _
  obtain ⟨prepare, prepares⟩ := hasCirc_iff_run.1 (writing.comp_circ (expanding.comp_proj keyWires))
  obtain ⟨decrypt, decrypts⟩ := hasCirc_iff_run.1 <| decrypting.comp_proj
    (f := fun x : Fin t ⊕ Fin S.ctLength → F2 => (tables fun i => x (.inl i), text fun i => x (.inr i)))
    ((tableWires.comp (by fun_prop)).prodMk (textWires.comp (by fun_prop)))
  refine ⟨t, ⟨s, prepare⟩, ⟨s', decrypt⟩, fun x m y => ?_, rfl, rfl⟩
  simp only [Netlist.run, prepares, decrypts, Sum.elim_inl, Sum.elim_inr, tables_eq]
  exact correct x m y

theorem ratio_rpow_le (n ℓ : ℕ) : (n / ℓ : ℝ) ^ (1 / 20 : ℝ) ≤ (maxWordLength n ℓ + 1 : ℝ) ^ 20 :=
  calc (n / ℓ : ℝ) ^ (1 / 20 : ℝ) = ((n / ℓ : ℝ) ^ (1 / 400 : ℝ)) ^ 20 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (maxWordLength n ℓ + 1 : ℝ) ^ 20 := pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le 20

theorem reuse_closes_the_gap : ReuseClosesTheGap := by
  rintro S ⟨c₀, standard⟩
  obtain ⟨C, expanding⟩ := hasCirc_expand c₀
  obtain ⟨A, decrypting⟩ := hasCirc_decryptFromTables
  have puzzles := ForLargeRatios.of_eventually (eventually_puzzles_le c₀ A)
  have someLength := ForLargeRatios.of_eventually (Q := fun n ℓ p => IsWordLength n ℓ p (2 ^ Nat.log 2 p))
    ((eventually_ge_atTop (2 ^ 13)).mono fun p large n ℓ regime => regime.isWordLength_largest large)
  refine ⟨2048 * C, (standard.and (puzzles.and someLength)).mono ?_⟩
  rintro n ℓ ⟨⟨D, std, ⟨I⟩⟩, puzzles, length⟩
  obtain ⟨j, -⟩ := (std.w_iff _).2 length
  have pos : 0 < maxWordLength n ℓ := (Nat.two_pow_pos _).trans_le length.2.2
  have sparse : 5 ≤ sparsity (maxWordLength n ℓ) :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left (by omega) 5).trans (le_two_pow_sparsity _))
  obtain ⟨t, prepare, decrypt, correct, prepare_eq, decrypt_eq⟩ := I.exists_attack (expanding D std pos) (decrypting D std)
  refine ⟨t, prepare, decrypt, correct, fun E computes => ?_⟩
  have sender := I.le_gates_enc std.protocol sparse j computes
  rw [std.perCell_eq] at sender
  constructor
  · calc (gates prepare : ℝ) ≤ C * maxWordLength n ℓ * (2048 * gates E) := by
          rw [prepare_eq]; exact_mod_cast Nat.mul_le_mul_left _ sender
      _ ≤ C * (n / ℓ : ℝ) ^ (1 / 400 : ℝ) * (2048 * gates E) := by gcongr; exact Nat.floor_le (by positivity)
      _ = _ := by ring
  · calc (n / ℓ : ℝ) ^ (1 / 20 : ℝ) * gates decrypt ≤ (maxWordLength n ℓ + 1 : ℝ) ^ 20 * gates decrypt :=
          mul_le_mul_of_nonneg_right (ratio_rpow_le n ℓ) (Nat.cast_nonneg _)
      _ ≤ gates E := by
          rw [decrypt_eq]; exact_mod_cast Nat.le_of_mul_le_mul_left ((puzzles D std).trans sender) (by norm_num)

end UnconditionalEncryption
