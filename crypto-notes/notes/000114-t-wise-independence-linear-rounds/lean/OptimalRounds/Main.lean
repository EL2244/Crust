import OptimalRounds.FourWords
import OptimalRounds.LowMC
import OptimalRounds.Sparse
import OptimalRounds.Sparse.Diffusion
import OptimalRounds.Sparse.Examples
import OptimalRounds.Sparse.Gates

/-!
# All the theorems

Each cipher has a file of its own, and those are the places to start reading: `FourWords.lean`, `LowMC.lean` and
`Sparse.lean`. This file adds the statements that are about ciphers in general.
-/

noncomputable section
namespace OptimalRounds
open Equiv AESIndependence

theorem InRange.error_lt_one {n t : ℕ} {s : ℝ} (range : InRange n t s) : (2 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos range.pos)

/-- **Remark 7.2.** -/
theorem closeness_gives_security : ClosenessGivesSecurity := fun _ _ _ _ _ _ bijective few =>
  ⟨separation_of_pointwise, (·.resistsQueries bijective few), (·.statisticallyClose)⟩

/-- **Proposition 7.5.** -/
theorem rounds_are_necessary : RoundsAreNecessary := by
  intro V _ _ n t r s π card range
  have few := Nat.le_of_add_right_le range.add_two_le
  exact ⟨rounds_ge_precision card range.two_le range.add_two_le,
    rounds_ge_inputs card range.two_le few range.error_lt_one,
    fun close => ⟨rounds_ge_inputs_of_statistical card range.two_le few close,
      fun birthday => rounds_ge_queries (birthday.trans_eq card.symm) close⟩⟩

/-- **Remark 11.3.** -/
theorem diffusion_is_necessary : DiffusionIsNecessary := by
  intro m a b t r s E range
  have b_pos : 0 < b := Nat.pos_of_ne_zero <| by
    rintro rfl
    simpa using range.add_two_le
  exact Sparse.diffusion_needed E b_pos range.two_le
    ((Nat.le_of_add_right_le range.add_two_le).trans_eq (Sparse.card_block m a b).symm) range.error_lt_one

/-- The statements on the four-word cipher are about something: there is a field for every block of `4 b` bits. -/
theorem four_word_fields_exist {b : ℕ} (hb : b ≠ 0) : Fintype.card (GaloisField 2 b) ^ 4 = 2 ^ (4 * b) := by
  rw [GaloisField.fintype_card 2 b hb, ← pow_mul, mul_comm]

/-- So are those on LowMC: its S-box gives a layer of every shape. -/
theorem lowMC_layers_exist {g : ℕ} (pos : 0 < g) (rest : ℕ) :
    ∃ L : LowMC, L.sbox = lowMCSBox ∧ L.g = g ∧ L.rest = rest :=
  ⟨⟨.ofBijective _ lowMC_sbox_qualifies.1, g, rest, lowMC_sbox_qualifies.2.trans_lt (by omega), pos⟩, rfl, rfl, rfl⟩

/-- Every row of the table after Remark 10.4 has an S-box. The weaker two consist of two Toffoli gates and of one. -/
theorem lowMC_sboxes_exist : ∀ j ∈ [0, 1, 3], ∃ π : Perm (Word 3), affineComponents π = j := by
  have witness {j : ℕ} (π : Word 3 → Word 3) (h : Function.Bijective π ∧ affineComponents π = j) :
      ∃ π : Perm (Word 3), affineComponents π = j := ⟨.ofBijective π h.1, h.2⟩
  simp only [List.forall_mem_cons]
  exact ⟨witness _ lowMC_sbox_qualifies,
    witness (fun x => ![x 0 + x 1 * x 2, x 1 + (x 0 + x 1 * x 2) * x 2, x 2]) (by decide +kernel),
    witness (fun x => ![x 0 + x 1 * x 2, x 1, x 2]) (by decide +kernel), nofun⟩

end OptimalRounds
