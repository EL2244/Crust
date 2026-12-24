import MerklePuzzles.Models.Reading

/-!
# Writing out a value whose length varies

To call a program at a length that depends on the input, a reduction has to write an argument whose type depends on the
input too.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Finset

theorem size_eq_card {m L : ℕ} (short : m < 2 ^ L) : m.size = #{i : Fin L | 0 < m / 2 ^ i.val} := by
  simp [← Nat.lt_size, Fin.card_filter_val_lt, Nat.size_le.2 short]

theorem toNat_add_le {W : ℕ} (z : Bounded W) : (z.val + W).toNat ≤ 2 * W := by
  have := abs_le.1 z.2
  omega

theorem bitAt_bounded {W : ℕ} (z : Bounded W) (i : ℕ) :
    bitAt (wires z) i = decide ((z.val + W).toNat / 2 ^ i % 2 = 1) := by
  rw [← Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_or_ge i (2 * W).size with lt | ge
  · exact (bitAt_of_lt (wires z) lt).trans (wires_bounded _ _)
  · rw [bitAt_of_le (wires z) ge, Nat.testBit_lt_two_pow ((toNat_add_le z).trans_lt (Nat.size_le.1 ge))]

variable [Scale] [Model] {Z : ℕ → Type} [∀ N, Stored (Z N)] {B : ℕ → ℕ} {u v : ∀ N, Z N → ℕ}

/-- Any number of bits can be dropped from a word. -/
theorem local_shift (poly : Poly B) (le : ∀ N z, u N z ≤ B N) (hu : Local u := by locality)
    (hv : Local v := by locality) : Local fun N z => u N z / 2 ^ v N z := by
  obtain ⟨c, short⟩ := poly.exists_lt_two_pow
  have capped : Local fun N z => u N z / 2 ^ min (v N z) (c * logScale N) :=
    .div_pow (fun N => c * logScale N) poly le fun _ _ => min_le_right ..
  refine capped.of_eq fun N z => ?_
  have lt := (le N z).trans_lt (short N)
  rcases le_total (v N z) (c * logScale N) with few | many
  · rw [min_eq_left few]
  · rw [min_eq_right many, Nat.div_eq_of_lt lt, Nat.div_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right two_pos many))]

theorem local_bit_length (poly : Poly B) (le : ∀ N z, u N z ≤ B N) (hu : Local u := by locality) :
    Local fun N z => (u N z).size := by
  obtain ⟨c, short⟩ := poly.exists_lt_two_pow
  have : Local fun N (p : Z N × ℕ) => u N p.1 / 2 ^ p.2 := local_shift poly fun N p => le N p.1
  exact .formula (fun N z => #{i : Fin (c * logScale N) | 0 < u N z / 2 ^ i.val})
    fun N z => (size_eq_card ((le N z).trans_lt (short N))).symm

variable {X : ∀ N, Z N → Type} [∀ N z, Written (X N z)]

/-- The number of bits of `x`, and each of these bits, are easy to compute. -/
structure Spells (x : ∀ N z, X N z) : Prop where
  length : Local fun N z => Written.length (X N z)
  bits : Local fun N (p : Z N × ℕ) => bitAt (wires (x N p.1)) p.2

/-- An array whose number of entries varies. -/
theorem Spells.array (entry : ∀ N z, ℕ → X N z) (count : Local u) (h : Spells fun N (p : Z N × ℕ) => entry N p.1 p.2) :
    Spells fun N z (j : Fin (u N z)) => entry N z j := by
  have size : Local fun N z => Written.length (X N z) := h.length.comp ((Local.id (X := Z)).pair (.param fun _ => 0))
  have bit : Local fun N (p : (Z N × ℕ) × ℕ) => bitAt (wires (entry N p.1.1 p.1.2)) p.2 := h.bits
  exact ⟨count.mul size, .formula (fun N p => if p.2 / Written.length (X N p.1) < u N p.1 then
      bitAt (wires (entry N p.1 (p.2 / Written.length (X N p.1)))) (p.2 % Written.length (X N p.1)) else false)
    fun N p => (bitAt_array (fun j : Fin (u N p.1) => entry N p.1 j) p.2).symm⟩

/-- An integer whose range varies. -/
theorem Spells.bounded {x : ∀ N z, Bounded (u N z)} (poly : Poly B) (le : ∀ N z, u N z ≤ B N) (bound : Local u)
    (value : Local fun N z => (x N z).val) : Spells x := by
  have twice := (Poly.infer fun _ => 2).mul poly
  have : Local fun N (p : Z N × ℕ) => ((x N p.1).val + u N p.1).toNat / 2 ^ p.2 :=
    local_shift twice fun N p => (toNat_add_le _).trans (Nat.mul_le_mul_left 2 (le N p.1))
  refine ⟨local_bit_length (u := fun N z => 2 * u N z) twice fun N z => Nat.mul_le_mul_left 2 (le N z), ?_⟩
  simp only [bitAt_bounded]
  locality

end MaxCutOneWay
