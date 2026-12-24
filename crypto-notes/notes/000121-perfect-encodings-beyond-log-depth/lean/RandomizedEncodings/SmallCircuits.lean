import RandomizedEncodings.SmallCircuits.Loop
import RandomizedEncodings.Calls.Tables
import RandomizedEncodings.Labels.Statements
import RandomizedEncodings.Labels.FromCalls
import RandomizedEncodings.Narrowing.Wires

/-! # Long keys grow slowly (Proposition 9.4)

Go round the loop once for each layer, and once more with a code for all the inputs, so that the last address bits do
not depend on the circuit. Only then convert the lookups to labels. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset
open scoped Pointwise

/-- **Proposition 9.4**, for formulas in any `2 ^ d` predicates. -/
theorem link_of_hasDepth : ∃ C : ℕ, ∀ d ≥ 2, ∀ (Y : Type) (V : Finset (Y → F2)), #V ≤ 2 ^ d →
    ∃ Z : Finset (Y → F2), (∀ z ∈ Z, z ∈ Submodule.span F2 (V : Set (Y → F2))) ∧ #Z ≤ 2 ^ d ^ C ∧
      ∀ f : Y → F2, HasDepth ↑V d f → Link (d ^ C) (d ^ C) f ↑Z := by
  classical
  obtain ⟨C, closes⟩ := Loop.closes
  refine ⟨C * 3 + 5, fun d hd Y V hV => ?_⟩
  obtain ⟨t, ℓ, ϰ, reduce, hℓ, hℓt, hdt, ht, hℓ', hϰ⟩ := closes d hd
  have budget : (d ^ C) ^ 3 * 2 ^ 5 ≤ d ^ (C * 3 + 5) := by
    rw [pow_add d, pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 5)
  generalize d ^ C = s at *
  generalize d ^ (C * 3 + 5) = total at *
  have turns : 2 * (d + 1) ≤ t := by nlinarith
  have square : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have cube : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Ω, _, q, hq, symbols⟩ := exists_code (d := d) (fun v : V => v.val) (by omega) (by simpa using hV)
  replace hq : IsFamily q t t fun v : V => v.val := hq.mono (by nlinarith) (by omega)
  -- The list consists of the short sums of the symbols of this code.
  let Z := ϰ • insert 0 (univ.image q)
  have hZ : ↑Z = sumsOf ϰ (Set.range q) := by simp [Z]
  refine ⟨Z, hZ.subset.trans (sumsOf_subset (Set.range_subset_iff.2 (by simpa using symbols))), ?_, fun f hf => ?_⟩
  · have few : #(univ.image q) < 2 ^ (s + 1) :=
      (card_image_le.trans hq.card_le).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc #Z ≤ (2 ^ (s + 1)) ^ ϰ := card_nsmul_le.trans (Nat.pow_le_pow_left ((card_insert_le _ _).trans few) ϰ)
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left s hϰ])
  obtain ⟨O, -, inputs, after⟩ := Loop.cross_layers reduce hℓ hℓt hdt hf le_rfl
  obtain ⟨B, n, hB, hB', rate, lookups⟩ := (after.turn reduce hℓt (fun g hg => (inputs g hg).mono (by omega))
    (hV.trans (Nat.pow_le_pow_right two_pos (by omega))) hq).mono hZ.superset
  have nonempty : (Z : Set (Y → F2)).Nonempty := (insert_nonempty _ _).nsmul
  have hn : n ≤ 2 * B := by
    exact_mod_cast rate.trans (mul_le_mul_of_nonneg_right (Loop.rate_le_two turns) B.cast_nonneg)
  have encoder : (d + 1) * ϰ ≤ s * s := Nat.mul_le_mul (by omega) hϰ
  have decoder : (d + 1) ^ 2 * ϰ ≤ s ^ 2 * s := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hϰ
  refine ⟨B, hB, hB'.trans (Nat.pow_le_pow_right two_pos (by linarith)),
    (lookups.bind fun _ => lookup_from_labels nonempty).mono ?_ (by linarith) (by linarith)⟩
  calc n * 2 ^ (2 * ℓ + 2) = n * (4 * (2 ^ ℓ) ^ 2) := by ring
    _ ≤ 2 * B * (4 * s ^ 2) := by gcongr
    _ = 8 * s ^ 2 * B := by ring
    _ ≤ total * B := Nat.mul_le_mul_right B (by omega)

/-- **Proposition 9.4.** -/
theorem small_circuits : SmallCircuits := by
  classical
  obtain ⟨C, hC⟩ := link_of_hasDepth
  refine ⟨C + 2, fun d hd ℓ hℓ => ?_⟩
  obtain ⟨Z, linear, hcard, links⟩ := hC d hd _ (univ.image (outputBit (id : Str ℓ → Str ℓ)))
    (card_image_le.trans (by simpa using hℓ))
  rw [coe_image, coe_univ, Set.image_univ] at linear links
  have room : d ^ C + 2 ≤ d ^ (C + 2) := by
    have := Nat.one_le_pow C d (by omega)
    have := Nat.mul_le_mul_left (d ^ C) (Nat.pow_le_pow_left hd 2)
    rw [pow_add]; omega
  refine ⟨Z, linear, hcard.trans (Nat.pow_le_pow_right two_pos (by omega)), fun f hf => ?_⟩
  obtain ⟨B, hB, hB', h⟩ := links _ (hf.hasDepth 0)
  refine ⟨B, hB, hB'.trans (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, d ^ (C + 2) = D + 2 := ⟨d ^ (C + 2) - 2, by omega⟩
  rw [hD]
  exact EncodedBy.replaceable (h.mono (Nat.mul_le_mul_right B (by omega)) (by omega) (by omega))

end RandomizedEncodings
