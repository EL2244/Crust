import RandomizedEncodings.Fourier.Lookups

/-! # Shift calls at a rate close to one (Lemma 9.3)

The junk of each of the `2 ^ p` terms is sent separately, so a fraction `1 / poly(p)` of junk is small enough, and a
vote among `O(log p)` pairs achieves it. Unlike the paper's, this encoding masks its own address, so that it needs no
public state. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset Matrix

namespace Fourier

variable {Y P S W : Type} [Fintype P] [DecidableEq P] [Fintype W]

/-- A shift call at `τ` is also a shift call at `τ + μ`, on shifted tables. -/
theorem exists_tables {J : Type} [Fintype J] [DecidableEq J] {τ : Y → P → F2} {s : S → P → F2} {γ : S → W → F2}
    (μ : P → F2) (f : Y → J × S → F2) (hf : f ∈ shifts J τ s γ) :
    ∃ z, ∀ y, f y = shiftMatrix J s γ (τ y + μ) *ᵥ z := by
  obtain ⟨z, hz⟩ := hf
  refine ⟨fun m => z m.2.1 m.1 (m.2.2 + μ), fun y => funext fun ⟨j, σ⟩ => ?_⟩
  rw [hz, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [shiftMatrix, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← add_assoc, add_add_cancel_right]

/-- One batch, with votes among `256 k` pairs. -/
theorem one_batch [Finite S] {k : ℕ} (hk : 1 ≤ k) (hP : Fintype.card P ≤ 2 ^ k) (hW : Fintype.card W ≤ 2 ^ k)
    (τ : Y → P → F2) (s : S → P → F2) (γ : S → W → F2) :
    ∃ extra, extra * 2 ^ k ≤ Fintype.card (Position P (32 * (k * 8))) * 2 ^ Fintype.card P ∧
      EncodedBy (shifts (Position P (32 * (k * 8))) τ s γ)
        (lookupsOf (32 * (k * 8) + 1) (sumsOf (2 ^ k) (Set.range fun l y => τ y l)))
        (Fintype.card (Position P (32 * (k * 8))) * Nat.card S + extra) (2 ^ (k * 3 + 12)) (2 ^ (k * 3 + 12)) := by
  have nearly := nearlyLocal_shiftMatrix (k * 8) s γ
  have hJ : Fintype.card (Position P (32 * (k * 8))) = 2 ^ ((Fintype.card P + 1) * (32 * (k * 8))) := by
    rw [pow_mul 2, pow_succ]; simp
  have hM : Fintype.card (W × Position P (32 * (k * 8)) × (P → F2)) =
      2 ^ Fintype.card P * Fintype.card W * Fintype.card (Position P (32 * (k * 8))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := P), ZMod.card]; ring
  rw [Fintype.card_prod, Fintype.card_fun (α := P), ZMod.card] at nearly
  have results := Nat.card_prod (Position P (32 * (k * 8))) S
  rw [Nat.card_eq_fintype_card (α := Position P _)] at results
  have hP' := hP
  generalize Fintype.card (Position P (32 * (k * 8))) = J at nearly hJ hM results ⊢
  generalize Fintype.card P = p at nearly hJ hM hP' ⊢
  have junk := Nat.div_mul_le_self (4 * J) (2 ^ (k * 8))
  generalize 4 * J / 2 ^ (k * 8) = n at nearly junk
  have hkT : k < 2 ^ k := Nat.lt_two_pow_self
  have votes : 16 * (2 ^ k) ^ 3 ≤ 2 ^ (k * 8) := by
    rw [← pow_mul, show 16 = 2 ^ 4 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have narrow : 4 * (2 ^ k) ^ 3 * n ≤ J := by linarith [Nat.mul_le_mul_left n votes]
  have long : 16 * (2 ^ k) ^ 3 ≤ J :=
    votes.trans (hJ ▸ Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega))
  have columns : 2 ^ p * Fintype.card W * J ≤ 2 ^ (514 * (2 ^ k) ^ 2) :=
    calc _ ≤ 2 ^ p * 2 ^ k * J := by gcongr
      _ = 2 ^ (p + k + (p + 1) * (32 * (k * 8))) := by rw [hJ, pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul hP' hkT.le])
  have encoded := nearly.encodedBy (τ := τ) exists_tables
    ((Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left n (by positivity)).trans narrow)).trans columns)
    (hM.trans_le columns) hP
  rw [pow_add, pow_mul 2 k 3]
  generalize 2 ^ k = T at *
  have hT : 1 ≤ T := by omega
  have square : T ≤ T ^ 2 := Nat.le_self_pow two_ne_zero T
  have cube : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT (by omega)
  have depth := Nat.mul_le_mul_left (T ^ 2) hP'
  refine ⟨T + 2 ^ p * Fintype.card W * n * (p + 1), ?_, encoded.mono (by omega) (by linarith) (by linarith)⟩
  calc (T + 2 ^ p * Fintype.card W * n * (p + 1)) * T ≤ (2 ^ p * T + 2 ^ p * T * n * (T + T)) * T := by
        gcongr; exact Nat.le_mul_of_pos_left T (Nat.two_pow_pos p)
    _ = (T ^ 2 + 2 * T ^ 3 * n) * 2 ^ p := by ring
    _ ≤ J * 2 ^ p := Nat.mul_le_mul_right _ (by linarith)

end Fourier

open Fourier in
/-- **Lemma 9.3.** A long batch of shift calls on `2 ^ k` address bits has an encoding by lookups of arity `O(k)`.
Beyond one lookup for each result, it takes a fraction `1 / 2 ^ k` of a table for each call. -/
theorem shifts_from_lookups : ∃ C : ℕ, ∀ k ≥ 1, ∀ (Y J P S W : Type) [Finite J] [Finite P] [Finite S] [Fintype W]
    (τ : Y → P → F2) (s : S → P → F2) (γ : S → W → F2), Nat.card P ≤ 2 ^ k → Fintype.card W ≤ 2 ^ k →
    Nat.card J = 2 ^ 2 ^ (C * k) → ∃ n : ℕ, (n : ℝ) ≤ Nat.card J * (Nat.card S + 2 ^ Nat.card P / 2 ^ k) ∧
      EncodedBy (shifts J τ s γ) (lookupsOf (C * k) (sumsOf (2 ^ k) (Set.range fun l y => τ y l))) n
        (2 ^ (C * k)) (2 ^ (C * k)) := by
  refine ⟨257, fun k hk Y J P S W _ _ _ _ τ s γ hP hW hJ => ?_⟩
  have := Fintype.ofFinite P
  have := Classical.decEq P
  rw [Nat.card_eq_fintype_card (α := P)] at hP ⊢
  obtain ⟨extra, hextra, batch⟩ := one_batch hk hP hW τ s γ
  obtain ⟨batches, hbatches⟩ : Fintype.card (Position P (32 * (k * 8))) ∣ Nat.card J := by
    simp only [hJ, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin, ← pow_succ, ← pow_mul]
    refine pow_dvd_pow 2 ?_
    have hkT : k < 2 ^ k := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (k + 1) * 2 ^ (k + 8) := Nat.mul_le_mul (by omega) (by rw [pow_add]; omega)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨e⟩ : Nonempty (Fin batches × Position P (32 * (k * 8)) ≃ J) :=
    Finite.card_eq.1 (by rw [hbatches, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, mul_comm])
  refine ⟨_, ?_, (((batch.copies (Fin batches)).rename ((Equiv.prodAssoc _ _ S).symm.trans (e.prodCongr (Equiv.refl S)))
    ?_).of_subset ?_).mono le_rfl (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega))⟩
  · generalize Fintype.card (Position P (32 * (k * 8))) = B at hextra hbatches
    have : (extra : ℝ) ≤ B * (2 ^ Fintype.card P / 2 ^ k) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact_mod_cast hextra
    rw [hbatches, Nat.card_fin]
    push_cast
    linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg batches)]
  · exact fun f ⟨z, hz⟩ b => ⟨fun j => z (e (b, j)), fun y j σ => hz y (e (b, j)) σ⟩
  · exact fun _ ⟨L, hL, ψ, hcard, h⟩ => ⟨L, hL, ψ, by omega, h⟩

end RandomizedEncodings
