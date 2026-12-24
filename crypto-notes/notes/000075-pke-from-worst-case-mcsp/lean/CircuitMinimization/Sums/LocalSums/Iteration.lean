import CircuitMinimization.Sums.LocalSums.StageSize

/-! # Any number of stages -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

/-- Suppose that stage r has blocks that reduce cap r bits to cap (r + 1) positions, with cells of a r bits and at most 2 e sums. After k
stages the decoder reads everything that is left. -/
theorem stages : ∃ c, ∀ (C : Cipher) {e y : ℕ}, 0 < e → 2 * e ≤ y → C.t ≤ y → ∀ (k : ℕ) (cap a : ℕ → ℕ),
    (∀ r < k, ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      ∃ B : Kdm.Block C.lam D C.S C.ε, B.Small (cap (r + 1)) (2 ^ a r) e y) →
    (∀ r ≤ k, cap r ≤ y) → (2 * e) ^ k * cap k ≤ y → 2 ^ (∑ r ∈ range k, a r) ≤ y →
    ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap 0 →
      Nonempty (LocalSum C D ((8 * e + 1) ^ k * y ^ c) ((2 * e) ^ k * cap k) (∑ r ∈ range k, a r) (C.lam + 1)) := by
  obtain ⟨c, stage⟩ := stage
  refine ⟨4 * c + 3, fun C e y pos he ht k => ?_⟩
  have hlam := C.lam_le.trans ht
  have large := C.long_keys.trans hlam
  have up {i : ℕ} (h : i ≤ 4 * c + 3) : y ^ i ≤ y ^ (4 * c + 3) := Nat.pow_le_pow_right (by omega) h
  induction k with
  | zero =>
    intro cap a _ small _ _ D _ _ few
    have hD := few.trans (small 0 le_rfl)
    have cheap : Fintype.card D * C.lam + C.lam ≤ y ^ 3 := by monomial_bound large
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact ⟨(LocalSum.readAll C D).loosen (cheap.trans (up (by omega))) few (Nat.zero_le _) (Nat.le_succ _)⟩
  | succ k ih =>
    intro cap a blocks small tables addresses D _ _ few
    rw [sum_range_succ'] at addresses ⊢
    have fewer : (2 * e) ^ k * cap (k + 1) ≤ y :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) k.le_succ)).trans tables
    have positions := small 1 (by omega)
    have room : y + 1 ≤ y ^ 4 := by monomial_bound large
    obtain ⟨B, hB⟩ := blocks 0 k.succ_pos D few
    obtain ⟨H⟩ := Shares.of_block B hB positions ((Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)).trans addresses) ht
    obtain ⟨S⟩ := ih (fun r => cap (r + 1)) (fun r => a (r + 1)) (fun r hr => blocks (r + 1) (by omega))
      (fun r hr => small (r + 1) (by omega)) fewer ((Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)).trans addresses)
      H.Θ H.few_positions
    obtain ⟨T⟩ := stage H S (by omega) (positions.trans (by omega)) (by omega) (fewer.trans (by omega)) (addresses.trans (by omega))
    refine ⟨T.loosen ?_ (le_of_eq (by ring)) le_rfl le_rfl⟩
    have added : (y ^ 4) ^ c ≤ (8 * e + 1) ^ k * y ^ (4 * c + 3) :=
      ((pow_mul ..).ge.trans (up (by omega))).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    exact (Nat.add_le_add_left added _).trans (le_of_eq (by generalize y ^ (4 * c + 3) = Y; rw [pow_succ]; generalize (8 * e + 1) ^ k = Z; ring))

end CircuitMinimization.Sums
