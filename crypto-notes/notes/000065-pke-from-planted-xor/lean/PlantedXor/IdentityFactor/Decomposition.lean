import PlantedXor.IdentityFactor.Rounds

/-!
# Every family can be decomposed (Proposition 14.4)

Lemma 13.3 decomposes `U ⊗ I`, but its error may be larger than one copy of `U`. To remove the identity factor, regard `U`
as a block-diagonal matrix with a single block. Each round (`Blocks.fewer`) trades it for a matrix with more and smaller
blocks, and a matrix with very many blocks has room for an identity factor within itself (`Blocks.of_many`).
-/

noncomputable section
namespace PlantedXor
open IdentityFactor

/-- The parameters are powers of one large number `F`. The pad has a coefficient vector of `F ^ 2` digits and uses about
`F ^ 3` digits for the copies. The last matrix needs a coefficient vector of `F ^ 5` digits, and so `2 * F ^ 6` rounds. -/
theorem allDecomposable_of_large {D : ℕ} {α : Type} [Setting D α] {F g r d l : ℕ} (log : 2 * l ≤ 2 ^ r)
    (loss : (r + 2) ^ lossExponent D ≤ F) (cost : shorteningCost D ≤ F) (large : 200 * D ≤ F) (gain : g ≤ F)
    (few : 16 * D * d ≤ l) (side : F ^ 9 ≤ l) (admissible : l ≤ 3 * (D * longest α)) :
    AllDecomposable α d l (F ^ 9) (l - g) := by
  have two : 2 ≤ D := Setting.two_le α
  have grows (k k' : ℕ) (eq : k' = k + 1) : 10 * F ^ k ≤ F ^ k' := by
    rw [eq, pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have powers : 10 * F ≤ F ^ 2 ∧ 10 * F ^ 2 ≤ F ^ 3 ∧ 10 * F ^ 3 ≤ F ^ 4 ∧ 10 * F ^ 4 ≤ F ^ 5 ∧ 10 * F ^ 5 ≤ F ^ 6 ∧
      10 * F ^ 6 ≤ F ^ 7 ∧ 10 * F ^ 7 ≤ F ^ 8 ∧ 10 * F ^ 8 ≤ F ^ 9 :=
    ⟨by simpa only [pow_one] using grows 1 2 rfl, grows _ _ rfl, grows _ _ rfl, grows _ _ rfl, grows _ _ rfl, grows _ _ rfl,
      grows _ _ rfl, grows _ _ rfl⟩
  have room : 8 * D * (d + 10 * F ^ 8) + F ^ 8 ≤ l := by
    nlinarith only [Nat.mul_le_mul_right (F ^ 8) large, Nat.mul_le_mul_right (F ^ 8) two, few, side, Nat.zero_le (F ^ 8)]
  have key {k : ℕ} (le : k ≤ 2 * F ^ 6) : k * F ^ 2 ≤ 2 * F ^ 8 := (Nat.mul_le_mul_right _ le).trans_eq (by ring)
  have handles {m : ℕ} (le : m ≤ l + F ^ 4) : Handles α m := by unfold Handles; omega
  -- With `k` rounds to go there are `q ^ z` blocks of width `q ^ n`.
  have rounds (k : ℕ) : ∀ z n, z + k = 2 * F ^ 6 → z + n = l →
      Blocks α d z (n + (2 * F ^ 3 + 3)) n (k * F ^ 2 + F ^ 5) (l - g) := by
    induction k with
    | zero =>
      rintro z n (rfl : z = 2 * F ^ 6) width
      rw [zero_mul, zero_add]
      have members := Nat.mul_le_mul_left (8 * D) (Nat.le_add_right d (10 * F ^ 8))
      exact Blocks.of_many (g := g + 2 * F ^ 3 + 7) (by omega) (by omega) loss
        ((Nat.mul_le_mul_left F (by omega : _ ≤ F ^ 4)).trans_eq (by ring)) (le_of_eq (by ring)) (by omega) (by omega)
        (handles (by omega))
    | succ k ih =>
      intro z n count width
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have short := key (k := k) (by omega)
      have spare := Nat.mul_le_mul_left (8 * D)
        (by omega : d + z + (2 * F ^ 3 + 3) + (k * F ^ 2 + F ^ 5) ≤ d + 10 * F ^ 8)
      rw [show (k + 1) * F ^ 2 + F ^ 5 = F ^ 2 + (k * F ^ 2 + F ^ 5) by ring]
      have long : shorteningCost D * (g + 2 * F ^ 3 + 3 + 1) ≤ F ^ 5 :=
        (Nat.mul_le_mul cost (by omega : _ ≤ F ^ 4)).trans_eq (by ring)
      exact (ih (z + 1) n (by omega) (by omega)).fewer (by omega) loss (by omega) (le_of_eq (by ring))
        (long.trans (Nat.le_add_left _ _)) (by omega) (by omega) (handles (by omega))
  have short := key le_rfl
  exact Decomposable.mono ((rounds _ 0 l (zero_add _) (zero_add _)).single (Nat.le_add_right l _)) (by omega) le_rfl

/-- **Proposition 14.4.** Every family of `q ^ d` matrices of side `q ^ l` can be decomposed with errors of relative rank
`O(q ^ (-g))`. The number of digits of the coefficient vector is polynomial in `g` and in `r ≥ log l`, and does not depend
on `d`. -/
theorem decomposition (D : ℕ) : ∃ c : ℕ, ∀ g r d l : ℕ, l ≤ 2 ^ r → 16 * D * d ≤ l → (r + g + 2) ^ c ≤ l →
    ∀ (α : Type) [Setting D α], l ≤ 3 * (D * longest α) → AllDecomposable α d l ((r + g + 2) ^ c) (l - g) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * lossExponent D + shorteningCost D + 200 * D + 1 := ⟨_, rfl⟩
  refine ⟨c * 9, fun g r d l log few side α _ admissible => ?_⟩
  rw [pow_mul] at side ⊢
  have constants : c ≤ (r + g + 2) ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  have base : r + g + 2 ≤ (r + g + 2) ^ c := Nat.le_self_pow (by omega) _
  refine allDecomposable_of_large (r := r + 1) (by omega) ?_ (by omega) (by omega) (by omega) few side admissible
  have square : r + 1 + 2 ≤ (r + g + 2) ^ 2 := by rw [add_sq]; omega
  calc (r + 1 + 2) ^ lossExponent D ≤ ((r + g + 2) ^ 2) ^ lossExponent D := by gcongr
    _ ≤ (r + g + 2) ^ c := by rw [← pow_mul]; gcongr <;> omega

end PlantedXor
