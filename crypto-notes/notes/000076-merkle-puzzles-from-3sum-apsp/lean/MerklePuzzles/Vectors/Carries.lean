import Mathlib

/-!
# Digits and carries (Lemma 8.8)

Once the carries of an addition are guessed, it can be checked digit by digit, and each digit can be checked modulo a
small prime. This turns a question about sums of integers into a few questions about sums of vectors.
-/

namespace MerklePuzzles
open Finset

variable {C : Type} [Fintype C] {K B d q : ℕ}

/-- The digit at the position `i` of the number `w` in base `B`. -/
def digit (B w i : ℕ) : ℕ := w / B ^ i % B

/-- The carry into the position `i`, according to the guess `c`. Nothing is carried into the first position or out of
the last. -/
def carry (c : Fin d → Fin K) (i : ℕ) : ℕ := if h : 0 < i ∧ i < d then (c ⟨i, h.2⟩).val else 0

/-- If an addition is right in its low `i` digits, then it is right in one more exactly if the next column adds up. -/
private theorem next_column (pos : 0 < B) {w : C → ℕ} {t i c c' : ℕ} (low : ∑ l, w l % B ^ i = t % B ^ i + B ^ i * c) :
    ∑ l, w l % B ^ (i + 1) = t % B ^ (i + 1) + B ^ (i + 1) * c' ↔ ∑ l, digit B (w l) i + c = digit B t i + B * c' := by
  rw [← Nat.mul_left_cancel_iff (Nat.pow_pos pos : 0 < B ^ i) (m := _ + c)]
  simp only [Nat.mod_pow_succ, sum_add_distrib, ← mul_sum, low, digit]
  rw [pow_succ]
  constructor <;> intro h <;> linarith

/-- **Lemma 8.8.** `K` numbers add up to `t` exactly if, for some carries, every column adds up modulo `q`. -/
theorem sum_eq_iff_exists_carries (card : Fintype.card C = K) (terms : 0 < K) (pos : 0 < B) (large : K * B ≤ q)
    {w : C → ℕ} {t : ℕ} (hw : ∀ l, w l < B ^ d) (ht : t < B ^ d) :
    ∑ l, w l = t ↔ ∃ c : Fin d → Fin K, ∀ i : Fin d,
      ((∑ l, digit B (w l) i + carry c i : ℕ) : ZMod q) = (digit B t i + B * carry c (i + 1) : ℕ) := by
  have below {m : ℕ} (v : C → ℕ) (lt : ∀ l, v l < m) : ∑ l, v l + K ≤ K * m := by
    simpa [sum_add_distrib, card] using sum_le_sum (s := univ) fun l _ => show v l + 1 ≤ m from lt l
  have whole : ∑ l, w l % B ^ d = ∑ l, w l := sum_congr rfl fun l _ => Nat.mod_eq_of_lt (hw l)
  constructor
  · rintro rfl
    let c (i : Fin d) : Fin K := ⟨(∑ l, w l % B ^ i.val) / B ^ i.val, (Nat.div_lt_iff_lt_mul (Nat.pow_pos pos)).2 <| by
      have := below (fun l => w l % B ^ i.val) fun _ => Nat.mod_lt _ (Nat.pow_pos pos)
      omega⟩
    have low (i : ℕ) (le : i ≤ d) : ∑ l, w l % B ^ i = (∑ l, w l) % B ^ i + B ^ i * carry c i := by
      unfold carry
      split_ifs with inside
      · rw [sum_nat_mod]; exact (Nat.mod_add_div ..).symm
      · obtain rfl | rfl : i = 0 ∨ i = d := by omega
        · simp [Nat.mod_one]
        · rw [whole, Nat.mod_eq_of_lt ht]; rfl
    exact ⟨c, fun i => congrArg Nat.cast ((next_column pos (low i i.2.le)).1 (low _ i.2))⟩
  · rintro ⟨c, columns⟩
    have small (i : ℕ) : carry c i < K := by unfold carry; split_ifs; exacts [Fin.is_lt _, terms]
    have low (i : ℕ) (le : i ≤ d) : ∑ l, w l % B ^ i = t % B ^ i + B ^ i * carry c i := by
      induction i with
      | zero => simp [Nat.mod_one, carry]
      | succ i ih =>
        have left := below (fun l => digit B (w l) i) fun _ => Nat.mod_lt _ pos
        have right : digit B t i < B := Nat.mod_lt _ pos
        have column := congrArg ZMod.val (columns ⟨i, le⟩)
        dsimp only at column
        rw [ZMod.val_cast_of_lt (by have := small i; omega),
          ZMod.val_cast_of_lt (by have := small (i + 1); nlinarith)] at column
        exact (next_column pos (ih (by omega))).2 column
    simpa [whole, Nat.mod_eq_of_lt ht, carry] using low d le_rfl

end MerklePuzzles
