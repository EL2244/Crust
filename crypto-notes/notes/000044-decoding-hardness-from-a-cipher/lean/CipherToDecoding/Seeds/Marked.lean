import CipherToDecoding.Reduction.Scales
import CipherToDecoding.Seeds.MarkedText

/-!
# The marked bits as the seed

The parameters of Lemma 15.2, as powers of the scale `s`. The block length is `s ^ a`, the marked intervals have the
length `s ^ ε` and are `s ^ e` apart, and the degrees are `s ^ (e + f)` from the plaintext and `s ^ f` from the
ciphertext. The attack has small dimensions if `e + f < 1`, and it guesses about `s ^ (a - e + ε)` bits.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Fintype Shared

namespace MarkedSeed
variable {y α ξ a e f ε : ℝ}

/-- We take `a` just above `1 / α` and `e + f` just below 1. The product of the two degrees must exceed the degree
`s ^ (a y)` of all the rounds. -/
theorem exists_exponents (above : y / 2 < α) (le : α ≤ y) (hξ : (1 + y - 2 * α) / α < ξ) :
    ∃ a e f ε : ℝ, 1 / α < a ∧ 0 < ε ∧ ε < e ∧ 0 < f ∧ e + f < 1 ∧ a * y < e + f + f ∧ a - e + ε < ξ := by
  have pos : 0 < α := by linarith
  have one_le : 1 ≤ 1 / α * y := by rwa [one_div_mul_eq_div, one_le_div pos]
  have lt_two : 1 / α * y < 2 := by rw [one_div_mul_eq_div, div_lt_iff₀ pos]; linarith
  rw [show (1 + y - 2 * α) / α = 1 / α + 1 / α * y - 2 by field_simp] at hξ
  obtain ⟨ε, ε_pos, room⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 lt_two) (sub_pos.2 hξ)) (5 + y)
  obtain ⟨room, room'⟩ := lt_min_iff.1 room
  have := mul_pos ε_pos (pos.trans_le le)
  refine ⟨1 / α + ε, 2 - (1 / α + ε) * y - 3 * ε, (1 / α + ε) * y - 1 + 2 * ε, ε, ?_, ε_pos, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith

/-- The rounds can be split so that the two degrees are at most `s ^ d` and `2 s ^ f`. -/
theorem eventually_split {d : ℝ} (E : Family y) (y_pos : 0 < y) {S : ℕ → Cipher} (member : ∀ s, ∃ i, S s = E.member i)
    (size : ∀ᶠ s : ℕ in atTop, (S s).n ≤ 3 * (s : ℝ) ^ a) (hd : 0 ≤ d) (hf : 0 ≤ f) (degree : a * y < d + f) :
    ∀ᶠ s : ℕ in atTop, ∃ R : ℕ × ℕ, R.1 + R.2 = (S s).rounds ∧ 2 ^ R.1 ≤ (s : ℝ) ^ d ∧ 2 ^ R.2 ≤ 2 * (s : ℝ) ^ f := by
  obtain ⟨C, C_pos, rounds⟩ := E.exists_degree_bounds
  have large : ∀ᶠ s : ℕ in atTop, C * 3 ^ y * (s : ℝ) ^ (a * y) ≤ (s : ℝ) ^ (d + f) := by growth
  filter_upwards [size, large, eventually_ge_atTop 1] with s size large one
  have one : (1 : ℝ) ≤ s := by exact_mod_cast one
  obtain ⟨i, hi⟩ := member s
  obtain ⟨R₁, R₂, split⟩ := exists_split (S s).rounds (Real.one_le_rpow one hd) (Real.one_le_rpow one hf) <| calc
    _ ≤ C * ((S s).n : ℝ) ^ y := hi ▸ (rounds i).1
    _ ≤ C * (3 * (s : ℝ) ^ a) ^ y :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) size y_pos.le) C_pos.le
    _ ≤ _ := by
      rwa [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity), ← mul_assoc,
        ← Real.rpow_add (by linarith)]
  exact ⟨(R₁, R₂), split⟩

/-- There are few features on the ciphertext side. -/
theorem small_windows {n d : ℕ → ℕ} (poly : PolyBounded n) (degree : ∀ᶠ s : ℕ in atTop, d s ≤ 2 * (s : ℝ) ^ f)
    (ε_pos : 0 < ε) (ε_lt : ε < e) (sum : e + f < 1) :
    Small fun s => (n s * 2 ^ (⌊(s : ℝ) ^ e⌋₊ + 1 + 2 * ⌊(s : ℝ) ^ ε⌋₊)) ^ d s := by
  have e_pos := ε_pos.trans ε_lt
  simp only [mul_pow, ← pow_mul]
  refine .mul (.poly_pow poly (by linarith) degree) (.poly_pow (.const 2) (C := 4) sum ?_)
  have narrow : ∀ᶠ s : ℕ in atTop, (⌊(s : ℝ) ^ e⌋₊ + 1 + 2 * ⌊(s : ℝ) ^ ε⌋₊ : ℕ) ≤ 2 * (s : ℝ) ^ e := by growth
  filter_upwards [degree, narrow, eventually_gt_atTop 0] with s degree narrow pos
  rw [Nat.cast_mul, Real.rpow_add (by exact_mod_cast pos)]
  exact (mul_le_mul narrow degree (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-- **Equation (3.1):** there are few marked bits. -/
theorem eventually_card_marked_le {n : ℕ → ℕ} (size : ∀ᶠ s : ℕ in atTop, n s ≤ 3 * (s : ℝ) ^ a) (e_lt : e < a)
    (short : a - e + ε < ξ) :
    ∀ᶠ s : ℕ in atTop, card (Marked (n s) (⌊(s : ℝ) ^ e⌋₊ + 1) ⌊(s : ℝ) ^ ε⌋₊) ≤ (s : ℝ) ^ ξ := by
  have large : ∀ᶠ s : ℕ in atTop, (3 * (s : ℝ) ^ a / (s : ℝ) ^ e + 1) * (2 * (s : ℝ) ^ ε) ≤ (s : ℝ) ^ ξ := by growth
  filter_upwards [size, large, eventually_gt_atTop 0] with s size large pos
  have pos : (0 : ℝ) < s := by exact_mod_cast pos
  have intervals : ((n s / (⌊(s : ℝ) ^ e⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * (s : ℝ) ^ a / (s : ℝ) ^ e :=
    Nat.cast_div_le.trans (div_le_div₀ (by positivity) size (by positivity)
      (by exact_mod_cast (Nat.lt_floor_add_one ((s : ℝ) ^ e)).le))
  have length := Nat.floor_le (Real.rpow_nonneg pos.le ε)
  simp only [card_prod, card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact le_trans (by gcongr) large

end MarkedSeed

open MarkedSeed in
/-- **Lemma 15.2,** for `α' = β`. If the cipher is pseudorandom at the cost `2 ^ n ^ α`, then (Seed) holds for every
exponent `ξ` above `(1 + y - 2 α) / α`. -/
theorem Family.seed_of_marked_bits {y α ξ : ℝ} (E : Family y) (h : E.PseudorandomOnDense α) (above : y / 2 < α)
    (le : α ≤ y) (lt : α < 1) (hξ : (1 + y - 2 * α) / α < ξ) (I : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Nonempty (I s)]
    (poly : PolyBounded fun s => card (I s)) : Nonempty (Seed ξ I) := by
  have pos : 0 < α := by linarith
  obtain ⟨a, e, f, ε, ha, ε_pos, ε_lt, f_pos, sum, degree, short⟩ := exists_exponents above le hξ
  have e_lt : e < a := by linarith [(one_lt_div pos).2 lt]
  obtain ⟨S, member, size⟩ := E.secure h pos lt ha
  have upper := size.mono fun _ h => h.2
  obtain ⟨R, splits⟩ := (eventually_split E (pos.trans_le le) member upper (by linarith) f_pos.le degree).choice
  refine S.seed_of_marked_bits I (R₁ := fun s => (R s).1) (R₂ := fun s => (R s).2) (g := fun s => ⌊(s : ℝ) ^ e⌋₊ + 1)
    (ℓ := fun s => ⌊(s : ℝ) ^ ε⌋₊) (.of_poly poly) (splits.mono fun _ h => h.1) (fun _ => Nat.succ_pos _)
    (.poly_pow (S.poly.add (.const 1)) (C := 1) sum (splits.mono fun _ h => by simpa using h.2.1))
    (small_windows S.poly (splits.mono fun _ h => by simpa using h.2.2) ε_pos ε_lt sum) ?_ ?_
    (eventually_card_marked_le upper e_lt short)
  · -- a marked interval fits into the block
    have := ε_lt.trans e_lt
    have large : ∀ᶠ s : ℕ in atTop, (2 * ⌊(s : ℝ) ^ ε⌋₊ : ℕ) ≤ (s : ℝ) ^ a := by growth
    filter_upwards [size, large] with s size large using Nat.cast_le.1 (large.trans size.1)
  · -- it is long enough that all of polynomially many ciphertexts are probably separated
    obtain ⟨c, bound⟩ := polyBounded_iff_eventually.1 (((PolyBounded.const 8).mul poly).mul
      ((S.poly.div (g := fun s => ⌊(s : ℝ) ^ e⌋₊ + 1)).add (.const 1)))
    have large : ∀ᶠ s : ℕ in atTop, s ^ c ≤ 2 ^ ⌊(s : ℝ) ^ ε⌋₊ := by growth
    filter_upwards [bound, large] with s bound large using bound.trans large

end CipherToDecoding
