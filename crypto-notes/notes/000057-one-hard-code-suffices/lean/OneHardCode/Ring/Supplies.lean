import OneHardCode.Ring.Cipher
import OneHardCode.Ring.Numbers
import OneHardCode.Garbling.Hint

/-!
# The two ciphers of Step 2, for all large sizes

One encrypts sparse vectors under a short key, and comes from the given code. The other hides the labels that the input of a
garbling selects, and comes from MinRank. They stand for the paper's conditions (Short-key) and (Hint-PRG).
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Filter Fintype

/-- A short key encrypts feasibly many sparse vectors, and a cheap program of feasible size decrypts them. -/
def SparseCiphers : Prop :=
  ∀ C, ∃ C' ≥ C, Negligibly fun s ε => ∀ (Name D : Type) [Fintype Name] [Fintype D] [Nonempty D] (u : ℕ),
    card Name ≤ 2 ^ (C * s) → card D ≤ 2 ^ (C * s) → u ≤ 2 ^ cost C s →
      SparseCipher Name D (Fin (segments s * s)) u (C' * s) (cost C' s) ε

theorem sparseCiphers (codes : LongCodes) (keys : ShortKeys) : SparseCiphers := fun C => by
  obtain ⟨C₁, codes⟩ := codes (C + 2)
  obtain ⟨C₂, keys⟩ := keys
  obtain ⟨B, hB⟩ := exists_gt (C + C₁ + C₂)
  refine ⟨7 * B, by omega, reduce keys codes (.const 1) ?_⟩
  filter_upwards [eventually_large B] with s large ε δ δ' le le' ⟨P, decrypt, formula, hides⟩ code Name D _ _ _ u names hD hu
  have sublinear := large.sublinear
  have hundred := large.hundred
  have address := large.address.trans large.few_le
  replace hu : u ≤ 2 ^ cost B s := Exponent.mono hu cost_le
  have below {A} (lt : A < B) : 2 ^ (A * s) < 2 ^ (B * s) :=
    Nat.pow_lt_pow_right one_lt_two (Nat.mul_lt_mul_of_pos_right lt (by omega))
  have checks : card Name * (u * (B * s)) ≤ 2 ^ ((C + 2) * s) := by count_bits
  have message : few s * (B * s) ≤ few s ^ 2 := (Nat.mul_le_mul_left _ large.address).trans (sq _).ge
  have formulas : few s ^ C₂ ≤ 2 ^ cost B s := Exponent.mono (Exponent.pow (a := fewBits s) le_rfl)
    (Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_right B (by positivity))))
  exact (sparseCipher ⟨P, decrypt, formula, hides.mono le⟩ (Hides.mono code le') (below (by omega))
    (hD.trans_lt (below (by omega))) checks message (large.key.trans large.few_le) formulas large.few_le hu address hundred
    large.cheap).mono (mul_assoc _ _ _).ge (mul_cost_le 7) (by linarith)

/-- An input of `2 ^ O(hintBits s)` bits selects and hides short keys. -/
def SelectedLabels : Prop :=
  Negligibly fun s ε => ∃ (K : Type) (_ : Fintype K), Nonempty K ∧ card K ≤ 2 ^ (4 * hintBits s) ∧
    ∀ c δ, 40 * hintBits s ≤ c → ε ≤ δ → HidesSelectedLabels K (segments s * s) c δ

/-- The instance of MinRank has the size `2 ^ O(N)` for `N = hintBits s`, far below `2 ^ s`. This is where Step 2 needs its
hardness to be slightly beyond every polynomial. -/
theorem selectedLabels (minRank : MinRankIsHard) : SelectedLabels := by
  obtain ⟨e, pos, hard⟩ := minRank
  have small := negligible_hint pos
  refine ⟨fun s => 8 * √(beyondPolynomial e (hintBits s)), by negligible, ?_⟩
  filter_upwards [tendsto_hintBits.eventually (hard 40), hintBits_fit] with s hard ⟨large, key, _⟩
  generalize hintBits s = N at *
  generalize segments s * s = k at *
  -- The noise has the rank `2 ^ (3 N)`. There are twice as many public matrices, and one more row than that.
  obtain ⟨r, _, size⟩ : ∃ (r : Type) (_ : Fintype r), card r = 2 ^ (3 * N) := ⟨Fin _, inferInstance, card_fin _⟩
  have rank := size.le
  have one : 0 < card r := size ▸ Nat.two_pow_pos _
  have : Nonempty r := card_pos_iff.1 one
  have half : card (r ⊕ r) ≤ 2 ^ (3 * N + 1) := by rw [card_sum, size, pow_succ]; omega
  have rows : card (Option (r ⊕ r)) ≤ 3 * card r := by simp only [card_option, card_sum]; omega
  have margin : 2 ^ N * 3 ≤ card r := by rw [size]; count_bits
  have margin' : 2 ^ N * 24 * k ≤ card r := by rw [size]; count_bits
  have planted : SupportLearning (Option (r ⊕ r)) (((r ⊕ r) ⊕ r ⊕ r) × Fin k ⊕ ((r ⊕ r) ⊕ r ⊕ r) × Fin k) (r ⊕ r) r Unit
      (beyondPolynomial e N) := by
    refine hard _ _ _ _ _ (rows.trans (by count_bits)) ?_ (by count_bits) (by simpa using Nat.one_le_two_pow) (by omega) ?_ ?_ ?_
    · simp only [card_sum, card_prod, card_fin]; count_bits
    · simp only [card_option, card_sum]; omega
    · rw [card_unit, card_sum]
      linarith [Nat.mul_le_mul_left (2 ^ N) rows, Nat.mul_le_mul_right (card r) margin, Nat.zero_le (card r * card r)]
    · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rows)).trans ?_
      simp only [card_sum, card_prod, card_fin]
      linarith [Nat.mul_le_mul_right (card r * card r) margin', Nat.zero_le (card r * card r * card r)]
  obtain ⟨keys, near⟩ := quadratic_near (columns_near planted)
  exact ⟨(r ⊕ r) ⊕ r ⊕ r, inferInstance, inferInstance, by rw [card_sum, ← two_mul]; count_bits,
    fun c δ hc le => hidesSelectedLabels (near.mono le) half (by omega)⟩

end OneHardCode.Planting
