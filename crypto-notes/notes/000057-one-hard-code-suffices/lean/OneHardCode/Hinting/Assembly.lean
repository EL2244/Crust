import OneHardCode.Hinting.Parity
import OneHardCode.Hinting.HiddenBit
import OneHardCode.Hinting.Supply
import Shared.Algebra.Fields.Defs
import Shared.LinearAlgebra.GrowthTactic

/-!
# Hinting circuits from any exponentially hard code

This is the paper's Proposition 13.1, with other constants. Whether a string is an output of the generator is a parity of solutions
(`hard_parity`). This parity can be made a bit of a hidden key (`reveals_parity`), which is then hard to find (`planted`).
Threshold sharing gives it all its labels (`oneWayHints`), and Goldreich and Levin's theorem hides a bit (`hintingCircuit`).

The folder follows the order of the paper.
* `Tree`, `Cipher` and `Supply` make a generator and ciphers from the code, and `Schemes` defines ciphertexts with a hidden key.
* The *first tool* sends one of two messages, chosen by a value of a polynomial that nobody computes (`Splitting`, `Seal`,
  `PublicIndex`, `HiddenIndex`).
* The *second tool* encrypts under a claim about a long sum of such values (`Grid`, `Family`, `SumOfBits`).
* `Revealing`, `Nesting` and `Parity` repeat this block by block.
* `Isolation`, `OneWay`, `Threshold` and `HiddenBit` finish.

What is left for this file is to choose the numbers. The sum runs over `t ^ 8 + 1` blocks of `t ^ 4` bits, which is room for a key.
A grid has `t ^ 4` rows, each a Reed–Solomon codeword of dimension `t ^ 4`. So the grid has `t ^ 12` bits, enough to hash to a key,
while a row or a column has only `t ^ 8`. All sizes are `2 ^ O(t ^ 10)`, far below the hardness `2 ^ t ^ 11`.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype Filter

variable {𝒦 : Type} [Fintype 𝒦] {t q v m n C : ℕ} {ε : ℝ}

theorem exists_field (pos : 0 < n) : ∃ (𝔽 : Type) (_ : Field 𝔽) (_ : Fintype 𝔽) (_ : Algebra F2 𝔽), dim 𝔽 = n :=
  ⟨GaloisField 2 n, inferInstance, inferInstance, inferInstance, GaloisField.finrank 2 pos.ne'⟩

/-- Two polynomials of degree below `k` agree in at most `k` places. -/
theorem reedSolomon (J : Type) [Field J] [Fintype J] [DecidableEq J] {k : ℕ} (large : k ≤ card J) :
    Nonempty (RowCode (Fin k → J) J k) := by
  let word (f : Fin k → J) (j : J) := ((Polynomial.degreeLTEquiv J k).symm f).1.eval j
  have determined (f g) (S : Finset J) (many : k ≤ S.card) (agree : ∀ j ∈ S, word f j = word g j) : f = g :=
    (Polynomial.degreeLTEquiv J k).symm.injective (Subtype.ext (Polynomial.eq_of_degrees_lt_of_eval_finset_eq S
      (Polynomial.mem_degreeLT.1 (Polynomial.degreeLT_mono many (Subtype.prop _)))
      (Polynomial.mem_degreeLT.1 (Polynomial.degreeLT_mono many (Subtype.prop _))) agree))
  exact ⟨word, fun f g same => determined f g .univ large fun j _ => congrFun same j,
    fun f g ne => le_of_not_ge fun many => ne (determined f g _ many (by simp))⟩

/-- The levels of size between `2 ^ q`, which bounds the polynomials in `t`, and `2 ^ t ^ 9`. -/
structure Levels (t q v m : ℕ) : Prop where
  /-- The first tool has size `v`. Its field, its degree and its number of variables are `2 ^ (8q)`. -/
  lock : (2 ^ (q * 8) * 2 ^ (q * 8)) ^ (12 * (q * 8)) = v
  /-- A ciphertext of low degree has at most `m` monomials. -/
  cipher : (2 ^ q) ^ q ≤ m
  /-- So has a message of the second tool. -/
  monomials : ((2 ^ t ^ 8) ^ 4) ^ (q + 2 + 1) ≤ m
  family : m ^ 10 ≤ 2 ^ t ^ 9
  /-- Each block of the sum multiplies the size by a power of `v`. -/
  steps : (v ^ 6) ^ (8 * t ^ 8 + 7) ≤ 2 ^ t ^ 9
  order : 2 ^ q ≤ 2 ^ (q * 8) ∧ 2 ^ (q * 8) ≤ 2 ^ (q * 8) * 2 ^ (q * 8) ∧ 2 ^ (q * 8) * 2 ^ (q * 8) ≤ v ∧ v ≤ v ^ 6 ∧
    v ^ 6 ≤ 2 ^ t ^ 4 ∧ 2 ^ t ^ 4 ≤ 2 ^ t ^ 8 ∧ 2 ^ t ^ 8 ≤ m ∧ m ≤ 2 ^ t ^ 9

theorem exists_levels (pos : 0 < q) (small : 10 ^ 6 * q ^ 2 ≤ t) : ∃ v m, Levels t q v m := by
  have square : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have fourth : t ≤ t ^ 4 := Nat.le_self_pow (by decide) t
  have eighth : t ^ 4 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have first := Nat.le_mul_of_pos_right (t ^ 8) pos
  have second := Nat.mul_le_mul_left (t ^ 8) square
  have third := Nat.mul_le_mul_left (t ^ 8) small
  refine ⟨2 ^ (1536 * q ^ 2), 2 ^ (16 * q * t ^ 8), by rw [← pow_add, ← pow_mul]; congr 1; ring, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← pow_add, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] <;> and_intros <;> linarith

/-- The number of bits in a point of the polynomial. -/
theorem dim_point {𝔽 : Type} [AddCommGroup 𝔽] [Module F2 𝔽] [Finite 𝔽] (bits : dim 𝔽 = n) :
    dim (Fin (2 ^ n) → 𝔽) ≤ 2 ^ n * 2 ^ n := by
  rw [dim_fun, card_fin, bits]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

namespace Supply
variable (h : Supply 𝒦 t q ε)
include h

theorem rare : (1 / 2) ^ card 𝒦 ≤ ε := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.nonempty)).trans h.tools.rare

theorem two_le : 2 ≤ t := by
  have := h.keys
  have := h.nonempty
  by_contra lt
  have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 12
  omega

/-- A grid of `t ^ 12` bits hashes to a key, so the messages of the second tool exist. -/
theorem sumFamily {Row J : Type} [AddCommGroup Row] [Module F2 Row] [Fintype Row] [Fintype J] [DecidableEq J] [Nonempty J] {k : ℕ}
    (code : RowCode Row J k) (pos : 0 < k) (grid : dim (Fin k → Row) = t ^ 12) (size : 2 ^ q ≤ n) (monomials : (2 ^ q) ^ q ≤ n) :
    ∃ δ, ε ≤ δ ∧ δ ≤ (n ^ 10 : ℕ) * ε ∧
      Nonempty (SumFamily Row J _ (Fin (dim (Fin k → Row)) → 𝒦 → F2) (code.read (d := q + 2 + 1)) δ) := by
  have two := h.two_le
  have keys := h.keys
  have nonempty := h.nonempty
  have hε := h.tools.nonneg
  have table : dim (AffineTable (Fin k → Row) (Fin (dim (Fin k → Row)) → 𝒦 → F2)) ≤ t ^ 40 := by
    have : card 𝒦 ≤ t ^ 12 := by omega
    rw [dim_prod, dim_fun (X := Fin _ → 𝒦 → F2), dim_fun (X := 𝒦 → F2), dim_fun (X := F2), dim_F2, card_fin, grid, mul_one]
    exact (show _ ≤ t ^ 12 * t ^ 12 + t ^ 12 * (t ^ 12 * t ^ 12) by gcongr).trans (by powers two)
  obtain ⟨C⟩ := (h.generator _ ((card_fin _).trans_le table)).polyCipher
  refine ⟨_, ?_, ?_, code.sumFamily (δ := ε) pos C ((half_le_self (Real.sqrt_nonneg _)).trans (le_trans ?_ h.rare))⟩
  · linarith [(C.hides 0).nonneg]
  · have short : card 𝒦 + 1 ≤ 2 ^ q :=
      le_trans (by omega) ((Nat.pow_le_pow_right (by omega) (by decide : 12 ≤ 40)).trans h.logarithm)
    have := (Nat.pow_le_pow_left short q).trans monomials
    replace table := (table.trans h.logarithm).trans size
    generalize dim (AffineTable (Fin k → Row) (Fin (dim (Fin k → Row)) → 𝒦 → F2)) = m at table ⊢
    have : card 𝒦 ≤ n := by omega
    have two : 2 ≤ n := by omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2
      (show 4 * ((card 𝒦 + 1) ^ q * (2 ^ q + (card 𝒦 + m)) + 1) + 1 ≤ n ^ 10 by powers two)) hε)
    push_cast
    linarith
  · refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [card_eq_two_pow_dim, card_eq_two_pow_dim (Fin k → Row), grid, ← pow_mul, one_div_pow, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by simp; omega)

variable (levels : Levels t q v m) (large : 2 ^ t ^ 9 ≤ n) (L : Type) [AddCommGroup L] [Module F2 L] [Finite L] (hL : dim L ≤ n)
include levels large hL

/-- **One block.** A sum of `2 ^ t ^ 4` values of a polynomial costs only `v ^ 6` queries. -/
theorem sumsAreCheap (𝔽 J : Type) [Field 𝔽] [Fintype 𝔽] [Algebra F2 𝔽] [Field J] [Fintype J] [Algebra F2 J] (bits : dim 𝔽 = q * 8)
    (block : dim J = t ^ 4) :
    SumsAreCheap 𝔽 (Fin (2 ^ (q * 8))) J (Fin (v ^ 6) → 𝒦 → F2) L (2 ^ (q * 8) - 1) (v ^ 6) (n ^ 30) (n * ε) := by
  classical
  have ht := h.two_le
  have indices : card J = 2 ^ t ^ 4 := block ▸ card_eq_two_pow_dim J
  have field : card 𝔽 = 2 ^ (q * 8) := bits ▸ card_eq_two_pow_dim 𝔽
  -- The grid.
  obtain ⟨code⟩ := reedSolomon J (k := t ^ 4) (indices ▸ Nat.lt_two_pow_self.le)
  have grid : dim (Fin (t ^ 4) → Fin (t ^ 4) → J) = t ^ 12 := by simp only [dim_fun, card_fin, block]; ring
  have row : card (Fin (t ^ 4) → J) = 2 ^ t ^ 8 := by rw [card_fun, card_fin, indices, ← pow_mul, ← pow_add]
  have : NeZero t := ⟨by omega⟩
  -- The numbers that occur in the sizes.
  have order := levels.order
  have poly : t ^ 12 + t ^ 4 ≤ 2 ^ q := le_trans (by powers ht) h.logarithm
  have logarithm : q * 8 < 2 ^ (q * 8) := Nat.lt_two_pow_self
  obtain ⟨two, _, _, _, _⟩ : 2 ≤ m ∧ t ^ 4 ≤ m ∧ dim (Fin (t ^ 4) → Fin (t ^ 4) → J) ≤ m ∧ card 𝒦 ≤ m ∧ q + 2 + 1 ≤ m := by
    have := h.keys
    have := h.tools.large
    omega
  have monomials : card (Fin (q + 2 + 1) → Option (Quantity (Fin (t ^ 4) → J) J (t ^ 4))) ≤ m := by
    rw [card_fun, card_fin, card_option, card_sum, card_prod, card_fin, grid, row, indices]
    obtain ⟨base, _, _⟩ : 2 ≤ 2 ^ t ^ 8 ∧ 2 ^ t ^ 4 ≤ 2 ^ t ^ 8 ∧ t ^ 12 ≤ 2 ^ t ^ 8 := by have := h.tools.large; omega
    exact (Nat.pow_le_pow_left (by powers base) _).trans levels.monomials
  have tenth := levels.family.trans large
  have message : dim (Message (Fin (t ^ 4) → J) J (Fin (dim (Fin (t ^ 4) → Fin (t ^ 4) → J)) → 𝒦 → F2) (t ^ 4) (q + 2 + 1)) =
      card (Fin (q + 2 + 1) → Option (Quantity (Fin (t ^ 4) → J) J (t ^ 4))) * (dim (Fin (t ^ 4) → Fin (t ^ 4) → J) * card 𝒦) := by
    rw [dim_fun (X := Fin _ → 𝒦 → F2), dim_fun (X := 𝒦 → F2), dim_fun (X := F2), dim_F2, card_fin, mul_one]
  have queries : t ^ 12 + t ^ 4 * t ^ 4 * (v + 1) + 1 ≤ v ^ 6 := by
    obtain ⟨base, _, _⟩ : 2 ≤ v ∧ t ^ 4 ≤ v ∧ t ^ 12 ≤ v := by have := h.tools.large; omega
    powers base
  -- The two tools.
  obtain ⟨δ, weaker, error, ⟨family⟩⟩ := h.sumFamily (n := m) code (by positivity) grid (by omega) levels.cipher
  have setting : Setting 𝒦 𝔽 (Fin (2 ^ (q * 8))) (2 ^ (q * 8) * 2 ^ (q * 8)) δ :=
    ⟨h.tools.mono (by omega) weaker, by omega, by omega, dim_point bits⟩
  have cheap := setting.sumsAreCheap (V := Fin (v ^ 6) → 𝒦 → F2) (L := L) (n := n) (w := v ^ 6) field.ge family
    (reads := (code.ands_read (n := m) (by omega)).mono (le_trans (by rw [message]; powers two) tenth))
    (hM := le_trans (by rw [message]; powers two) tenth)
    (hV := le_trans (by have : v ^ 6 ≤ m := (by omega); simp only [dim_fun, dim_F2, card_fin]; powers two) tenth)
    (hk := by omega) (rows := by omega) (hL := hL) (hc := by omega) (lock := by rw [levels.lock]; omega) (grid := by omega)
    (width := by rw [levels.lock, grid]; exact queries)
  exact fun P poly e φ => (cheap P poly e φ).mono setting.nonneg le_rfl
    (error.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 tenth) h.tools.nonneg))

/-- **A hidden key of `2 ^ t ^ 9` bits that is hard to find.** -/
theorem planted (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] (hV : dim V ≤ n) :
    Planted V L (2 ^ t ^ 9) (n ^ 31) ((n ^ 80 : ℕ) * (n * ε)) := by
  classical
  have ht := h.two_le
  have keys := h.keys
  have order := levels.order
  have eight := h.tools.large
  obtain ⟨𝔽, _, _, _, bits⟩ := exists_field (n := q * 8) (Nat.pos_of_ne_zero fun e => by simp [show q = 0 by omega] at eight)
  obtain ⟨J, _, _, _, block⟩ := exists_field (n := t ^ 4) (by positivity)
  -- The numbers that occur in the sizes.
  have summed : dim (Fin (t ^ 8 + 1) → J) = t ^ 12 + t ^ 4 := by simp only [dim_fun, card_fin, block]; ring
  have poly : t ^ 12 + t ^ 4 ≤ t ^ 40 := by powers ht
  have := h.logarithm
  have logarithm : q * 8 < 2 ^ (q * 8) := Nat.lt_two_pow_self
  obtain ⟨base, _, _⟩ : 2 ≤ 2 ^ q ∧ card 𝒦 ≤ 2 ^ q ∧ dim (Fin (t ^ 8 + 1) → J) ≤ 2 ^ q := by omega
  obtain ⟨two, _, _, _, _⟩ : 2 ≤ n ∧ card 𝒦 ≤ n ∧ dim (Fin (t ^ 8 + 1) → J) ≤ n ∧ dim 𝔽 ≤ n ∧ 2 ^ (q * 8) - 1 ≤ n := by omega
  have := levels.steps.trans large
  have weaker : ε ≤ n * ε := le_mul_of_one_le_left h.tools.nonneg (Nat.one_le_cast.2 (by omega))
  -- A hard parity is revealed, so the key that holds it is hard to find.
  obtain ⟨In, f, short, formula, hard⟩ :=
    (h.generator (𝒦 ⊕ 𝒦) (by rw [card_sum]; omega)).hard_parity (A := Fin (t ^ 8 + 1) → J) h.rare (by omega)
  have reveals := reveals_parity (V := V × (𝒦 → F2)) (h.tools.mono (by omega) weaker)
    (h.sumsAreCheap levels large L hL 𝔽 J bits block)
    (hV := by simp only [dim_prod, dim_fun, dim_F2]; powers two) (bits := by omega) (point := (dim_point bits).trans (by omega))
    (easy := show _ + 1 ≤ _ by powers two)
    (fits := by rw [dim_prod, card_fin, pow_mul]; exact (Nat.add_le_add_right short _).trans (by powers base))
    (formula := formula.mono (Nat.le_sub_one_of_lt (show _ + 1 ≤ _ by rw [pow_mul]; powers base)))
  exact (reveals.mono (h.tools.nonneg.trans weaker) le_rfl levels.steps (show _ ≤ n ^ 31 by powers two)).planted (hard.mono weaker)
    (by positivity) (h.rare.trans weaker) (show _ ≤ n ^ 80 by powers two)

end Supply

/-- **Hinting circuits exist,** with far more bits of security than the logarithm of their size. -/
theorem exists_hintingCircuits (family : MaskFamily C) : ∀ᶠ q : ℕ in atTop, ∀ k, 0 < k → k ≤ 2 ^ q ^ 40 →
    HintingCircuit (2 ^ (q ^ 36 + 1)) k ((2 ^ (q ^ 36 + 1) * k) ^ 64) (1 / 2 ^ q ^ 43) := by
  obtain ⟨a, stretches⟩ := exists_stretches family
  have small : ∀ᶠ q : ℕ in atTop, 10 ^ 6 * q ^ 2 ≤ q ^ 4 := by growth
  have sizes : ∀ᶠ q : ℕ in atTop, (q ^ 36 + 1 + q ^ 40) * 162 ≤ q ^ 43 + 1 := by growth
  have losses : ∀ᶠ q : ℕ in atTop, (q ^ 43 + 1) * 40 + (q ^ 43 + 1 + q) ≤ q ^ 44 := by growth
  filter_upwards [stretches, small, sizes, losses, eventually_gt_atTop 0]
    with q ⟨_, _, _, _, supply⟩ small sizes losses hq k pos short
  obtain ⟨v, m, levels⟩ := exists_levels hq small
  obtain ⟨𝔽, _, _, _, bits⟩ := exists_field (n := q ^ 36) (by positivity)
  -- All sizes and losses are powers of the number `M k` of bits in the labels, and these are below the hardness.
  have exponent : (q ^ 4) ^ 9 = q ^ 36 := (pow_mul ..).symm
  have inputs : 2 ^ (q ^ 36 + 1) = 2 * 2 ^ q ^ 36 := pow_succ' ..
  have bound : (2 ^ (q ^ 36 + 1) * k) ^ 162 ≤ 2 ^ (q ^ 43 + 1) := (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ short) _).trans <| by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos sizes
  generalize 2 ^ (q ^ 36 + 1) = M at *
  have hM : M ≤ M * k := Nat.le_mul_of_pos_right M pos
  obtain ⟨two, _, _⟩ : 2 ≤ M * k ∧ dim 𝔽 ≤ M * k ∧ 2 ^ (q ^ 4) ^ 9 ≤ M * k := by
    have : q ^ 36 < 2 ^ q ^ 36 := Nat.lt_two_pow_self
    rw [exponent]
    omega
  have affordable : (2 ^ (q ^ 43 + 1)) ^ 40 * (((M * k) ^ 2) ^ 80 * (M * k) ^ 2 * 2 ^ q) ≤ 2 ^ q ^ 44 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans (by powers two) bound))).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos losses
  have planted := supply.planted (n := (M * k) ^ 2) levels (by powers two)
    (Fin M × Fin k → 𝔽) (by simp only [dim_fun, card_prod, card_fin]; powers two)
    (Fin M × Fin k → F2) (by simp only [dim_fun, dim_F2, card_prod, card_fin]; powers two)
  have hints := planted.oneWayHints (size := (M * k) ^ 63) (by rw [exponent, inputs])
    (by rw [exponent, card_eq_two_pow_dim, bits]) (by powers two)
  refine hints.hintingCircuit (le_trans (by powers two) bound) (le_trans (by powers two) bound) (le_trans (by powers two) bound)
    ?_ (by powers two) ?_
  · simp only [← mul_assoc] at affordable ⊢
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast affordable
  · push_cast
    rw [pow_succ (2 : ℝ)]
    exact le_of_eq (by field_simp; ring)

end OneHardCode.Hinting
