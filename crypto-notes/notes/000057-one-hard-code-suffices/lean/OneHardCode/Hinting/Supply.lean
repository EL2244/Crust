import OneHardCode.Hinting.Cipher
import OneHardCode.Hinting.Powers
import Shared.LinearAlgebra.GrowthTactic

/-!
# What the code supplies

The sizes are powers of a number `t`, and `q` is a much smaller number that bounds all logarithms. Keys have at most `t ^ 12 / 4`
bits, with `t ^ 11` bits of security. This is where the exponential hardness of the code is used. In the end `t = q ^ 4`, and the
paper's `N` is just below `t ^ 10`. These choices take the place of Section 12.1.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype Filter

variable {𝒦 : Type} [Fintype 𝒦] {w b R c c' t q C : ℕ} {ε ε' : ℝ}

theorem Tools.mono (h : Tools 𝒦 c ε) (larger : c ≤ c') (le : ε ≤ ε') : Tools 𝒦 c' ε' :=
  ⟨h.large.trans larger, h.copies.trans larger, h.rare.trans le, fun V _ _ _ z hV pos =>
    (h.cipher V z hV pos).imp fun _ ⟨C⟩ => ⟨C.mono (by gcongr) (by gcongr)⟩⟩

/-- Ciphers for all lengths, and generators of low degree for polynomial lengths. -/
structure Supply (𝒦 : Type) [Fintype 𝒦] (t q : ℕ) (ε : ℝ) : Prop where
  tools : Tools 𝒦 (2 ^ q) ε
  generator : ∀ (ι : Type) [Fintype ι], card ι ≤ t ^ 40 → Generator 𝒦 ι (2 ^ q) (2 ^ q) q ε
  nonempty : 0 < card 𝒦
  keys : 4 * card 𝒦 ≤ t ^ 12
  logarithm : t ^ 40 ≤ 2 ^ q

theorem Stretches.le (h : Stretches w b R c ε) : R ≤ c ∧ w * b ≤ c :=
  ⟨(Nat.le_mul_of_pos_right R h.pos).trans h.rows, (Nat.le_mul_of_pos_left _ (by have := h.two; omega)).trans h.rows⟩

/-- For a longer message, take a higher tree. -/
theorem Stretches.tools (h : Stretches w b R c ε) (rare : (1 / 2) ^ (w * b) ≤ ε) : Tools (Fin w × Fin b) (c ^ 5) (c * ε) := by
  obtain ⟨hR, hκ⟩ := h.le
  have two : 2 ≤ c := h.two.trans hR
  have hε := h.hides.nonneg
  refine ⟨(Nat.pow_le_pow_left two 3).trans (by powers two), by simp only [card_prod, card_fin]; powers two,
    by simp only [card_prod, card_fin]; gcongr, fun V _ _ _ z hV pos => ?_⟩
  have leaves : R ^ (Nat.log R z + 1) ≤ c * z := by rw [pow_succ']; exact Nat.mul_le_mul hR (Nat.pow_log_le_self R pos.ne')
  obtain ⟨T, C, -⟩ := (h.tree (ι := Fin (dim V)) (Nat.log R z + 1)
    (by simpa using hV.trans (Nat.lt_pow_succ_log_self h.two z).le)).cipher
  refine ⟨T, ⟨C.mono ?_ ?_⟩⟩
  · have := Nat.mul_le_mul_right z (show c * c ^ 2 + (w * b + 1) ≤ c ^ 5 by powers two)
    simp only [card_prod, card_fin]
    linarith [Nat.mul_le_mul_right (c ^ 2) leaves, Nat.le_mul_of_pos_right (w * b) pos]
  · linarith [mul_le_mul_of_nonneg_right (show (R : ℝ) ^ (Nat.log R z + 1) ≤ c * z by exact_mod_cast leaves) hε]

/-- For polynomial lengths a constant height is enough, which keeps the degree low. -/
theorem Stretches.supply (h : Stretches w b R c ε) (rare : (1 / 2) ^ (w * b) ≤ ε) {height : ℕ} (long : t ^ 40 ≤ R ^ height)
    (degree : b ^ height ≤ q) (cost : c ^ (height + 5) ≤ 2 ^ q) (keys : 4 * (w * b) ≤ t ^ 12) :
    Supply (Fin w × Fin b) t q ((2 ^ q : ℕ) * ε) := by
  have hε := h.hides.nonneg
  have power {n} (le : n ≤ height + 5) : c ^ n ≤ 2 ^ q := (Nat.pow_le_pow_right (h.pos.trans_le h.le.2) le).trans cost
  have leaves := Nat.pow_le_pow_left h.le.1 height
  refine ⟨(h.tools rare).mono (power (by omega)) (by gcongr; simpa using power (n := 1) (by omega)), fun ι _ fits => ?_,
    by simpa using h.pos, by simpa using keys, long.trans (leaves.trans (power (by omega)))⟩
  obtain ⟨W, stream, short, ands, formula, poly, hides⟩ := (h.tree height (fits.trans long)).mono (ι' := ι) (δ := (2 ^ q : ℕ) * ε)
    le_rfl ((Nat.mul_le_mul_right _ leaves).trans ((pow_add ..).symm.trans_le (power (by omega))))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast leaves.trans (power (by omega))) hε)
  exact ⟨W, stream, short, ands, fun i => (formula i).mono (power (by omega)), fun s i => (poly s i).mono degree, hides⟩

/-- A syndrome of `r ≥ k ^ (1 + 1 / C)` bits holds `R` keys of `k m` bits, where a constant power of `R` exceeds `q`. -/
theorem exists_arity {k m r : ℕ} (checks : k ^ (C + 1) ≤ r ^ C) (pos : 0 < m) (small : (2 * m) ^ C ≤ q) (large : q * q < k) :
    ∃ R, 2 ≤ R ∧ R * (k * m) ≤ r ∧ q ≤ R ^ C := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) small
  have fits := Nat.div_mul_le_self r (k * m)
  have almost := (Nat.lt_mul_div_succ r (Nat.mul_pos (by omega : 0 < k) pos)).le
  generalize r / (k * m) = R at *
  have gain {x : ℕ} (le : R + 1 ≤ 2 * x) : q < x ^ C := by
    refine Nat.lt_of_mul_lt_mul_left (large.trans_le (Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by omega : 0 < k) (n := C))))
    calc k ^ C * k ≤ (k * (2 * m * x)) ^ C :=
          checks.trans (Nat.pow_le_pow_left (almost.trans ((Nat.mul_le_mul_left _ le).trans_eq (by ring))) C)
      _ ≤ k ^ C * (q * x ^ C) := by
          rw [mul_pow k, mul_pow _ x]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
  have two : 2 ≤ R := by by_contra lt; have := gain (x := 1) (by omega); rw [one_pow] at this; omega
  exact ⟨R, two, fits, (gain (by omega)).le⟩

/-- A node of the tree is one syndrome of the given code. -/
theorem stretches_of_masks {k B : ℕ} (masks : Masks (2 ^ (2 * B)) (2 ^ B) (C * k) ε) (checks : 2 ^ B ≤ k ^ C) (pos : 0 < C)
    (large : C < k) (two : 2 ≤ R) (fits : R * (C * k * (2 * B + 1)) ≤ 2 ^ B) :
    Stretches (C * k) (2 * B + 1) R ((k ^ C) ^ 27) ε := by
  have : k ≤ k ^ C := Nat.le_self_pow pos.ne' k
  have : C ≤ k ^ C := by omega
  have : B ≤ k ^ C := Nat.lt_two_pow_self.le.trans checks
  have base : 2 ≤ k ^ C := by omega
  have columns : 2 ^ (2 * B + 1) = 2 ^ B * 2 ^ B * 2 := by ring
  exact ⟨hides_of_masks masks (Nat.pow_lt_pow_right one_lt_two (by omega)) (by simpa using fits), two,
    Nat.mul_pos (Nat.mul_pos pos (by omega)) (by omega), by rw [columns]; powers base, by rw [columns]; powers base,
    fits.trans (by powers base)⟩

/-- **The tree of syndromes,** from the code with `q ^ 44` bits of security. -/
theorem exists_stretches (family : MaskFamily C) : ∃ a, ∀ᶠ q : ℕ in atTop, ∃ w b R,
    Stretches w b R (q ^ a) (1 / 2 ^ q ^ 44) ∧ Supply (Fin w × Fin b) (q ^ 4) q ((2 ^ q : ℕ) * (1 / 2 ^ q ^ 44)) := by
  refine ⟨44 * C * 27, ?_⟩
  have top : Tendsto (fun q : ℕ => q ^ 44) atTop atTop := by growth
  have logs : ∀ᶠ q : ℕ in atTop, (2 * C + 2) * (2 * ((Nat.log 2 q + 1) * (44 * C + 1)) + 1) ≤ Nat.log 2 q ^ 2 := by growth
  have few : ∀ᶠ q : ℕ in atTop, (Nat.log 2 q ^ 2) ^ (C * 160) ≤ q := by growth
  have cost : ∀ᶠ q : ℕ in atTop, (q ^ (44 * C * 27)) ^ (C * 160 + 5) ≤ 2 ^ q := by growth
  filter_upwards [top.eventually family, logs, few, cost, eventually_ge_atTop 2] with q ⟨B, lower, upper, masks⟩ logs few cost two
  have power {i j : ℕ} (lt : i < j) : q ^ i < q ^ j := Nat.pow_lt_pow_right two lt
  have hk : q * q < q ^ 44 := (sq q).symm.trans_lt (power (by decide))
  have hq : q ≤ q * q := Nat.le_mul_self q
  have hC : 0 < C := Nat.pos_of_ne_zero fun h => by simp [h] at lower; omega
  -- A column index has logarithmically many bits, so every fixed power of their number is below `q`.
  have hB : B ≤ (Nat.log 2 q + 1) * (44 * C + 1) := (Nat.pow_le_pow_iff_right one_lt_two).1 <| by
    rw [pow_mul 2]
    exact upper.trans (((pow_mul ..).symm.trans_le (power (Nat.lt_succ_self _)).le).trans
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two q).le _))
  have bits (x n : ℕ) (hx : x ≤ (2 * C + 2) * (2 * B + 1)) (hn : n ≤ C * 160) : x ^ n ≤ q :=
    ((Nat.pow_le_pow_left hx n).trans (Nat.pow_le_pow_right (by positivity) hn)).trans
      ((Nat.pow_le_pow_left (le_trans (by gcongr) logs) _).trans few)
  have index : 2 * (C * (2 * B + 1)) ≤ (2 * C + 2) * (2 * B + 1) := by rw [← mul_assoc]; gcongr; omega
  have small : C ≤ q := by simpa using bits C 1 (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) (by omega)
  have keys : 4 * (C * q ^ 44 * (2 * B + 1)) ≤ (q ^ 4) ^ 12 :=
    calc _ = 2 * (2 * (C * (2 * B + 1))) ^ 1 * q ^ 44 := by ring
      _ ≤ q * q * q ^ 44 := Nat.mul_le_mul_right _ (Nat.mul_le_mul two (bits _ 1 index (by omega)))
      _ = q ^ 46 := by ring
      _ ≤ _ := (power (by decide)).le.trans_eq (pow_mul q 4 12)
  have rare : (1 / 2 : ℝ) ^ (C * q ^ 44 * (2 * B + 1)) ≤ 1 / 2 ^ q ^ 44 := by
    rw [one_div_pow]
    exact one_div_pow_le_one_div_pow_of_le one_le_two ((Nat.le_mul_of_pos_left _ hC).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨R, hR, fits, wide⟩ := exists_arity (m := C * (2 * B + 1)) lower (by positivity) (bits _ C index (by omega)) hk
  have tree := stretches_of_masks masks upper hC (by omega) hR (le_of_eq_of_le (by ring) fits)
  rw [← pow_mul q, ← pow_mul q] at tree
  have long : (q ^ 4) ^ 40 ≤ R ^ (C * 160) := by rw [← pow_mul, pow_mul R]; exact Nat.pow_le_pow_left wide _
  exact ⟨_, _, _, tree, tree.supply rare long (bits _ _ (Nat.le_mul_of_pos_left _ (by omega)) le_rfl) cost keys⟩

end OneHardCode.Hinting
