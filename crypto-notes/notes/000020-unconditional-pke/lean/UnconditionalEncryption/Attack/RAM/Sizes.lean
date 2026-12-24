import UnconditionalEncryption.Attack.RAM.Pointers
import UnconditionalEncryption.KeyLength

/-! # The size of what the random-access machine handles -/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Finset RAM
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 512

variable {ℓ c₀ n p X : ℕ} {D : Design ℓ}

/-- The number of word lengths and the dimensions of the protocol are at most `X`. -/
def Design.DimensionsAtMost (D : Design ℓ) (X : ℕ) : Prop :=
  D.lengths ≤ X ∧ D.protocol.H ≤ X ∧ D.protocol.L ≤ X ∧ 2 ^ D.protocol.outer.m ≤ X ∧ D.protocol.outer.blocks ≤ X ∧
    2 ^ D.protocol.inner.m ≤ X ∧ D.protocol.inner.blocks ≤ X

/-- The largest dimension is the number of blocks in a row, which is about `H⁹`, while `N` is about `H¹⁵`. -/
theorem Design.IsStandard.exists_dimensions (std : D.IsStandard c₀ n p) :
    ∃ X > 0, D.DimensionsAtMost X ∧ X ^ 6 ≤ D.protocol.N ^ 5 := by
  have few : D.lengths ≤ sparsity p + 1 := std.lengths_le.trans <| Nat.succ_le_succ <|
    Nat.clog_mono_right 2 ((Nat.le_mul_of_pos_left p two_pos).trans (Nat.le_self_pow (by norm_num) _))
  have N_eq := std.protocol.N_eq
  obtain ⟨H, L, outer, inner, outerBlocks, innerBlocks, -, -⟩ := std.protocol
  generalize sparsity p = h at *
  have power {i : ℕ} (le : i ≤ 9 * h + 46) : 2 ^ i ≤ 2 ^ (9 * h + 46) := Nat.pow_le_pow_right two_pos le
  have linear {i : ℕ} (le : i ≤ (h + 1) * 2 ^ 7) : i ≤ 2 ^ (9 * h + 46) :=
    (le.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)).trans ((pow_add ..).ge.trans (power (by omega)))
  refine ⟨2 ^ (9 * h + 46), Nat.two_pow_pos _, ⟨linear (by omega), H.trans_le (power (by omega)), linear (by omega),
    power (by omega), outerBlocks.trans_le (power (by omega)), power (by omega), innerBlocks.trans_le (power (by omega))⟩, ?_⟩
  rw [N_eq, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- The length of the input. -/
theorem Design.length_input_le (pos : 0 < X) (small : D.DimensionsAtMost X) (pad pk c) :
    (D.input pad pk c).length ≤ 22 * X ^ 6 + 8 * gates pad + 2 * D.bits := by
  obtain ⟨lengths, -, L, outer, outerBlocks, inner, innerBlocks⟩ := small
  have product {a b c : ℕ} (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) : a * b * c ≤ X ^ 6 :=
    ((Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans_eq (by ring)).trans (Nat.pow_le_pow_right pos (show 3 ≤ 6 by norm_num))
  have system (S : PuzzleSystem D.protocol.H D.protocol.L) (puzzles : 2 ^ S.m ≤ X) (blocks : S.blocks ≤ X) :
      (words S).length ≤ 5 * X ^ 6 :=
    calc (words S).length = 2 + 2 ^ S.m * S.blocks * (D.protocol.L + 2) := length_words_system S
      _ ≤ _ := by linarith only [product puzzles blocks L, product (c := 1) puzzles blocks pos, Nat.one_le_pow 6 X pos]
  have text : (words pk).length + (words c).length + ℓ ≤ D.bits := by
    have key : (words pk).length = len D.PublicKey := by simp [len_pi]
    have ciphertext : (words c).length = len D.Ciphertext := by simp
    rw [key, ciphertext, Design.bits]
    omega
  have layouts : (words D.layout).length = D.lengths * 6 := by simp
  have parts : (D.input pad pk c).length = 5 + (words D.layout).length + (words D.protocol.outer).length +
      (words D.protocol.inner).length + (words pad).length + (words pk).length + (words c).length := by
    simp only [Design.input, words_prod, words_nat, List.length_append, List.length_singleton]
    omega
  linarith only [parts, layouts, system _ outer outerBlocks, system _ inner innerBlocks, length_words_netlist pad, text,
    product (b := 1) (c := 1) lengths pos pos, Nat.one_le_pow 6 X pos, Nat.zero_le ((words pk).length + (words c).length)]

/-- The numbers in the input. -/
theorem Design.IsStandard.input_le {B : ℕ} (std : D.IsStandard c₀ n p) (pos : 0 < ℓ) (small : D.DimensionsAtMost X) (X_le : X ≤ B)
    (lookups : D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N ≤ B) {pad} (gates_le : gates pad ≤ B) (pk c) :
    ∀ a ∈ D.input pad pk c, a ≤ B := by
  obtain ⟨_, _, _, _, _, _, _⟩ := small
  have le_k := std.le_k pos
  have divisor {a : ℕ} (dvd : a ∣ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N) : a ≤ B :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) std.N_pos) (Nat.two_pow_pos _)) dvd).trans lookups
  have k_dvd : D.k ∣ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N := (Dvd.intro _ rfl).mul_right _
  have k_le := divisor k_dvd
  have bit (b : F2) : b.val ≤ B := by have := b.val_lt; omega
  have layout (j) : ∀ a ∈ words (D.layout j), a ≤ B := by
    have addresses : 2 ^ (D.layout j).v ≤ B := divisor <| (Dvd.intro_left _ (std.words_eq_lookups j)).trans
      (Nat.mul_dvd_mul_left _ (Dvd.intro _ (std.perCell_eq j)))
    simp only [words, List.forall_mem_cons]
    exact ⟨divisor ((Dvd.intro_left _ (std.perCell_eq j)).mul_left _), Nat.lt_two_pow_self.le.trans addresses, addresses,
      divisor ((Dvd.intro _ (std.perCell_eq j)).mul_left _), divisor ((Dvd.intro _ (D.layout j).split).trans k_dvd),
      divisor ((Dvd.intro_left _ (D.layout j).split).trans k_dvd), nofun⟩
  have position (i : Fin D.protocol.H) : i.val ≤ B := by omega
  have wire (w : Fin D.k ⊕ F2 ⊕ Fin pad.1) : ∀ a ∈ words w, a ≤ B := by
    rw [gates] at gates_le
    rcases w with i | b | g <;> simp [words, bit] <;> omega
  simp only [Design.input, words_prod, words_nat, words_fin, words_bit, words_system, words_netlist, forall_mem_words_table,
    List.forall_mem_append, List.forall_mem_singleton, bit, position, eq_true (layout _), eq_true (wire _),
    implies_true, and_true, true_and]
  omega

theorem eventually_lengths_le (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    D.lengths ≤ bitsPerCell n p D.k D.protocol.N := by
  filter_upwards [Design.eventually_estimates c₀, eventually_ge_atTop 2] with p est two_le n ℓ regime D std
  calc D.lengths ≤ p + 1 := std.lengths_le.trans (Nat.succ_le_succ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le))
    _ ≤ p ^ 2 := by nlinarith only [two_le]
    _ ≤ _ := (Nat.pow_le_pow_right (two_pos.trans_le two_le) (by norm_num)).trans (est n ℓ regime D std).le_ν

/-- The cost of one cell. A look-up with an address of `v` bits and a word of `w` bits costs `v + w + 1`. The other terms are for
finding the offsets and the data of each word length in the public key. -/
def Design.cellCost (D : Design ℓ) : ℕ :=
  D.lengths + ∑ j : Fin D.lengths, (j + (D.layout j).perCell * ((D.layout j).v + (D.layout j).w + 1) + 1)

/-- This is `O(ν)` for each word length. -/
theorem Design.IsStandard.cellCost_le (std : D.IsStandard c₀ n p) (few : D.lengths ≤ bitsPerCell n p D.k D.protocol.N) :
    D.cellCost + 1 ≤ (extraAddressBits c₀ + 5) * (bitsPerCell n p D.k D.protocol.N * (D.lengths + 1)) := by
  have ν_pos : 0 < bitsPerCell n p D.k D.protocol.N := Nat.two_pow_pos _
  have oneLength (j : Fin D.lengths) : j + (D.layout j).perCell * ((D.layout j).v + (D.layout j).w + 1) + 1 ≤
      (extraAddressBits c₀ + 4) * bitsPerCell n p D.k D.protocol.N := by
    rw [std.v_eq]
    linarith only [Nat.succ_le_of_lt j.2, few, std.perCell_eq j,
      Nat.mul_le_mul_left (extraAddressBits c₀ + 1) (Nat.le_of_dvd ν_pos (Dvd.intro _ (std.perCell_eq j)))]
  have allLengths := sum_le_sum fun j (_ : j ∈ univ) => oneLength j
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at allLengths
  rw [cellCost]
  linarith only [allLengths, Nat.le_mul_of_pos_left (D.lengths + 1) ν_pos,
    Nat.zero_le ((extraAddressBits c₀ + 4) * bitsPerCell n p D.k D.protocol.N)]

end UnconditionalEncryption
