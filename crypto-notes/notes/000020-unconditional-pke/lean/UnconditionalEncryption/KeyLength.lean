import UnconditionalEncryption.Estimates

/-!
# The keys are shorter than `n`

Nearly all of the public key is the description of the tables. It has about `log p` word lengths, and each takes a fraction
`1 / log² p` of the size `n`, which leaves room for any constant factor. All other strings have `O(N²)` bits for each execution.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Finset
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 512

variable {ℓ c₀ n p : ℕ} {D : Design ℓ}

/-- The number of coins and of bits in the keys, the message and the ciphertext. -/
def Design.bits (D : Design ℓ) : ℕ := len D.GenCoins + len D.EncCoins + len D.PublicKey + len D.SecretKey + ℓ + len D.Ciphertext

theorem Implementation.pkLength_eq {S : Scheme ℓ} (I : Implementation D S) : S.pkLength = len D.PublicKey := by
  rw [len, ← Nat.card_congr I.pk, Nat.card_fin]

theorem Implementation.lengths_le {S : Scheme ℓ} (I : Implementation D S) : S.pkLength + ℓ + S.ctLength ≤ D.bits := by
  have ct : S.ctLength = len D.Ciphertext := by rw [len, ← Nat.card_congr I.ct, Nat.card_fin]
  rw [Design.bits, ← I.pkLength_eq, ← ct]
  omega

/-- For each word length, the databases have as many words in all as there are look-ups. -/
theorem Design.IsStandard.words_eq_lookups (std : D.IsStandard c₀ n p) (j : Fin D.lengths) :
    (D.layout j).groups * 2 ^ (D.layout j).v = D.k * D.protocol.N * (D.layout j).perCell := by
  rw [← std.groupSize_eq, ← mul_assoc, (D.layout j).split, mul_assoc]

/-- A cost of `O(w)` for each look-up of word length `w` is `O(k N ν)` in all. -/
theorem Design.IsStandard.mul_lookups_le (std : D.IsStandard c₀ n p) (j : Fin D.lengths) (a b : ℕ) :
    (a + b * (D.layout j).w) * (D.k * D.protocol.N * (D.layout j).perCell) ≤
      (a + b) * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N) :=
  calc _ ≤ (a * (D.layout j).w + b * (D.layout j).w) * (D.k * D.protocol.N * (D.layout j).perCell) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right a (std.w_pos j)) _)
    _ = _ := by rw [← std.perCell_eq j]; ring

theorem Design.IsStandard.len_data (std : D.IsStandard c₀ n p) (j : Fin D.lengths) : len ((D.layout j).Data D.protocol.Cell) =
    (extraAddressBits c₀ + 3 * (D.layout j).w) * (D.k * D.protocol.N * (D.layout j).perCell) :=
  calc _ = (D.layout j).groups * (2 ^ (D.layout j).v * (D.layout j).w) +
        D.k * D.protocol.N * (D.layout j).perCell * ((D.layout j).v + (D.layout j).w) := by simp [Protocol.N]
    _ = _ := by rw [← mul_assoc, std.words_eq_lookups, std.v_eq]; ring

theorem Design.IsStandard.len_description_le (std : D.IsStandard c₀ n p) :
    len D.Description ≤ (extraAddressBits c₀ + 3) * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * (D.lengths + 1)) := by
  refine len_pi.trans_le ((sum_le_sum fun j _ => (std.len_data j).trans_le (std.mul_lookups_le j _ _)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)).trans_eq (by ring)

/-- The description occurs twice, in the coins and in the public key. -/
theorem Design.bits_le {h : ℕ} (std : D.protocol.IsStandard h) :
    D.bits ≤ 2 * len D.Description + 10 * (D.k * D.protocol.N * D.protocol.N) + 2 * ℓ := by
  have le_N {i : ℕ} (le : i ≤ 15 * h + 69) : i ≤ D.protocol.N := (le.trans Nat.lt_two_pow_self.le).trans std.N_eq.ge
  have one : 1 ≤ D.protocol.N := le_N (by omega)
  have rows : D.protocol.outer.blocks * D.protocol.H ≤ D.protocol.N := Nat.le_of_dvd one (Dvd.intro _ rfl)
  have L : D.protocol.L ≤ D.protocol.N := le_N (by have := std.L_eq; omega)
  have small {x y : ℕ} (hx : x ≤ D.protocol.N) (hy : y ≤ D.protocol.N) : D.k * (x * y) ≤ D.k * D.protocol.N * D.protocol.N :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)).trans (mul_assoc _ _ _).ge
  have offsets := small le_rfl one
  have aliceCoins := small rows (le_N (i := D.protocol.inner.m) (by have := std.inner_m; omega))
  have bobCoins := small (le_N (i := D.protocol.outer.m) (by have := std.outer_m; omega)) one
  have aliceIdentifiers := small rows L
  have bobIdentifiers := small L one
  have hiddenBits := small rows one
  have flags := small one one
  simp only [bits, len_prod (α := D.Description)]
  generalize len D.Description = x
  simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin]
  rw [← Protocol.N]
  linarith only [offsets, aliceCoins, bobCoins, aliceIdentifiers, bobIdentifiers, hiddenBits, flags]

/-- The look-ups of all word lengths are smaller than `n` by any constant factor. -/
theorem eventually_lookups_le (c₀ C : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    C * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * (D.lengths + 1)) ≤ n := by
  filter_upwards [Design.eventually_estimates c₀, eventually_ge_atTop (2 ^ (3 * C + 1))] with p est large n ℓ regime D std
  have le_log : 3 * C + 1 ≤ Nat.clog 2 p := (Nat.clog_pow 2 _ one_lt_two).ge.trans (Nat.clog_mono_right 2 large)
  have few : D.lengths ≤ Nat.clog 2 p + 1 := std.lengths_le
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (by nlinarith only [le_log, few, Nat.zero_le C])).trans (est n ℓ regime D std).lookups_le

/-- All the strings together are at most a constant factor longer than the look-ups. -/
theorem eventually_bits_le_lookups (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    D.bits ≤ (2 * extraAddressBits c₀ + 18) * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * (D.lengths + 1)) := by
  filter_upwards [Design.eventually_estimates c₀, eventually_ge_atTop (2 ^ 159), eventually_ge_atTop 1]
    with p est large p_pos n ℓ regime D std
  replace est := est n ℓ regime D std
  have N_le : D.protocol.N ≤ bitsPerCell n p D.k D.protocol.N :=
    calc D.protocol.N ≤ p * p ^ 75 := est.N_le.trans (Nat.mul_le_mul_right _ large)
      _ = p ^ 76 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right p_pos (by norm_num)).trans est.le_ν
  have executions : D.k * D.protocol.N * D.protocol.N ≤ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * (D.lengths + 1) :=
    (Nat.mul_le_mul_left _ N_le).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have message : 3 * ℓ ≤ D.k * D.protocol.N * D.protocol.N :=
    (std.le_k regime.pos).trans ((Nat.le_mul_of_pos_right _ std.N_pos).trans (Nat.le_mul_of_pos_right _ std.N_pos))
  linarith only [D.bits_le std.protocol, std.len_description_le, executions, message, ℓ.zero_le]

/-- So they take up at most half of the size. -/
theorem eventually_bits_le (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    2 * D.bits ≤ n := by
  filter_upwards [eventually_bits_le_lookups c₀, eventually_lookups_le c₀ (4 * extraAddressBits c₀ + 36)]
    with p bits lookups n ℓ regime D std
  linarith only [bits n ℓ regime D std, lookups n ℓ regime D std]

/-- Conversely, the public key lists the look-ups. -/
theorem eventually_lookups_le_key (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * (D.lengths + 1) ≤ 2 * len D.PublicKey := by
  filter_upwards [eventually_ge_atTop (2 ^ 13)] with p large n ℓ regime D std
  obtain ⟨someLength, -⟩ := (std.w_iff _).2 (regime.isWordLength_largest large)
  have oneLength (j) : D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N ≤ len ((D.layout j).Data D.protocol.Cell) := by
    rw [std.len_data, ← std.perCell_eq j, ← mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have allLengths := (sum_le_sum fun j (_ : j ∈ univ) => oneLength j).trans (len_pi.ge : _ ≤ len D.Description)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at allLengths
  have part : len D.Description ≤ len D.PublicKey := (Nat.le_add_right _ _).trans len_prod.ge
  linarith only [allLengths, part, Nat.le_mul_of_pos_left (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N) someLength.pos]

end UnconditionalEncryption
