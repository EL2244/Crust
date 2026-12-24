import UnconditionalEncryption.Attack.Circuits
import UnconditionalEncryption.Attack.RAM.Script
import UnconditionalEncryption.Attack.RAM.Tables
import UnconditionalEncryption.Attack.RAM.Keys
import UnconditionalEncryption.Attack.RAM.Pad
import Shared.Complexity.Circuit.Bool

/-!
# A random-access machine breaks the scheme in linear time (Proposition 15.1)

Eve's only difficulty is to make the look-ups, and with random access they take linear time. Her program is a script of four
formulas, in the language of `RAM/Formula`, which the word RAM runs with a constant overhead (`RAM/Compile`, `RAM/Script`).

| File | She computes | Time |
|-|-|-|
| `RAM/Tables` | all the cells, by direct look-ups | `O(k N ν)` for each word length |
| `RAM/Keys` | the key bits, by trying all of Bob's puzzles | `O(k N⁵)` |
| `RAM/Pad` | the gates of the circuit for the pad, and then the message | `O(ℓ)` for each word length |
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Matrix RAM
set_option synthInstance.maxSize 2048

/-- Eve's program. -/
def RAM.attack : Script Var :=
  .fill 0 (Dim.k * Dim.N) cell <| .fill 1 Dim.k keyBit <| .fill 2 Dim.gates gateValue <| .print Dim.ℓ messageBit

variable {ℓ c₀ n p X : ℕ} {D : Design ℓ}

/-- The program writes out the tables and decrypts from them, whatever the design. -/
theorem RAM.attack_prints {pad : Netlist (Fin D.k) (Fin ℓ)} (computes : ∀ κ, pad.run κ = D.G *ᵥ κ) (pos : 0 < X)
    (small : D.DimensionsAtMost X) (pk : D.PublicKey) (c : D.Ciphertext) :
    attack.Prints (D.input pad pk c) 0 (words (D.decryptFromTables (D.expand pk) c))
      (D.k * D.protocol.N * (D.cellCost + 1) + (D.k * (keyBit.limits.length * X ^ 6 + 1) +
        (gates pad * 1 + ℓ * (D.lengths + 1)))) := by
  have given (A) : Given (memory (D.input pad pk c) A) D pad pk c := ⟨stands_suffix [] _⟩
  let κ (i : Fin D.k) := D.protocol.eveKey (D.table pk.1 pk.2.1 i) (pk.2.2 i) (c.1 i)
  rw [show D.decryptFromTables (D.expand pk) c = pad.run κ + c.2 from congrArg (· + c.2) (computes κ).symm]
  -- The tables.
  refine .fill (fun u : D.Cells => D.table pk.1 pk.2.1 u.1 u.2) rfl
    (fun A _ => congrArg₂ (· * ·) (given A).header.2.1 (given A).N) rfl
    (fun _ => (given _).cell_is rfl) (fun A _ => (given A).cost_cell.le) ?_
  -- The key bits.
  refine .fill κ rfl (fun A _ => (given A).header.2.1) rfl
    (fun i => (given _).keyBit_is (fun u => allBits_number (fun u : D.Cells => D.table pk.1 pk.2.1 u.1 u.2) (i, u)) rfl)
    (fun A _ => (given A).cost_keyBit pos small) ?_
  -- The pad and the message.
  refine .fill (T := 0) (pad.2.value κ) rfl (fun A _ => (given A).gates) rfl
    (fun g => (given _).gateValue_is rfl (allBits_number κ) (firstBits_number (pad.2.value κ) g))
    (fun _ _ => (Formula.cost_eq_zero (by decide)).le) ?_
  exact .print _ (fun A _ => (given A).header.1) rfl
    (fun _ => (given _).messageBit_is rfl (allBits_number κ) (allBits_number (pad.2.value κ)))
    fun A _ => (given A).cost_messageBit.le

/-- For the parameters of Table 1, the time, the length of the input and the numbers in it are linear in the public key. -/
theorem RAM.eventually_attack (c₀ : ℕ) : ∃ C, ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    2 ≤ len D.PublicKey ∧ len D.PublicKey ≤ n ∧
    ∀ pad : Netlist (Fin D.k) (Fin ℓ), gates pad ≤ c₀ * ℓ → (∀ κ, pad.run κ = D.G *ᵥ κ) → ∀ pk c,
      ∃ T ≤ (C + 1) * len D.PublicKey, attack.Prints (D.input pad pk c) 0 (words (D.decryptFromTables (D.expand pk) c)) T ∧
        (D.input pad pk c).length ≤ (C + 1) * len D.PublicKey ∧ ∀ a ∈ D.input pad pk c, a ≤ (C + 1) * len D.PublicKey := by
  obtain ⟨K, K_eq⟩ : ∃ K, keyBit.limits.length = K := ⟨_, rfl⟩
  refine ⟨2 * K + 8 * extraAddressBits c₀ + 131, ?_⟩
  filter_upwards [eventually_puzzles_le c₀ 1, eventually_lookups_le_key c₀, eventually_bits_le_lookups c₀, eventually_bits_le c₀,
    eventually_lengths_le c₀] with p puzzles lookups bits short few n ℓ regime D std
  replace puzzles := ((Nat.le_mul_of_pos_left _ (Nat.pow_pos p.succ_pos)).trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans
    (puzzles n ℓ regime D std)
  replace lookups := lookups n ℓ regime D std
  replace bits := bits n ℓ regime D std
  have key_le : len D.PublicKey ≤ n := by have := short n ℓ regime D std; rw [Design.bits] at this; omega
  generalize len D.PublicKey = m at lookups key_le ⊢
  obtain ⟨X, pos, small, X_le⟩ := std.exists_dimensions
  have le_k := std.le_k regime.pos
  have ℓ_pos := regime.pos
  have k_le : D.k ≤ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N :=
    (Nat.le_mul_of_pos_right _ std.N_pos).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have oneLength := (Nat.le_mul_of_pos_right _ D.lengths.succ_pos).trans lookups
  refine ⟨by omega, key_le, fun pad gates_le computes pk c => ?_⟩
  have tables : D.k * D.protocol.N * (D.cellCost + 1) ≤ (extraAddressBits c₀ + 5) * (2 * m) := by
    linarith only [Nat.mul_le_mul_left (D.k * D.protocol.N) (std.cellCost_le (few n ℓ regime D std)),
      Nat.mul_le_mul_left (extraAddressBits c₀ + 5) lookups]
  have keys : D.k * X ^ 6 ≤ 2 * m := by linarith only [Nat.mul_le_mul_left D.k X_le, puzzles, oneLength, ((c₀ + 1) * ℓ).zero_le]
  have oneKey : X ^ 6 ≤ 2 * m := (Nat.le_mul_of_pos_left _ (by omega)).trans keys
  have circuit : gates pad ≤ 2 * m := by linarith only [gates_le, puzzles, oneLength, (D.k * D.protocol.N ^ 5).zero_le, ℓ.zero_le]
  have printing : ℓ * (D.lengths + 1) ≤ 2 * m := (Nat.mul_le_mul_right _ (by omega)).trans lookups
  have twice : 2 * m ≤ (2 * K + 8 * extraAddressBits c₀ + 131 + 1) * m := Nat.mul_le_mul_right m (by omega)
  refine ⟨_, ?time, attack_prints computes pos small pk c, (D.length_input_le pos small pad pk c).trans ?length,
    std.input_le ℓ_pos small ((Nat.le_self_pow (by norm_num) X).trans (oneKey.trans twice)) (oneLength.trans twice)
      (circuit.trans twice) pk c⟩
  case time =>
    rw [K_eq]
    linarith only [tables, Nat.mul_le_mul_left K keys, k_le, oneLength, circuit, printing, (extraAddressBits c₀ * m).zero_le, m.zero_le]
  case length =>
    linarith only [oneKey, circuit, bits, Nat.mul_le_mul_left (2 * extraAddressBits c₀ + 18) lookups, (K * m).zero_le]

/-- A number that is `O(n)` has `O(log n)` bits. -/
private theorem mul_le_two_pow_log (C : ℕ) (two_le : 2 ≤ n) : C * n ≤ 2 ^ ((C + 2) * Nat.log 2 n) :=
  calc C * n ≤ 2 ^ C * 2 ^ (Nat.log 2 n + 1) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.lt_pow_succ_log_self one_lt_two n).le
    _ ≤ 2 ^ ((C + 2) * Nat.log 2 n) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.log_pos one_lt_two two_le, Nat.zero_le C])

/-- **Proposition 15.1, for random-access machines.** -/
theorem broken_by_RAM : BrokenByRAM := by
  obtain ⟨program, K, runs⟩ := attack.exists_program
  refine ⟨program, fun c₀ => ?_⟩
  obtain ⟨C, linear⟩ := eventually_attack c₀
  refine ⟨K * (C + 3), (ForLargeRatios.of_eventually linear).mono fun n ℓ linear D std => ?_⟩
  obtain ⟨two_le, key_le, linear⟩ := linear D std
  refine ⟨key_le, fun pad small computes x m γ => ?_⟩
  obtain ⟨T, time, prints, length, numbers⟩ := linear pad small computes (D.publicKey x) (D.encrypt (D.publicKey x) m γ)
  rw [D.decryptFromTables_encrypt] at prints
  refine (runs prints (two_le.trans (Nat.le_mul_of_pos_left _ C.succ_pos)) time length numbers ?wide).mono ?steps
  case wide =>
    rw [mul_assoc, pow_mul']
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ key_le).trans (mul_le_two_pow_log (C + 1) (two_le.trans key_le))) K
  case steps => rw [mul_assoc]; gcongr; omega

/-- The statement is not empty: every standard design has a circuit for the pad that is small enough. -/
theorem Design.IsStandard.exists_padCircuit (std : D.IsStandard c₀ n p) :
    ∃ pad : Netlist (Fin D.k) (Fin ℓ), gates pad ≤ c₀ * ℓ ∧ ∀ κ, pad.run κ = D.G *ᵥ κ :=
  let ⟨circuit, computes⟩ := hasCirc_iff_run.1 std.padCircuit
  ⟨⟨_, circuit⟩, le_rfl, fun κ => by simp only [Netlist.run, computes]⟩

/-- The output that the statement asks for is the message, bit by bit. -/
theorem words_message (m : Str ℓ) : words m = List.ofFn fun i => (m i).val := by
  change ((List.finRange ℓ).map id).flatMap (fun i => [(m i).val]) = _
  rw [List.map_id, List.ofFn_eq_map, List.map_eq_flatMap]

end UnconditionalEncryption
