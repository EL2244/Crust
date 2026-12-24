import ShannonKEM.GeneralForm.Bounds
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.ProgrammingTheMatrix
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.RealKeys
import ShannonKEM.Background.Circuits.CircuitsOnWires
import ShannonKEM.DecryptionFailures.Decapsulation.ThroughTheHash
/-! This file defines the decidable numerical conditions `SizesFit` and `CostsFit`
on a parameter set and its cost constants. Its main result, `agree`, assumes that each secret key
has a bound on its failure probability that holds for every matrix and message, and that these
bounds average at most `δ` over the keys. It concludes, under `SizesFit` and a limit on the message
length, that the sender and the recipient obtain the same shared key except with probability at most
`δ + 1 / 2 ^ 448`. -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Basic Transform
attribute [local irreducible] avg
set_option exponentiation.threshold 1000
variable [Coding] {R : Parameters} {C : Constants}
/-- The numbers of all hash blocks fit into the prefix of a hash input, and the chain is not empty. -/
@[mk_iff]
structure SizesFit (R : Parameters) : Prop where
  /-- The blocks of the rows, the masks and the coins. -/
  streams : R.k1 + R.slots ≤ 2 ^ 32 ∧ R.k2 + R.la ≤ 2 ^ 32 ∧ R.maskBlocks < 2 ^ 56 ∧
    R.lb * R.tb / 17 + 1 + 1 + 1 < 2 ^ 56
  /-- The blocks from which a key is sampled. -/
  keyBlocks : R.keyBlocks + 1 < 2 ^ 56
  chain_pos : 0 < R.chainLength
  chain_lt : R.chainLength < 2 ^ 56

omit [KeyLength] in
theorem SizesFit.counters (sizes : SizesFit R) : CountersFit R.encryption.withLongTag :=
  countersFit R sizes.streams ⟨sizes.chain_pos, sizes.chain_lt⟩

/-- The overheads and losses in `C` cover the overhead `G` and the losses `Φa` and `Φb` of the solver, and
the work of the simulation. -/
@[mk_iff]
structure CostsFit (R : Parameters) (C : Constants) (G Φa Φb : ℕ) : Prop where
  overhead : G + 8 ≤ 2 ^ C.lgG
  /-- The losses leave 1% for the bias of the keys. -/
  keyLoss : 10101 / 10000 * Φa ≤ (C.ΦA : ℚ)
  ciphertextLoss : 10101 / 10000 * Φb ≤ (C.ΦB : ℚ)
  /-- The term for guessing a message absorbs two smaller ones. -/
  absorbed : (1 / 2 ^ 316 : ℚ) ≤ (R.chainLength : ℚ)⁻¹ * (2 ^ R.lm)⁻¹ ∧
    (2 ^ R.lm / 2 ^ 559 : ℚ) * 4 ≤ (2 ^ R.lm)⁻¹
  matrix : 0 < R.k1 ∧ 0 < R.k2
  message : 64 ≤ R.lm ∧ R.lm ≤ 320
  /-- The allowance for a key pays for programming its matrix and slot strings. -/
  perKey : (R.k1 + R.slots) * ((R.k2 + R.la + 1087) / 1088) * 2306 ≤ 2 ^ C.u
  /-- The allowance for a ciphertext pays 2^13 for each link of its chain, ... -/
  chainTables : R.chainLength * 2 ^ 13 ≤ 2 ^ C.s
  /-- ... and the rest pays for its masks, its chain and its syndromes. -/
  perCiphertext : (R.maskBlocks + R.chainLength) * 2306 + 1162 + R.lb * (R.k2 + R.la) * (R.tb + 1) ≤
    2 ^ C.s - R.chainLength * 2 ^ 13
  /-- Guessing a link of the chain is hardly a shortcut. -/
  chain : (1 : ℚ) / R.chainLength + R.chainLength / 2 ^ 207 ≤ 16385 / 16384 * (R.chainLength : ℚ)⁻¹
  /-- A hash query counts as at most one try of a message. -/
  tries : 16385 / 16384 * (R.chainLength : ℚ)⁻¹ ≤ 1

omit [KeyLength] [Coding] in
/-- The conditions under which the terms of the bound can be collected. -/
theorem CostsFit.losses {G Φa Φb : ℕ} (costs : CostsFit R C G Φa Φb) :
    10101 / 10000 * Φa ≤ (C.ΦA : ℚ) ∧ 10101 / 10000 * Φb ≤ (C.ΦB : ℚ) ∧
      (1 / 2 ^ 316 : ℚ) ≤ (R.chainLength : ℚ)⁻¹ * (2 ^ R.lm)⁻¹ ∧
      (2 ^ R.lm / 2 ^ 559 : ℚ) * 4 ≤ (2 ^ R.lm)⁻¹ :=
  ⟨costs.keyLoss, costs.ciphertextLoss, costs.absorbed⟩

variable {n r n' r' a b G Φa Φb w w' W W' u s lv : ℕ} {ca cb : ℚ}
/-- For any key seed, salt and message, the message is decoded wrongly with probability at most `δ`
over the hash function. -/
theorem lost {δ : ℚ} {d : R.encryption.Sk → ℚ} (q : ∀ sk A μ, R.encryption.withLongTag.failureProb sk A μ ≤ d sk) (m : avg d ≤ δ) (sz : SizesFit R) (a : Bytes40) (b w : SaltAndMessage R.lm → Bit) :
    (Pr fun H => Lost R.encryption.withLongTag H (first40 (hashStream H 4 (R.keyBlocks + 1) a b 0)) (fun j => hashStream H 4 (R.keyBlocks + 1) a b j.succ) w) ≤ δ :=
  Rat.le_trans (whole_mean (P := R.encryption.withLongTag) (share := 0) sz.counters sz.keyBlocks id d (fun x => Rat.le_trans (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (q x (fun _ _ => 0) fun _ => 0)) m
    (avg_le_const fun x => le_of_eq (ind_neg fun ⟨A, μ, z⟩ => Rat.not_lt.2 (q x A μ) z)) a b w) (le_of_eq (Rat.add_zero δ))
/-- The shared keys differ only if that happens, or if another message has the same tag, which adds
2^-448. -/
theorem agree {δ : ℚ} {d : R.encryption.Sk → ℚ} (q : ∀ sk A μ, R.encryption.withLongTag.failureProb sk A μ ≤ d sk) (m : avg d ≤ δ) (sz : SizesFit R ∧ ((2 : ℚ) ^ 768)⁻¹ * 2 ^ R.lm ≤ 1 / 2 ^ 448) : R.KeysAgree (δ + 1 / 2 ^ 448) := fun dig a b z w => by
  exact Rat.le_trans (avg_le fun H => ind_or fun q => byContradiction fun v => q (Transform.agrees' z v)) (Rat.le_trans (le_of_eq (avg_add ..)) (Rat.le_trans (Rat.add_le_add_right.2 (lost q m sz.1 a (zeroPad b) w))
    (Rat.add_le_add_left.2 (Rat.le_trans (shared (P := R.encryption.withLongTag) sz.1.counters sz.1.keyBlocks a (zeroPad b) w) (cast_card_bits R.lm ▸ sz.2)))))
end ShannonKEM.Scheme
end
open ShannonKEM.Scheme
instance (R) : Decidable (SizesFit R) := decidable_of_iff' _ (sizesFit_iff R)
set_option synthInstance.maxSize 2000 in
instance (R C G Φa Φb) : Decidable (CostsFit R C G Φa Φb) := decidable_of_iff' _ (costsFit_iff R C G Φa Φb)
