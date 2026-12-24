import ShannonKEM.Specification
/-! Checks that the definitions mean what they should. -/
variable [ShannonKEM.Transform.KeyLength]
namespace ShannonKEM.Scheme
open Transform Gates
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
omit [KeyLength] in
/-- The sizes in bytes of the public key and the ciphertext, and the number of fill bits. The coins have
room for the fill byte, and the input of the final hash has room for the whole digest. -/
theorem sizes_in_bytes : ∀ p ∈ [(level1.scheme, 669352, 622587, 0), (level3.scheme, 1516072, 1382364, 0), (level5.scheme, 2870824, 2736234, 0)],
    320 + p.1.la * p.1.k1 = p.2.1 * 8 ∧ 256 + 768 + (1088 + p.1.lb * (p.1.k2 + p.1.la)) + p.2.2.2 = p.2.2.1 * 8 ∧
    p.1.fillLength = p.2.2.2 ∧ 64 * (p.1.lb * p.1.tb) + 8 ≤ 1088 * (p.1.lb * p.1.tb / 17 + 1) ∧ 448 ≤ p.1.lm + 256 + 56 := by decide +kernel
omit [KeyLength] in
/-- The evaluation points of both polynomials, and the specification's example of the slots of inner
block 11, for the message and the hash output 00 01 02 .... -/
theorem points_and_slots : (∀ C ∈ [code1, code3, code5], (∀ i < 32, C.first.point i = i) ∧ [1, 2, 4, 8, 16, 11].map C.second.point = [0x0001, 0x41cd, 0xe02c, 0xc837, 0xd908, 0x89fb]) ∧
    let x (p : ℕ) : Bit := if (p / 8).testBit (p % 8) then 1 else 0
    (List.range' 66 6).map (fun j => code1.selectedSlot (fun _ => x) (fun p : Fin 144 => x p) j - 256 * j) = [0x90, 0x94, 0x78, 0x1b, 0xf7, 0xf3] := by
  have e {h k p x} (c : Fin k → ReedSolomon.Symbol h) : ReedSolomon.evalAt p x c = ReedSolomon.symbolOf (Slots.Fields.evN h p x fun j => ReedSolomon.val (c j)) := by simp only [Slots.Fields.of_ev, ReedSolomon.Numerals.of_val]
  have m {h k p x} (a : ReedSolomon.Symbol h) : ReedSolomon.shiftAndAdd p k x a = ReedSolomon.symbolOf (ReedSolomon.mulN h p k x (ReedSolomon.val a)) := by rw [ReedSolomon.of_mul, ReedSolomon.Numerals.of_val]
  simp only [Slots.MessageCode.selectedSlot, Slots.MessageCode.slotNumber, Slots.slot, Slots.times, ReedSolomon.mul_eq_shiftAndAdd, Slots.Fields.point_eq, e, m]
  decide +kernel
attribute [local irreducible] avg
/-- In both games, an attacker that always accepts is counted with probability 1. So the
means in their definitions are over finite types that are not empty. -/
theorem always_accepting {lm n U S : ℕ} {B K : Type} [Fintype B] (P : Encryption lm) [P.RelabelPositions] (dig : LongHash B → _) (φ : (Fin n → Block) → P.Sk) (dest : Fin S → Fin U) (who : K → Fin U) (nu ns can) (r : Prop) :
    P.ccaGame dig φ dest who (fun H G D y => ind ((Attacker.load [] [] 1 (.gate (fun _ _ => 1) (.inl 0) (.inl 0) (.out fun _ : Unit => none))).run H G D y (fun _ => []) () = 1)) r = 1 ∧ P.corruptionGame dig φ nu ns dest can (.load [] [] 1 (.gate (fun _ _ => 1) (.inl 0) (.inl 0) (.out none))) r = 1 := by
  simp only [Encryption.ccaGame, Encryption.corruptionGame, Pr, Attacker.run, CorruptingAttacker.run, Function.comp, Option.elim, List.filterMap_nil, Fair, List.not_mem_nil, false_imp_iff, implies_true, and_self, ind_pos trivial, avg_const]
/-- A decoder that is always wrong fails with probability 1. -/
theorem wrong_decoder_fails {lm : ℕ} (P : Encryption lm) (sk A m) (q : ∀ g c, P.decrypt sk A g c (· = m) ≠ m) : P.failureProb sk A m = 1 := by
  simp only [Encryption.failureProb, Pr, fun g c => ind_pos (q g c), avg_const]
end ShannonKEM.Scheme
