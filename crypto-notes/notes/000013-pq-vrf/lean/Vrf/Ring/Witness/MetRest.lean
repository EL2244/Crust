import Vrf.Ring.Quantum.Witness.Joint
/-! # The blocks of the code's hashes have answers, and attackers land in the game of the mode -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Vole Scheme Code Fintype

/-- Each block of the code's hashes has an answer, and at the work of a counter there are two different ones. -/
theorem read_met (s : ℕ) : (∀ b : (Code.salted s).Hash (saltedLanes s) In Bytes, Nonempty b.Read) ∧
    ∀ h i, ∃ a b : (Setup.Hash.grind h i : (Code.salted s).Hash (saltedLanes s) In Bytes).Read, a.1 ≠ b.1 :=
  ⟨fun _ => inferInstance, fun _ _ => ⟨(⟨0, show 0 < 2 ^ 16 by omega⟩, 0), (⟨1, show 1 < 2 ^ 16 by omega⟩, 0), fun e => zero_ne_one (congrArg Fin.val e)⟩⟩

/-- In both suites, at 24 bytes of fresh salt and the table for 1,024 keys, a player beside 1,024 members queries two hashes in
superposition, asks for one output, and lands in the game of the mode with room for 2^64 requests. -/
theorem lands_met : ∃ u : (Code.salted 192).Outputs (saltedLanes 192) In Bytes,
    (∃ (L : ((Code.salted 192).called _ In Bytes asconWorld u).Listed) (y : _) (v : _), L.ring = (table _ Block 1024).spelled ∧
      onProof (y 0) ∧ (y 1).isRight ∧ L.Lands (Setup.told u _) (seeks L y v (· ≠ none)) 1 1 1 (2 ^ 64)) ∧
    ∃ (L : ((aes 192 In Bytes).scheme u asconWorld).Listed) (y : _) (v : _), L.ring = (table _ Block 1024).spelled ∧
      onProof (y 0) ∧ (y 1).isRight ∧ L.Lands ((aes 192 In Bytes).told u _) (seeks L y v (· ≠ none)) 1 1 1 (2 ^ 64) := by
  obtain ⟨-, -, -, -, -, u, ⟨L, e, p, -, y, v, a, b, -, f, -⟩, L', e', p', -, y', v', a', b', -, f', -⟩ := headline_met 192 asconWorld
  have c : card (BitVec 256) = 2 ^ 256 := by rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  have x : Nonempty In := ⟨empty⟩
  have m : Nonempty Bytes := ⟨[]⟩
  exact ⟨u, ⟨L, y, v, e, a, b, ((((calledQuantumAt 192 _ _ _ u L x m e p).2.1 rfl (BitVec 256) 1024 1 1 1 c (by norm_num)).2.2.2.1 _
      (f.1 _ (by positivity))).1)⟩,
    L', y', v', e', a', b', (((((aesQuantumAt 192 _ _ _ u L' e').2 x m p').1 rfl (BitVec 256) 1024 1 1 1 c (by norm_num)).2.2.2.1 _
      (f'.1 _ (by positivity))).1)⟩
end Vrf.Ring.Witness
