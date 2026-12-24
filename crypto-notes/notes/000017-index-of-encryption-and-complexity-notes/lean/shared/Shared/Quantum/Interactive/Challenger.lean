import Shared.Quantum.Interactive.Controlled
import Shared.Cryptography.Spaces

/-! # An attacker and its challenger are one quantum circuit

Suppose that Boolean circuits compute the public key, the challenge and the answers to all decryption queries from one string. Then
the whole chosen-ciphertext game is a quantum distinguisher on this string. Its size is linear in that of the Boolean circuits. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Cryptography Interactive

variable {G : Set QGate} {V : Type} [Bits V] {p c w S : ℕ} {dec : V → Str c → Option F2}

/-- Overriding a decryption circuit at one ciphertext costs a comparison. -/
theorem Interactive.hasCirc_override {y : V → Str c} (hy : IsProj y) (answer : Option F2)
    (hdec : HasCirc (fun x : V × Str c => dec x.1 x.2) w) :
    HasCirc (fun x : V × Str c => if x.2 = y x.1 then answer else dec x.1 x.2) (w + 2 * c + 6) := by
  have same := ((IsProj.id (α := V × Str c)).snd.hasCirc (s := 0)).eqTest ((hy.comp IsProj.id.fst).hasCirc (s := 0))
  refine ((same.ite ((IsProj.const answer).hasCirc (s := 0)) hdec).congr fun x => ?_).mono ?_
  · by_cases h : x.2 = y x.1 <;> simp [h]
  · simp only [len_option, len_fun, len_F2, Fintype.card_fin]
    omega

theorem CCAAttacker.exists_distinguisher (unitary : UnitaryGates G) (contains : toffoliHadamard ⊆ G) {advice : Advice}
    (A : CCAAttacker G p c) (size : A.size ≤ S) (hS : 0 < S) (allowed : advice.Allows A.start) (b : F2)
    {pk : V → Str p} {ct : V → F2 → Str c} (hpk : HasCirc pk w) (hct : HasCirc (fun x : V × F2 => ct x.1 x.2) w)
    (hdec : HasCirc (fun x : V × Str c => dec x.1 x.2) w) (short : len V + p + c < w) :
    ∃ D : V → Law F2, HasQCirc G advice D (128 * S ^ 2 * w) ∧ ∀ v, (D v).pr (· = 1) = A.playWith b (pk v) (ct v) (dec v) := by
  have oracle : HasCirc (fun x : (V × Str c) × Str c => rejecting x.1.2 (dec x.1.1) x.2) (w + 2 * c + 6) :=
    hasCirc_override (dec := fun x : V × Str c => dec x.1) IsProj.id.snd none
      (hdec.comp_proj (f := fun x : (V × Str c) × Str c => (x.1.1, x.2)) (by fun_prop))
  have encrypt : HasCirc (fun x : V × (F2 → F2) => (x.1, ct x.1 (x.2 b))) (0 + w) :=
    IsProj.id.fst.hasCirc.prodMk (hct.comp_proj (f := fun x : V × (F2 → F2) => (x.1, x.2 b)) (by fun_prop))
  -- The game, from its last step to its first.
  have output := (IsTest.qubit (G := G) A.output).controlled (X := V × Str c)
  have guess := output.run contains (cost := 94 * w + A.qubits) (O := fun x => rejecting x.2 (dec x.1)) oracle
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; omega) A.guess
  have challenge := guess.write contains A.challenge (IsProj.id.snd.hasCirc (s := 0))
  have messages := challenge.measure contains A.messages encrypt
  have choose := messages.run contains (cost := 94 * w + A.qubits) hdec (by omega) A.choose
  have key := choose.write contains A.key hpk
  have total : (A.guess.length + A.choose.length) * (94 * w + A.qubits) + (26 * w + 3 * A.qubits) ≤ 128 * S ^ 2 * w := by
    rw [CCAAttacker.size] at size
    have : S ≤ S * w := Nat.le_mul_of_pos_right S (by omega)
    have : w ≤ S * w := Nat.le_mul_of_pos_left w hS
    have : S * w ≤ S * (S * w) := Nat.le_mul_of_pos_left _ hS
    calc _ ≤ S * (96 * (S * w)) + 32 * (S * (S * w)) := Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = 128 * S ^ 2 * w := by ring
  rw [Nat.add_mul] at total
  obtain ⟨s, hs⟩ : ∃ s, 128 * S ^ 2 * w = s + A.qubits := ⟨128 * S ^ 2 * w - A.qubits, by omega⟩
  rw [hs] at total ⊢
  refine (key.mono ?_).exists_hasQCirc unitary allowed
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, ZMod.card]
  omega

end Shared.Quantum
