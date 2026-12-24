import ShannonKEM.GeneralForm.Transform
import ShannonKEM.Background.Circuits.GateCounts
import ShannonKEM.Specification.Sampler.FromRanks
/-! This file proves that Relabel is its own inverse (`turn_turn`), and that a circuit can compute
it from pkh and the ciphertext with 512 gates (`flip_cost`). It also shows that the input of the
final hash needs no further gates once the pre-key, the salt and the hash of the ciphertext are
available on wires (`has_last`). -/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {X : Type} {W : Wires X} {lm : ℕ} {P : Encryption lm} [P.RelabelPositions]
theorem flip_flip (n) (c : P.Ciphertext → Bit) : P.flip n (P.flip n c) = c := funext fun
  | inl _ => rfl
  | inr i => by
    simp only [Encryption.flip, Sum.elim_inr]
    cases Encryption.RelabelPositions.bitOf i with
    | none => rfl
    | some j => exact (by decide : ∀ a b : Bit, a + b + b = a) _ _
/-- Relabel is its own inverse. -/
theorem turn_turn (dig : P.Digest) (s pk c) : dig.relabel s pk (dig.relabel s pk c) = c := flip_flip ..
/-- The value `under c j` is the bit of the ciphertext `c` to which Relabel adds bit `j` of pkh, or
zero if there is no such bit. -/
def under (c : P.Ciphertext → Bit) (j : Fin 512) : Bit := if h : ∃ i, Encryption.RelabelPositions.bitOf i = some j then c (inr h.choose) else 0
theorem has_under {c : X → P.Ciphertext → Bit} (q : HasV W c) : HasV W fun x => under (c x) := fun j => by
  by_cases h : ∃ i : P.Ct, Encryption.RelabelPositions.bitOf i = some j
  · simp only [under, dite_eq_left h]; exact q _
  · simp only [under, dite_eq_right h]; exact .const _
/-- Once the ciphertext `c` and the 512 sums `under (c x) j + n x j` are available on wires, so is
the relabelled ciphertext. -/
theorem has_flip {n : X → Fin 512 → Bit} {c : X → P.Ciphertext → Bit} (q : HasV W c) (t : HasV W fun x j => under (c x) j + n x j) : HasV W fun x => P.flip (n x) (c x)
  | inl i => q (inl i)
  | inr i => by
    simp only [Encryption.flip, Sum.elim_inr]
    cases e : Encryption.RelabelPositions.bitOf i with
    | none => exact q (inr i)
    | some j =>
      have h : ∃ i : P.Ct, Encryption.RelabelPositions.bitOf i = some j := ⟨i, e⟩
      simpa only [under, dite_eq_left h, Encryption.RelabelPositions.inj _ _ _ h.choose_spec e, Option.elim] using t j
/-- Relabel takes one gate for each bit of pkh. -/
theorem flip_cost {n : X → Fin 512 → Bit} {c : X → P.Ciphertext → Bit} (p : HasV W n) (q : HasV W c) : Cost 512 W (vec fun x => P.flip (n x) (c x)) :=
  ((Cost.vec (v := fun x j => under (c x) j + n x j) fun j => (has_under q j).op (· + ·) (p j)).bind (m := 0) fun _ up t => .done (has_flip (fun i => up (q i)) (hasV t)).vec).le (by rw [Nat.card_fin])
omit [P.RelabelPositions] in
/-- The input of the final hash consists of constants and of bits of the pre-key, the salt and the
digest, so it costs no gates. -/
theorem has_last {k : X → Bytes40} {σ : X → Fin 256 → Bit} {y : X → Fin 448 → Bit} (a : HasV W k) (s : HasV W σ) (t : HasV W y) : HasV W fun x => (finalInput (k x) (σ x) (y x) : HashInput lm → Bit) := by
  have b (j) : Has W fun x => bitAt (y x) j := by
    unfold bitAt; split
    · exact t _
    · exact .const _
  have counter (N : X → ℕ) (bits : ∀ j < 56, Has W fun x => if (N x).testBit j then 1 else 0) :
      HasV W fun x => hashInput (lm := lm) 20 (N x) (k x) (fun i => bitAt (y x) (lm + i))
        (Sum.elim (σ x) fun i => bitAt (y x) i) := by
    rintro (((i | i) | i) | i | i)
    · simp only [hashInput, Sum.elim_inl, prefixBits, Nat.add_comm 20, show 256 = 2 ^ 8 from rfl,
        Nat.testBit_two_pow_mul_add _ (show 20 < 2 ^ 8 by decide)]
      by_cases low : i.1 < 8 <;> simp only [low, ite_true, ite_false]
      exacts [.const _, bits _ (by omega)]
    exacts [a i, b _, s i, b _]
  unfold finalInput
  refine counter _ fun j inside => ?_
  simp only [fun x => testBit_toNumber x inside, (by decide : ∀ b : Bit, (if b = 1 then 1 else 0) = b)]
  exact b _
end ShannonKEM.Transform
