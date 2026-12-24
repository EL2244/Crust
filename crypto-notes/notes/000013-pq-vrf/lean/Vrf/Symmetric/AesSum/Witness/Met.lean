import Vrf.Symmetric.AesSum.Main
import Vrf.Symmetric.AesSum.Statement.Many
import Vrf.Symmetric.Sharp.Witness.Met
import Vrf.Symmetric.Quantum.Witness.Met
/-! # The premises hold together for an ideal cipher with keys and blocks of 128 bits -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Vrf.Core
open Common hiding right
open Sharp.Witness (visits calls_visits leaves_visits)
open Quantum.Witness (thenAsk thenAsk_counted thenAsk_calls)
/-- A classical player with a call of the cipher, a hash, a request, a guess and a listed key and value meets the budget of Theorem 4. A player
with one quantum query on the hashes under two owners' keys and a request meets that of the quantum bound for two users. There are four inputs. -/
def Joint : Prop := let C := idealAes 127 (Fin 4)
  Fintype.card C.X = 2 ^ 128 ∧ Fintype.card C.K = 2 ^ 128 ∧ (∀ k x, Law.Calls (fun _ => true) (C.enc k x) 1) ∧
  (∀ s, Law.Calls (fun _ => true) (C.base s) 1) ∧
  (let A : C.Sys.Player C.Word := fun pk =>
      visits ([0], 2, [0]) [.inl (.inl (0, true, 0)), .inl (.inr (pk, 0)), .inr (.output 0), .inr (.act (.inr (1, 0)))];
    C.Budget A 1 1 1 1 ∧ (∀ pk, Law.Calls C.ciphers (A pk) 1) ∧ ∀ pk, Leaves (·.1.length ≤ 1) (A pk)) ∧
  C.MeetsAll (1 + 1) (fun pk => thenAsk (fun i => .inl (.inr (pk i, 0))) (fun _ e => e.1 0) (.inr (.output (1, 0)))) 1 1 0 1 ∧
  work 1 1 (0 + 1 + 1) ≤ 2 ^ 128 / 16
theorem joint : Joint :=
  ⟨met.2.2.1.2.1, met.2.2.1.2.1, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => trivial,
    ⟨⟨fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl, fun _ => leaves_visits (by exact le_rfl) _⟩,
      fun _ => calls_visits le_rfl, fun _ => leaves_visits (by exact le_rfl) _⟩,
    ⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩, met.2.2.1.2.2.1⟩
end Vrf.Symmetric.AesSum.Witness
