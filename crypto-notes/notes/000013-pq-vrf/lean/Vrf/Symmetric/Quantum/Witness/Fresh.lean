import Vrf.Symmetric.Quantum.Witness.Controls
import Vrf.Symmetric.Statement.NamedQuantum
/-! # The premises for named hashes hold with fresh coins -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right
abbrev sent : Sizes := 
  { Salt := Bits (Fin 256), Sent := Bits (Fin 256), D := Bits (Fin 256), Key := Unit, counters := 2 ^ 32, num := 2 ^ 48 / 9, den := 2 ^ 64,
    covers := true, binds := false }
abbrev freshForm := lean (Bits (Fin 256)) (Crt.even 9 112) 136 sent .fresh 0
/-- With 256 fresh bits for each proof, the premises of Named hold for a player that calls the permutation and asks for a proof.
Two of 2^64 proofs meet in a salt with chance below 2^-54 at the work 2^100. -/
def Fresh : Prop := freshForm.co.Unkeyed ∧ freshForm.G.Exact ∧ Finite (Pt (S := freshForm.S) freshForm.R freshForm.X) ∧ sent.covers ∧
  meet freshForm.sa freshForm.co (2 ^ 64) (2 ^ 100) < 1 / 2 ^ 54 ∧
  let S := (named (Bits (Fin 256)) (Crt.even 9 112) 136 sent .fresh).outputs Cipher.Dg
  Calling.Meets (S := S) (fun _ => right (call (true, 0)) >>= fun _ =>
    (·.1.isSome) <$> left (right (call (R := S.Reply) (.act (.prove 0 0 ()))))) 0 0 1 1
theorem fresh : Fresh := by
  have : Finite freshForm.R.St := .of_injective (fun s : St (Bits (Fin 256)) => (s.pk, s.x, s.y, s.d, s.h, s.e)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by
    cases e; rfl
  have : Finite freshForm.R.M0 := inferInstanceAs (Finite Unit)
  have : Finite freshForm.R.Msg := inferInstanceAs (Finite Unit)
  refine ⟨trivial, Crt.exact_9_112, finite_pt, rfl, ?_, fun _ => (Counted.classical (by
    exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)).mono zero_le_one le_rfl le_rfl le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have c : (Fintype.card (Bits (Fin 256)) : ℝ) = 2 ^ 256 := by simp; norm_num
  show (2 ^ 64) ^ 2 / 2 / (Fintype.card (Bits (Fin 256)) : ℝ) + (2 ^ 100) ^ 2 / (Fintype.card (Bits (Fin 256)) : ℝ) < _
  rw [c]; norm_num
end Vrf.Symmetric.Quantum.Witness
