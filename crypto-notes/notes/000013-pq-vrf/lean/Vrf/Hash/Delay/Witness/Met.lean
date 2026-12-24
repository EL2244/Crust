import Vrf.Hash.Delay.Witness.Pins
import Vrf.Hash.Secrecy.Proof.Table
import Vrf.Hash.Secrecy.Proof.Chain
import Vrf.Hash.ChainTree.Proof.Bytes
/-! # The premises on calm values hold together -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Secrecy
/-- The byte map of tables. -/
def tableBytes : Point Hash.Table.Key Half Bytes ↪ Bytes := ⟨Point.bytes, fun x y => (separated 48 16 x y).1⟩
/-- 2^40 Merkle tables of 2^20 slots, with corruption, where equal salts are not counted as a coincidence. -/
abbrev tables := Secrecy.Table.layout tableBytes 20 (2 ^ 40) true false
/-- The attacker hashes a string and asks for a proof. -/
def asker : (Secrecy.Table.system tableBytes 20 (2 ^ 40) true).Player Prop := fun _ =>
  .ask (.inl []) fun y => .ask (.inr (.act (.prove 0 (0, []) ()))) fun π => .ret (π.1.map (·.2.headD 0) = some y)
/-- At these sizes values coincide with chance at most 2^-133, points are hidden at 2^-128 where the salts differ, the layout fits, and
the attacker is counted, alone and in the game's code. The δ of `Ok`, which these bounds do not read, is 1. -/
theorem calm : tables.F.Ok (1 / 2 ^ 133) 1 ∧ tables.F.Hidden (fun v => Apart (tables.pub v)) (1 / 2 ^ 128) ∧ tables.Fits ∧
    Plays Sum.isLeft 0 0 1 asker ∧ Qrom.Counted Call.still Call.asks 1 0 0 1 (tables.code.run asker ()) := by
  have p : Plays Sum.isLeft 0 0 1 asker := (playsAll ..).1 _ 1 fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ⟨Secrecy.Table.ok_of (by decide) (Secrecy.Table.rare_loose.trans (by rw [pow_succ 2 256]; norm_num)) ⟨zero_le_one, fun _ _ _ => pr_le_one ..⟩,
    Secrecy.Table.hidden (by decide) (by norm_num), Secrecy.Table.fits true, p, tables.counted p⟩
/-- 2^40 chain trees of 1,024 chains of length 1,024, at the byte map and with corruption. -/
abbrev trees := chainLayout (⟨Point.bytes, fun x y => (separated 32 32 x y).1⟩ : Point Node Node Bytes ↪ Bytes)
  ⟨10, 1024, by decide, by decide⟩ (2 ^ 40) true
/-- They meet the premises of `Delays` and `Simulated`, with ε = 2^-136 and δ = 2^-196. -/
theorem hidden : trees.F.Ok (1 / 2 ^ 136) (1 / 2 ^ 196) ∧ trees.Fits := by
  have h : trees.F.Ok _ (1 / 2 ^ 196) := family_ok oneSeed_sound (M := 2 ^ 10 * (1024 + 2) + 1) (by simp [add_comm]) (by norm_num) (by norm_num)
  exact ⟨{ h with rare := h.rare.trans (by rw [pow_succ 2 256]; norm_num) }, chain_fits true⟩
end Vrf.Hash.Delay.Witness
