import Vrf.Hash.Audit.Witness.Late
import Vrf.Hash.Audit.Witness.Met
import Vrf.Hash.Audit.Many
/-! # The premises on many registrations and on bias at 2^20 slots hold together -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum.Textbook (pr)
abbrev tables : Kind := .table 20 (by decide)
/-- Hashes, registers the hash as each head under two salts of its own, and names the older key. -/
def registersTwice : Owner Bytes tables Half (ℕ × Fork tables) := fun _ => .ask (.inl []) fun y => .ask (.inr (0, fun _ => y)) fun s =>
  .ask (.inr (1, fun _ => y)) fun _ => .ret (1, (0, 0), (s, []), (0, []))
/-- Hashes, shows the hash as each head, and shows one proof. -/
def showsHeads (m : ℕ) : Prog Bytes (Nodes Bytes) (Str tables.own × tables.Heads × Claims tables (Short m) 1) :=
  .ask [] fun y => .ret (0, fun _ => y, fun _ => (((0, 0), ⟨[], Nat.zero_le _⟩), 0, []))
/-- Gets the beacon, hashes, registers the cut hash as each root, and shows one proof. -/
def beforeDeadline (m : ℕ) : Timed.Owner Bytes Node Node Node (Str 24) (Timed.Claims Node Half (Str 24) (Short m) 20 1) := fun _ =>
  .ask (.inr .beacon) fun _ => .ask (.inl []) fun y => .ask (.inr (.register fun _ => cut 24 y)) fun _ =>
    .ret (0, fun _ => ((0, ⟨[], Nat.zero_le _⟩), 0, []))
/-- At 2^20 slots, on byte strings: an owner with one hash and two registrations is counted. A list of chance at most 2^-128 is
wanted beside an owner with one hash, under a hashed salt and under a deadline with nodes of 192 bits. -/
theorem registered : (Law.Calls Sum.isLeft (registersTwice ()) 1 ∧ Law.Calls Sum.isRight (registersTwice ()) 2) ∧
    ∀ (m : ℕ) (_ : DecidableEq (tables.Pos × Short m)) (_ : DecidableEq (Timed.Input 20 (Short m)))
      (i : tables.Pos × Short m) (j : Timed.Input 20 (Short m)),
      ((¬ zeros i [] ∧ pr (unif (tables.Pos × Short m → Node)) (Bias.Meets (zeros i)) ≤ 1 / 2 ^ 128) ∧
        Law.Calls All (showsHeads m) 1) ∧
      (¬ zeros j [] ∧ pr (unif (Timed.Input 20 (Short m) → Node)) (Bias.Meets (zeros j)) ≤ 1 / 2 ^ 128) ∧
        Spread (unif Node) (1 / 2 ^ 192) ∧ Spread ((unif Node).map (cut 24 ·)) (1 / 2 ^ 192) ∧
        Law.Calls Sum.isLeft (beforeDeadline m ()) 1 :=
  ⟨⟨by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩,
    by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩⟩,
    fun _ _ _ i j => ⟨⟨zeros_le i, le_rfl, fun _ => trivial⟩, zeros_le j, sized.2.1.1, sized.2.1.2,
      by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩⟩⟩
end Vrf.Hash.Audit.Witness
