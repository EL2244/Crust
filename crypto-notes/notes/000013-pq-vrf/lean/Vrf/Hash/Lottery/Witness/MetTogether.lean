import Vrf.Hash.Lottery.Witness.Met
import Vrf.Hash.Bias.Witness.Met
import Common.Hops.Witness.Attackers
/-! # The premises on corruption and on beacons in turn hold together -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Terms
/-- Hashes a point, gives the hash as the first beacon, corrupts owner 0, and has owner 1 claim slot 0. -/
def seizes : eightChains.Raider (2 ^ 40) Pt := fun _ => .ask (.inl (.step 0)) fun y => .ask (.inr (.inl (.beacon y))) fun _ =>
  .ask (.inr (.inr 0)) fun _ => .ask (.inr (.inl (.claim 1 ⟨0, by decide⟩ thousandth))) fun r => .ret (r ≠ none)
/-- Hashes a point, names the hash as the key of seat 0, waits for two beacons, and shows a ticket for slot 1. -/
def enters : Bias.Owner Pt Node (Post (2 ^ 40) Unit) Node (Fin 1 → Fin (2 ^ 40) × eightChains.Claim) :=
  .ask (.inl (.step 0)) fun y => .ask (.inr (fun i => if i = 0 then some (y, 0) else none, ())) fun _ => .ask (.inr (fun _ => none, ())) fun b =>
    .ret fun _ => (0, ⟨1, by decide⟩, thousandth, b, [])
/-- In the third row, with 2^40 owners or seats: an attacker with one hash, a beacon, a corruption and a claim is counted. Uniform
beacons have μ = 2^-256, beside an owner with one hash and two messages. The row allows the rate 1/1000. -/
theorem raidsAndTurns : Delay.Plays Sum.isLeft 0 0 1 seizes ∧
    ((∀ (h : History (Post (2 ^ 40) Unit) Node) (c : Post (2 ^ 40) Unit) b, pr ((fun _ _ => unif Node) h c) (· = b) ≤ 1 / 2 ^ 256) ∧
      Law.Calls Sum.isLeft enters 1) ∧ eightChains.allows thousandth :=
  ⟨(Delay.playsAll ..).1 _ 1 fun _ => by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩,
    ⟨fun _ _ b => (Bias.Witness.point b).le, by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩⟩, by decide⟩
/-- With one quantum query more, both attackers meet the quantum budgets. -/
theorem raidsAndTurnsQuantum : (∃ A : Attacker _ _ _ _, Delay.Plays Sum.isLeft 1 1 1 A.shadow ∧ (∀ d h, ¬ A.Caps Sum.isLeft 1 0 d h) ∧
      ∀ i, A.shadow i = .ask (.inl (.step 1)) fun _ => seizes i) ∧
    ∃ A : Attacker Unit _ _ _, A.Caps Sum.isLeft 1 1 1 1 ∧ (∀ d h, ¬ A.Caps Sum.isLeft 1 0 d h) ∧
      A.shadow () = .ask (.inl (.step 1)) fun _ => enters := by
  obtain ⟨A, a, e, n, -⟩ := Hop.Witness.slot _ _ _ _ Sum.isLeft seizes 1 (.inl (.step 1)) rfl fun _ =>
    by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  obtain ⟨B, b, f, m, -⟩ := Hop.Witness.slot Unit _ _ _ Sum.isLeft (fun _ => enters) 1 (.inl (.step 1)) rfl fun _ => raidsAndTurns.2.1.2
  exact ⟨⟨A, (Delay.playsAll ..).2 A _ _ _ a, n ⟨0⟩, e⟩, B, b, m ⟨()⟩, f ()⟩
end Vrf.Hash.Lottery.Witness
