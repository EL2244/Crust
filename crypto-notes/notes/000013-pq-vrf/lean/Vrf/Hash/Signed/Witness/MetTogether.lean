import Vrf.Hash.Signed.Main
import Vrf.Hash.Clock.Main
import Vrf.Hash.Lottery.Main
import Vrf.Hash.Bias.Witness.Met
/-! # The premises of the signed lottery hold together -/
noncomputable section
namespace Vrf.Hash.Signed.Witness
open Classical Common Quantum Quantum.Textbook Clock Lottery
abbrev Labelled := (Str 32 × Str 16) × Short 64
variable (E : Half → Clock.Point (eights 13) Labelled ↪ Bytes) (ρ : Fin (2 ^ 36) → Half)
/-- The 2^36 owners of signing keys, whose public keys hold the lottery's key and the root. -/
abbrev owners : Side (Fin (2 ^ 36) → Node) Bytes :=
  signers (fun u => E (ρ u)) (fun y u => pure (y u)) fun k => (k.1, k.2 ⟨0, by decide⟩)
/-- Hashes, gives the hash as the beacon, takes the seed of owner 0 and the signing state of owner 1, and has owner 2 claim slot 0. -/
def takesBoth : Raider oneBeacon (owners E ρ) := fun _ => .ask (.inl (.inl [])) fun y => .ask (.inl (.inr (.inl (.beacon y)))) fun _ =>
  .ask (.inl (.inr (.inr 0))) fun _ => .ask (.inr (1, .steal)) fun _ =>
    .ask (.inl (.inr (.inl (.claim 2 ⟨0, by decide⟩ thousandth)))) fun r => .ret (r ≠ none)
/-- At 514 B, on byte strings and messages of up to 64 bytes: points are encoded under all salts, 2^36 owners cost the hashes of their
keys, an attacker with one hash and both kinds of corruption is counted, and a uniform beacon has μ = 2^-256. -/
theorem together : Nonempty (Hash.Point Node Node Draw ↪ Bytes) ∧ Nonempty (Half → Clock.Point (eights 13) Labelled ↪ Bytes) ∧
    (∀ E ρ, (∀ x, Nonempty ((owners E ρ).Reply x)) ∧ (owners E ρ).Costs (2 ^ 36 * (makes (eights 13) + 0)) (serves (eights 13)) ∧
      Side.Plays Sum.isLeft 0 0 1 1 (takesBoth E ρ)) ∧
    ∀ j y, pr ((unif Node).map fun b _ => b : PMF Beacons) (· j = y) ≤ 1 / 2 ^ 256 :=
  ⟨⟨⟨_, Lottery.encoded⟩⟩, ⟨fun r => (many_witnesses.2.1 _ 1 32 16 64 (fun _ => r) (by norm_num)).choose 0⟩,
    fun E ρ => ⟨replies _, lottery.1 _ _ _ _ _ _ _ 0 _ _ _ fun _ _ => trivial,
      (Delay.playsAll ..).1 _ 1 fun _ => by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩,
      fun _ => by repeat first | exact True.intro | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩⟩,
    fun j y => by rw [Bias.pr_map]; exact (Bias.Witness.point y).le⟩
/-- The same owners, who also show the seeds of their lotteries. -/
abbrev showing (f : Hash.Point Node Node Draw ↪ Bytes) : Side Unit Bytes := signers (fun u => E (ρ u))
  (fun _ _ => (ChainTree.scheme f oneBeacon.shape).keygen) fun y => (y.1.1, y.2 ⟨0, by decide⟩)
abbrev empty : Short 64 := ⟨[], Nat.zero_le _⟩
/-- Hashes, has owner 0 sign, and shows that signature beside two tickets for slot 0. -/
def forker (f) : (showing E ρ f).Player (fun _ : Bytes => Node)
    ((Key (eights 13) × Node × Beacons) × (Fin 2 → Unit × Claim oneBeacon (eights 13) (Short 64))) := fun i =>
  .ask (.inl []) fun y => .ask (.inr (0, .sign empty)) fun σ => .ret ((((i.2 0).1.1.1, ρ 0, (i.2 0).2), 0, fun _ => y), fun j =>
    ((), (⟨0, by decide⟩, thousandth, ![0, y] j, []), empty, σ.getD ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩, 0, []⟩))
/-- An attacker on forks with one hash and one request for a signature is counted. The game with corruption passes each hash on to
its oracle by one call, as the reduction asks. -/
theorem forkingAndPassing (f) : Side.Counts (fun _ => true) 1 1 (forker E ρ f) ∧ ∀ (account : Fin (2 ^ 36) → Node) x,
    let hash : Prog _ (Two (fun _ : Bytes => Node) (oneBeacon.Raid (2 ^ 36))) Node := .ask (.inl x) .ret
    Law.Calls Sum.isLeft hash 1 ∧ ∀ s, hash.serve (oneBeacon.raid f account).host s = (·, s) <$> call x :=
  ⟨fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩⟩
end Vrf.Hash.Signed.Witness
