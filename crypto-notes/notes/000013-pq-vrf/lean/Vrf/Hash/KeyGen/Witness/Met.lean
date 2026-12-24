import Vrf.Hash.KeyGen.Witness.Busy
/-! # The premises of the claim, and those inside the class, hold together -/
noncomputable section
namespace Vrf.Hash.KeyGen.Witness
open Classical Common Vrf.Core Vrf.Bounds
abbrev Pt := Point Table.Key Half ℕ
/-- The Merkle table of 2^20 slots. -/
abbrev table := Table.scheme (.refl Pt) 20
/-- The table meets the premises of `Claim` at σ = 2^30, with Q = 2σ messages at one slot. -/
theorem atClaim : ∃ C, C.Nonempty ∧ InClass table (fun i => (0, i)) () (fun _ => unif Node) (fun _ _ => False) C (fun _ y => y)
    (1 / 2 ^ 256) (2 * 2 ^ 30) (2 ^ 22) (2 ^ 22) (2 ^ 22) (2 ^ 30) := by
  simpa only [show 2 * 2 ^ 30 = 2 ^ 31 by norm_num] using Merkle.figures
/-- A hash that shows the secret in an output and is 0 elsewhere. -/
def flat : Pt → Node | .output _ _ _ x _ => Fin.append x (0 : Half) | _ => 0
theorem climb_flat (l c p) : climb (Table.par (M := Id) flat) l c 0 p = 0 := by
  induction p generalizing l c with
  | nil => rfl
  | cons s p ih => rw [climb]; split <;> exact ih ..
theorem accepts_flat (x : Half) : ∃ V, Can flat (noted (table.verify 0 (0, 0) (x, List.replicate 20 0))) (some (Fin.append x (0 : Half)), V) := by
  obtain ⟨⟨y, V⟩, c⟩ := can_some flat (noted (table.verify 0 (0, 0) (x, List.replicate 20 0)))
  obtain ⟨a, -⟩ := Table.sim_verify (Merkle.logs (.refl Pt) flat) (Merkle.logs_oracle flat) 20 0 0 0 (x, List.replicate 20 0)
    (fun _ => none) _ (fun _ _ h => nomatch h) c
  rw [show (Table.verify _ 20 0 0 0 _ : Log _ _).1 = _ from Table.sim_verify (Sim.value _) (fun _ => rfl) 20 .., Table.verify_eq] at a
  erw [if_pos ((Table.opens_iff flat 20 0 0 (x, _)).2 ⟨List.length_replicate, climb_flat 0 0 _⟩)] at a
  exact ⟨V, (show y = _ from a) ▸ c⟩
/-- Each scheme has runs of key generation, of i proofs in turn and of one more check. Under a hash with collisions the table
accepts two outputs for an honest key. -/
theorem runs : (∀ (P : Type) (Y : P → Type) (S : Scheme P Y) x a H i, ∃ pk k₀ k b, Can H S.keygen (pk, k₀) ∧
      Can H (replay S x a pk k₀ i) k ∧ Can H (S.fails true pk (k₀, k) (x i) a) b) ∧
    ∃ pk k z π π' y y' V V', Can flat table.keygen (pk, k) ∧ Can flat (noted (table.verify pk z π)) (some y, V) ∧
      Can flat (noted (table.verify pk z π')) (some y', V') ∧ y ≠ y' := by
  refine ⟨fun P Y S x a H i => ?_, ?_⟩
  · obtain ⟨⟨pk, k₀⟩, u⟩ := can_some H S.keygen
    obtain ⟨k, v⟩ := can_some H (replay S x a pk k₀ i)
    obtain ⟨b, w⟩ := can_some H (S.fails true pk (k₀, k) (x i) a)
    exact ⟨pk, k₀, k, b, u, v, w⟩
  obtain ⟨V, u⟩ := accepts_flat 0
  obtain ⟨V', v⟩ := accepts_flat 1
  refine ⟨0, 0, _, _, _, _, _, V, V', ?_, u, v, fun h => absurd (congrFun h 0) (by decide)⟩
  refine can_bind.2 ⟨0, (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, can_pure.2 rfl⟩, can_bind.2 ⟨0, ?_, can_pure.2 rfl⟩⟩
  refine (Merkle.can_iff (Table.sim_key (Sim.fixed flat) (H := oracle (.refl Pt)) (H' := flat) (fun _ => rfl) 20 0)).2 (funext fun i => ?_)
  refine Fin.addCases (m := 16) (n := 32) (fun i => ?_) (fun i => ?_) i
  · exact (Fin.append_left (cut 16 (0 : Node)) _ i).symm
  · exact (Fin.append_right (cut 16 (0 : Node)) (0 : Node) i).symm
/-- So does the table whose prover and verifier toss coins. -/
theorem busyRuns : ∃ pk k z π π' y y' V V', Can flat (Busy.busy table).keygen (pk, k) ∧
    Can flat (noted ((Busy.busy table).verify pk z π)) (some y, V) ∧ Can flat (noted ((Busy.busy table).verify pk z π')) (some y', V') ∧ y ≠ y' := by
  obtain ⟨pk, k, z, π, π', y, y', V, V', a, b, c, d⟩ := runs.2
  have lift {π r} (h : Can flat (noted (table.verify pk z π)) r) : Can flat (noted ((Busy.busy table).verify pk z (π, [true]))) r :=
    (PMF.mem_support_bind_iff ..).2 ⟨false, PMF.mem_support_uniformOfFintype _,
      show Can flat (noted (if [true] = [] ∧ false then pure none else table.verify pk z π)) r by rwa [if_neg (by simp)]⟩
  exact ⟨pk, (k, []), z, _, _, y, y', V, V', can_map.2 ⟨_, a, rfl⟩, lift b, lift c, d⟩
end Vrf.Hash.KeyGen.Witness
