import WalkPrivacy.MachineDefs
import WalkPrivacy.StrayFormTestDefs
/-! Tests for 𝓜 on the toy ledger. -/
noncomputable section
namespace WalkPrivacy
open Reproofs Law NodeHiding PrunedLedger
/-- Check is sound, with the branch: τ has a preimage, or all forms with pairs have witnesses -/
def Sound {U Tau Td} (P : Params) (S : Scheme ℕ) (H : Hash ℕ) (Fn : Td → Tau) (τ : Tau) (m : Pair U) : Prop :=
  (∃ td, Fn td = τ) ∨ ∀ Y ∈ m.chains.flatten.flatten, Y.pairs ≠ [] → ∃ W : WForm, W.toForm = Y ∧ Wits P S H W
namespace WalletModelTests
open PrunedLedger.ToySizeRuns
/-- fixed moves, then output 1 -/
def play {Ans : Type} : List (Pair 2) → AdvB 2 Unit Ans | [] => .out true | m :: l => .move m () fun _ _ => play l
def sk (a : Fin 2) : Fin 2000 := if a = 0 then 1000 else 1002
def coins : World.Coins Unit (Fin 2000) Unit Unit 2000 9 := (((), id, ()), fun _ => ())
def env (G : Hash ℕ) : Env 2 ℕ := ⟨G, fun a => sk a, fun i => (2 * i + 1) % 2000, fun a => keys G S (sk a)⟩
/-- nullifiers of one epoch collide -/
def HEpoch : Hash ℕ := fun t a => if t = .nf then 5 + a.getLastD 0 else H t a
/-- the toy moves, then a test of credit on a chain that holds W alone; no prover, τ without preimage -/
def world (W : WForm) : World 2 9 Unit Empty Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  ⟨fun _ => ⟨fun _ _ => True, 0, 0, fun _ _ => none⟩, 0, fun _ _ _ => True, 0, ret (), 0, nofun, nofun,
    fun _ => play (StrayFormTests.moves.reverse ++ [.credit fun s => (1, if s then 2 else 5, .change 0 1, [[W.toForm]])])⟩
/-- tables are good for the form of W only, and dec gives W -/
def ext (W : WForm) : Ext 2 (World.Coins Unit (Fin 2000) Unit Unit 2000 9) Unit Empty Unit Unit Empty :=
  ⟨0, fun _ _ _ Y _ => Y = W.toForm, fun _ _ _ _ _ => .inl W, nofun⟩
end WalletModelTests
end WalkPrivacy
