import Vrf.Hash.ChainTree.Witness.Controls
import Vrf.Hash.ChainTree.Statement.Figures
/-! # Pins: the predicates that the hash-based schemes share -/
noncomputable section
namespace Vrf.Hash.ChainTree.Witness
open Classical Common Quantum Vrf.Core
/-- `Rare` and `Adds` hold both of their halves, which the controls test one by one. -/
def Joint : Prop :=
  (∀ (Q α : Type) (R : Q → Type) (win : (Unit → Prog Q R α) → ℝ) o n, Rare win o n ↔ RareCalls win o n ∧ RareQueries win o n) ∧
  ∀ (Q G α β : Type) (R : Q → Type) (RG : G → Type) (c : Code Unit R α Unit RG β) o o' n,
    Adds c o o' n ↔ AddsCalls c o o' n ∧ AddsQueries c o o' n
/-- The figures bind each game of the list, for programs and for quantum adversaries. The broken verifier misses them. -/
def Figured : Prop := (∀ (X α : Type) (w : (Unit → Prog X (Nodes X) α) → ℝ) l (n : ℕ), TwoProofs (w :: l) n ↔
    ((∀ A (q : ℕ), Law.Calls All (A ()) q → w A ≤ (q + n : ℝ) ^ 2 / 2 ^ 257) ∧
      ∀ (A : Attacker ..) (q d c : ℕ), A.Caps All 1 q d c → d ≤ q → w A.shadow ≤ 8 * (q + c + n : ℝ) ^ 3 / 2 ^ 256) ∧ TwoProofs l n) ∧
  ¬ TwoProofs [unordered.forks (rom _)] (2 ^ 100)
/-- A collision has two different points with one hash, so an injective hash has none. -/
def Collision : Prop := ∀ (P N : Type) (g : P → N), (∀ a b, Collides g (a, b) ↔ a ≠ b ∧ g a = g b) ∧
  (Function.Injective g ↔ ∀ u, ¬ Collides g u)

theorem wired : Joint ∧ Figured ∧ Collision := by
  refine ⟨⟨fun _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ _ _ _ _ _ => .rfl⟩, ⟨fun _ _ _ _ _ => List.forall_mem_cons, fun h => ?_⟩,
    fun _ _ _ => ⟨fun _ _ => .rfl, fun i u c => c.1 (i c.2), fun h a b e => by_contra fun n => h (a, b) ⟨n, e⟩⟩⟩
  exact absurd (forked.trans ((h _ (.head _)).1 swaps 3 calls_swaps)) (by rw [pow_succ 2 256]; norm_num [birthday])
end Vrf.Hash.ChainTree.Witness
