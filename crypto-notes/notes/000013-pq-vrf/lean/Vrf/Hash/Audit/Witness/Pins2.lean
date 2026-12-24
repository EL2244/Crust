import Vrf.Hash.Audit.Statement.Scheme
/-! # Pins: the verdicts of SM-TCR and of a fork -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core
/-- A win in SM-TCR needs targets with different tweaks, and a second input under the tweak of a target. -/
def Tweaks : Prop := ∀ (Q Par T In N : Type) (R : Q → Type) [Fintype Par] [Nonempty Par] (Th : Par → T → In → Prog Q R N) a P l b,
  (challenge Th).last a (P, l, b) = (l.lookup a.1).elim (pure False) fun x => do
    pure ((l.map Prod.fst).Nodup ∧ a.2 ≠ x ∧ (← Th P a.1 a.2) = (← Th P a.1 x))
/-- A fork is two accepted proofs that differ, in the secret or in the path alone. -/
def Differ : Prop := ∀ (X Salt Msg : Type) k (H : Pt k Salt Msg → Prog X (Nodes X) Node) pk p π π', forked H pk (p, π, π') = do
  let a ← opens H pk p π; let b ← opens H pk p π'; pure (a ∧ b ∧ π ≠ π')
theorem differ : Differ := fun _ _ _ _ _ _ _ _ _ => rfl
theorem tweaks : Tweaks := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
end Vrf.Hash.Audit.Witness
