import Vrf.Hash.Audit.Statement.Secrecy
/-! # Pin: what the claim on both salts covers -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core
/-- The claim on both salts covers each setting of corruption and each family of tags. -/
def Salts : Prop := ∀ (k : Kind) (n : ℕ) (P : ∀ {X : Type} {S : System X (Nodes X)} [Fintype S.Out] [Nonempty S.Out], S.Sim → Prop),
  BothSalts k n P ↔ ∀ (X Msg T : Type) corrupt,
    (∀ (e : Pt k Half Msg ↪ X) (pick : T → Half × Half → _), (∀ r, Function.Injective (pick · r)) →
      P (S := crowd e (fun _ => sample (unif Half)) pick n corrupt) (Secret.layout e _ pick (cut 16 ·) false n corrupt).sim) ∧
    ∀ (e : Pt k Node Msg ↪ X) (pick : T → Node × Half → _), (∀ r, Function.Injective (pick · r)) →
      P (S := crowd e (fun v => oracle e (.heads v)) pick n corrupt) (Secret.layout e _ pick id true n corrupt).sim
theorem wired : Salts := fun _ _ _ => .rfl
end Vrf.Hash.Audit.Witness
