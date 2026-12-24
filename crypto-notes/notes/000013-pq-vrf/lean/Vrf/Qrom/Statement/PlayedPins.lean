import Vrf.Qrom.Statement.Played
/-! # Instances that read the range of Aside and Besides -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum

/-- Aside at two private points beside an oracle with infinitely many answers, and at infinitely many private points beside an oracle of bits.
All counts are kept, and the private oracles are random. -/
def AsideAt : Prop := ∀ (α : Type) (j q d h : ℕ),
  (∀ ν (p : Unit → Prog (Unit ⊕ Bool) (Two (fun _ => ℕ) fun _ => ℕ) α), Played (Sum.elim all all) (Sum.elim all fun _ => false) j q d h p →
    Played all all j q d h fun i => Prod.fst <$> (p i).serve (keeps ν) fun _ => none) ∧
  ∀ ν (p : Prog (Unit ⊕ ℕ) (Two (fun _ => Bool) fun _ => ℕ) α), Counted (Sum.elim all all) (Sum.elim all fun _ => false) j q d h p →
    Counted all all j q d h (aside ν p)
/-- Besides at two families with other laws: a point on the left is drawn from ν and kept, and one on the right is drawn from ν'. -/
def BesidesAt : Prop := ∀ ν ν' : PMF ℕ,
  (Core.beside (.random fun _ : Unit => ν) (.random fun _ : Unit => ν')).law (.ask (.inl ()) fun a => .ask (.inr ()) fun b =>
    .ask (.inl ()) fun c => .ret (a, b, c)) = ν.bind fun a => ν'.map fun b => (a, b, a)
end Vrf.Qrom
