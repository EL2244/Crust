import Run.Domain
import Standards.Rfc3526

/-! A group is given by its id. -/
namespace Run.Rfc3526
open Standards Standards.Rfc3526 Run.Domain

instance (s e) : Decidable (RecommendedExponent s e) := by unfold RecommendedExponent; infer_instance

def ops : List Op := [
  op "group" do
    let id ← nat
    let (G, _) ← estimates.find? (·.1.id = id)
    pure [.int G.bits, .int G.prime.toNat, .int G.generator],
  op "estimates" do
    let id ← nat
    let (_, a, b) ← estimates.find? (·.1.id = id)
    pure [.int a.strength, .int a.exponent, .int b.strength, .int b.exponent],
  op "exponent" do pure [truth (RecommendedExponent (← nat) (← nat))],
  op "ids" (pure (estimates.map fun (G, _) => .int G.id))]

end Run.Rfc3526
