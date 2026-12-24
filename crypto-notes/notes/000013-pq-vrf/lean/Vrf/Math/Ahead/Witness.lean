import Vrf.Math.Ahead.Early
/-! # What the oracle with points drawn ahead answers -/
noncomputable section
namespace Vrf.Ahead
open Classical Common

/-- The draw ahead is uniform. Points of e are read from it and leave the table as it was, other points go to the random
oracle, and if e lists all points the oracle is the fixed function. -/
def Pins : Prop := ∀ (P X Y α : Type) [Fintype Y] [Nonempty Y] (e : P ↪ X) (g : P → Y) (T : Tbl X Y),
  U Y = unif Y ∧ (∀ p, split e g (e p) T = .pure (g p, T)) ∧
  (∀ x, x ∉ Set.range e → split e g x T = (Env.random fun _ => unif Y).answer x T) ∧
  ∀ (f : X → Y) (p : Prog X (fun _ => Y) α), (lawWith (split (.refl X) f) p T).map Prod.fst = fixed f p
theorem pins : Pins := fun P X Y α _ _ e g T => by
  refine ⟨U_eq Y, fun p => split_at e g p T, fun x n => dif_neg n, fun f p => ?_⟩
  induction p with
  | ret a => exact PMF.pure_map ..
  | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext ih))
  | ask x k ih => rw [lawWith, show split (.refl X) f x T = _ from split_at (.refl X) f x T, PMF.pure_bind]; exact ih _
end Vrf.Ahead
