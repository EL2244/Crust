import Vrf.Ring.Statement.Figures
import Vrf.Ring.Statement.Called
/-! # Pins for the tables that reductions keep, and for the reduction to the model's hashes -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Math
/-- Pin: a table answers an old call as before, and a new one with a uniform value. -/
theorem lookup_pin {Q A B : Type} {R : Q → Type} [Fintype B] [Nonempty B] (a : A) (T : A → Option B) :
    lookup (R := R) a T = (T a).elim ((fun b => (b, update T a (some b))) <$> sample (unif B)) fun b => pure (b, T) := by
  rw [lookup]; cases T a <;> rfl
/-- Pin: a call of the code is answered from the model's block and a spare part, and a member's proof only gains its tag. -/
theorem back_pin {W : Ideal.World} {K X M V T Q : Type} {R : Q → Type} (S : Scheme W K X M V) (β : Blocks S.RZ) (tag : _ → _ → Prog _ _ T)
    {U : ℕ} (i : Fin U) (root p x m y) (h : (z : S.Z) → Prog Q R (S.RZ z)) :
    β.back y = (up (β.model y.1) >>= fun a => .ask (.inr y.1) fun e => .ret ((β.split y.1).symm (a, e) y.2)) ∧
    β.backBy h y = (β.back y).via (fun | .inl z => up (h z) | .inr b => .ask (.inr b) .ret) ∧
    S.recutAsk β tag (.prove i root p x m) = up (.ask (.prove i root p x m) fun r : Option (V × Option S.Pf) =>
      r.elim (pure none) fun r => r.2.elim (pure (some (r.1, none))) fun π => S.base (up (S.inst ⟨root, x, m, r.1⟩).prog) >>= fun c =>
        (fun t => some (r.1, some (π, t))) <$> S.base (Nizk.own (tag (⟨root, x, m, r.1⟩, c) π))) :=
  ⟨rfl, congrArg (Prog.via · _) (funext fun | .inl _ => rfl | .inr _ => rfl),
    congrArg (fun k => up (Prog.ask _ k)) (funext fun | none => rfl | some (_, none) => rfl | some (_, some _) => rfl)⟩
end Vrf.Ring.Witness
