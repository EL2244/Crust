import Vrf.Core.Statement.Table
import Quantum.Lift.Proof.Played
/-! # Members of the quantified types -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum

theorem inhabitants : Inhabitants := fun Q R n => by
  let V : Verifier Q R := ⟨Unit, Unit, Unit, Unit, fun _ _ _ => pure none⟩
  refine ⟨⟨⟨{ Pub := Unit, σ := Unit, Entry := Unit, Out := Unit, Act := Unit, Ans := fun _ => Unit, start := pure ((), ()),
              output := fun _ _ _ => pure none, act := fun _ _ s => pure ((), s), done := fun _ _ => true, opens := fun _ _ => True }⟩, ⟨V⟩,
    ⟨⟨V, Unit, Unit, Unit, pure ((), ()), fun _ _ _ => pure none, fun _ _ _ _ => pure ((none, ()), ())⟩⟩,
    ⟨⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure default, fun _ _ _ => pure none,
      fun _ => pure default, fun _ _ => pure default, fun _ _ => pure default, fun _ _ _ _ => pure default, fun _ _ _ => pure default⟩⟩,
    ⟨⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure default, fun _ _ => pure none, fun _ _ _ _ _ => pure default,
      fun _ _ _ _ => pure none⟩⟩,
    ⟨⟨V, Unit, Unit, Unit, Unit, Unit, Unit, pure default, id, fun _ _ _ _ => pure default, fun _ _ _ => pure default, fun _ => none,
      fun _ _ _ => pure default, fun _ _ _ _ _ => pure true, fun _ _ _ _ => pure none⟩⟩,
    fun _ _ _ => ⟨⟨fun _ _ => pure none, fun _ _ => trivial⟩⟩⟩,
    fun S => ⟨⟨fun _ => pure True⟩, fun α ⟨a⟩ => ⟨⟨fun _ => pure a⟩, ⟨fun _ _ => pure True⟩, fun q d h => ?_⟩, fun ⟨k⟩ r p => ⟨?_⟩⟩,
    fun S => ⟨fun _ => ⟨⟨fun _ _ => pure ∅, fun _ _ => trivial⟩⟩, fun _ => ⟨fun _ => pure fun _ => none⟩⟩, fun S => ⟨S.lasting 1⟩,
    fun _ => ⟨fun _ => pure ()⟩, fun _ => ⟨⟨fun _ _ _ => pure none, fun _ _ => True, fun _ _ => False, fun _ _ => False⟩⟩,
    fun S ⟨k⟩ ⟨p⟩ ⟨l⟩ => ⟨⟨Unit, Empty, Nothing, fun _ => .pure (), pure (fun _ => k, ()), fun x t => (·, t) <$> left (call x),
      fun _ _ _ _ _ t => pure ((p, l), t)⟩⟩⟩
  · exact ⟨⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun _ => .ret a⟩, by simp [Quantum.mass], fun _ => trivial⟩
  · exact { τ := Unit, Z := Empty, V := Nothing, ν := fun _ => .pure (), start := pure (k, ()),
            oracle := fun x t => (·, t) <$> left (left (call x)), defined := fun _ _ => pure true,
            agrees := fun a t => pure (S.done a (r a).some, t), act := fun a _ t => pure ((r a).some, t),
            peek := fun x _ => pure (p x).some, keeps := fun _ _ => rfl }
end Vrf.Core
