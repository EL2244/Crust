import Vrf.Transparency.Witness.Planted
/-! # Pins of the gate: what an intruder is served -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Witness.Planting
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Fintype
variable {Key S F : Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm F)
/-- An old key plants nothing after a rotation, whenever it was stolen. The new key plants two values. -/
def later : In Key S F := do
  let _ ← call (Sum.inl (Call.steal 0))
  let _ ← call (Sum.inl Call.rotate)
  let v₀ : Option F ← call (Sum.inr 0)
  let _ ← call (Sum.inl (Call.steal 0))
  let v₁ : Option F ← call (Sum.inr 0)
  let _ ← call (Sum.inl (Call.steal 1))
  let v₂ : Option F ← call (Sum.inr 0)
  let v₃ : Option F ← call (Sum.inr 1)
  pure (v₀ = none ∧ v₁ = none ∧ v₂.isSome ∧ v₃.isSome)
/-- A value is planted beside an inserted input. Both are carried, and then a challenge and a lookup with its proof are served. -/
def mixed : In Key S F := do
  let y : Option F ← call (Sum.inl (Call.insert true))
  let _ ← call (Sum.inl (Call.steal 0))
  let u : F ← call (Sum.inl (Call.pass (Sum.inl (Sum.inr true))))
  let v : Option F ← call (Sum.inr (u + 1))
  let r : Option (Pub S F × List (F × F) × List (Option Bool)) ← call (Sum.inl Call.rotate)
  let z : Option F ← call (Sum.inl (Call.challenge false false))
  let a : Option (Pub S F × List F × Option Bool) ← call (Sum.inl (Call.lookup [true]))
  pure (z.isSome ∧ ∃ p y₀ y₁ v₀ v₁, y = some y₀ ∧ v = some v₀ ∧ r = some (p, [(y₀, y₁), (v₀, v₁)], [some false]) ∧
    a = some (p, [y₁], some false))
attribute [local simp] chance sown Random.pr_world Intruder.gated gate run front Labelling.real Labelling.realBack Labelling.key
  Toy.mute out_seq lawWith_call mean_hash Random.mean_left Function.update_apply serve_ite map_eq_pure_bind
attribute [-simp] bind_pure_comp map_pure
set_option maxHeartbeats 1600000 in
theorem gate_serves (b : Bool) : chance E ((later (S := S)).gated True) b = 1 ∧ chance E ((mixed (S := S)).gated True) b = 1 := by
  constructor
  · simp [later]
  · cases b <;> simp [mixed, mean_lawWith_seq, mean_lawWith_call_seq]
end Vrf.Transparency.Witness.Planting
