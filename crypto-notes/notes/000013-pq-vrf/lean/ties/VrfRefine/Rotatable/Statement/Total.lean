import VrfRefine.Rotatable.Statement.Failures
/-! # Rotations on inputs that do not fit -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Common (Bytes)
variable {cap : ℕ} {long : Bool}

/-- A rule that gives the messages of the sumcheck. -/
abbrev Rule (h : Builds long) := ∀ e, Shard e → Bits (Empty ⊕ Task.Tail (keys long) Bool Empty) → (shards h e).rel.Say
/-- The model's proveRotation with the messages left free. -/
def proveBy (h : Builds long) (say : Rule h) (old new : Key long × Pub) (y y' : List F320) (coins : ℕ → Word 128) :
    Run cap (Option Bytes) := sized old.2 new.2 y y' (pure none) fun e s =>
  let w : Bits (Empty ⊕ Task.Tail (keys long) Bool Empty) := Sum.elim 0 fun
    | .inl (b, a) => (keys long).fill (cond b s.even s.odd) (if b = old.2.odd then new.1 else old.1) a
    | .inr (a, _) => nomatch a
  Option.map (shard h e).encode <$> ((shard h e).ops coins).prove (s, say e s w) w
/-- With the model's messages it is proveRotation. -/
def ProvesBy : Prop := ∀ cap long (h : Builds long), proveBy (cap := cap) h (fun e s => (shards h e).say s) = proveRotation h
structure Total (g : Table cap) [X : Ext] (long : Bool) : Prop where
  /-- On all lists, true or not, the prover returns the model's proof for some messages of the sumcheck. -/
  prove : ∀ (h : Builds long) (G : Type) I (s s' : G) b old new k k' r₀ r y y', IsSecret g long old k → IsSecret g long new k' →
    rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r →
    b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21)) → Draws I s b s' →
    (do let (π, r', t) ← rotation.Rotator.prove I r y y' s; let π ← written rotation.RotationProof.to_bytes π; ok (π, r', t))
      ⦃ π r' t => (∃ say, π = val g (proveBy h say k k' (y.val.map lab) (y'.val.map lab) (coins b))) ∧ Keeps r₀ r' ∧ (π ≠ none → t = s') ⦄
  /-- Lists whose lengths fit no shard are refused before the generator is called. -/
  lengths : ∀ (G : Type) I (s : G) old new k k' r₀ r (y y' : Slice keys.Label), IsSecret g long old k → IsSecret g long new k' →
    rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r →
    (∀ e ≤ 5, y.val.length ≠ 2 ^ (15 + e) ∨ y'.val.length ≠ 2 ^ (15 + e)) →
    rotation.Rotator.prove I r y y' s ⦃ π r' t => opt π = none ∧ r' = r ∧ t = s ⦄
  sizes : ∀ old new k k', IsSecret g long old k → IsSecret g (!long) new k' → rotation.Rotator.impl.new old new ⦃ r => opt r = none ⦄
  /-- A proof that was parsed for the other size of key is refused, and so is one for another number of rows. -/
  parsed : ∀ old new p p' y y' π, IsPub g long old p → IsPub g long new p' → checked (rotation.Rotation.new old new)
    (fun r => .Ok <$> checked (rotation.RotationProof.from_bytes (size !long) π) (rotation.Rotation.verify r y y')) ⦃ r => r.join = none ⦄
  rows : ∀ (h : Builds long) old new p p' y y' π, IsPub g long old p → IsPub g long new p' → ∀ e ≤ 5,
    π.val.length = (shard (cap := cap) h e).length → y.val.length ≠ 2 ^ (15 + e) → audit old new y y' π ⦃ r => r = none ⦄
end VrfRefine.Rotatable
