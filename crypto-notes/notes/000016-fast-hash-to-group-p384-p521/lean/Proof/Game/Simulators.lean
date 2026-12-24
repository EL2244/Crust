import Spec.Game
import Proof.Simulator

/-! # The simulators of the two maps (definitions) -/
namespace HashToGroup.Proof
open NistP
open scoped Classical

variable {C : Curve} [C.Layout]

/-- One string from two halves. -/
def join (b : Bytes C × Bytes C) : Input C := Fin.append b.1 b.2

/-- From a point to a string: at most k tries; on success the two field elements are written with
random padding, on failure the string of zeros is returned. -/
noncomputable def toBytes {Ω : Type} (attempt : C.Point → Ω → Option (C.F × C.F)) (k : ℕ) (P : C.Point)
    (coins : (Fin k → Ω) × Pad C × Pad C) : Input C :=
  match retry (attempt P) k coins.1 with
  | some h => join (encode (h, coins.2))
  | none => fun _ => 0

/-- One try for DERIVE: TRY of the specification, then the mixing undone. -/
noncomputable def Consts.attempt (k : Consts C) (P : C.Point) (c : Bool × C.F) : Option (C.F × C.F) :=
  if P = 0 then none else (k.trySpec P c).map unmix

/-- The fourth-root map on byte strings. -/
noncomputable def deriveFourth (k : ConstsFourth C) (b : Input C) : C.Point := fromBytes k.mapFourth (halves b)

end HashToGroup.Proof
