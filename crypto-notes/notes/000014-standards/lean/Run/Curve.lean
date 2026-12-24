import Run.Field
import Standards.Curve

/-! The arguments are the modulus, the two parameters of the curve, two affine points and a multiplier. The
point at infinity is written `fail`. -/
namespace Run.Curve
open Standards Run.Field

variable {p : Nat}
def pair (P : GF p × GF p) : List Value := [elem P.1, elem P.2]
def point (P : Option (GF p × GF p)) : List Value := P.elim [.fail] pair
def extended (P : Extended (GF p)) : List Value := [elem P.x, elem P.y, elem P.z, elem P.t]
def truth (c : Prop) [Decidable c] : Value := .bits [decide c]

def ops : List Op := [
  op "weierstrass" 7 fun x =>
    let W : Weierstrass _ := ⟨x[0], x[1]⟩
    let (P, Q) := (some (x[2], x[3]), some (x[4], x[5]))
    [W.add P Q, W.add P P, W.add P (Weierstrass.neg P), W.add P none, W.add none Q, Weierstrass.neg P,
      Weierstrass.neg none, W.mul x[6].val P].flatMap point,
  op "montgomery" 7 fun x =>
    let M : Montgomery _ := ⟨x[0], x[1]⟩
    let (P, Q) := (some (x[2], x[3]), some (x[4], x[5]))
    [M.add P Q, M.add P P, M.add P (Montgomery.neg P), M.add P none, M.add none Q, Montgomery.neg P,
      Montgomery.neg none, M.mul x[6].val P].flatMap point,
  op "edwards" 7 fun x =>
    let E : Edwards _ := ⟨x[0], x[1]⟩
    let (P, Q) := ((x[2], x[3]), (x[4], x[5]))
    [E.add P Q, E.add P P, Edwards.neg P, E.mul x[6].val P].flatMap pair,
  -- Here the multiplier also scales the coordinates of Q, and each result is followed by t / z.
  op "extended" 7 fun x =>
    let E : Edwards _ := ⟨x[0], x[1]⟩
    let P := Extended.ofAffine (x[2], x[3])
    let Q : Extended _ := ⟨x[4] * x[6], x[5] * x[6], x[6], x[4] * x[5] * x[6]⟩
    [E.addExtended P Q, E.addExtended Q Q, Q.neg, E.mulExtended x[6].val Q].flatMap fun R =>
      pair R.toAffine ++ [elem (R.t / R.z)],
  op "on-curve" 4 fun x => [
    @truth (Weierstrass.OnCurve ⟨x[0], x[1]⟩ (some (x[2], x[3]))) (instDecidableEqFin ..),
    @truth (Montgomery.OnCurve ⟨x[0], x[1]⟩ (some (x[2], x[3]))) (instDecidableEqFin ..),
    @truth (Edwards.OnCurve ⟨x[0], x[1]⟩ (x[2], x[3])) (instDecidableEqFin ..)]]

end Run.Curve
