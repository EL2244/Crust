import Standards.Rfc6979.Kernel
import Theorems.Rfc6979.Sec1
import Theorems.Sp800186.BinaryCurves

/-! RFC 6979, A.1: the example on the curve K-163, from the key to the signature. -/
namespace Standards.Rfc6979.Example
open Sp800186

private theorem mul {k : ℕ} {Q} (h : K163.binaryWeierstrass.isMul k K163.G (some Q)) :
    (ECDSA.ofDomain K163).mul k = some Q :=
  have := Curve.Smooth.binaryWeierstrass K163.toCurve
  (Curve.Point.val_nsmul k K163.base).symm.trans
    ((BinaryWeierstrass.isMul_sound (by decide +kernel) K163.valid.onCurve h).2 _ rfl)

/-- A.1.1. -/
theorem publicKey : K163.n = q ∧ (ECDSA.ofDomain K163).publicKey x =
    some (0x79AEE090DB05EC252D5CB4452F356BE198A4FF96F#163, 0x782E29634DDC9A31EF40386E896BAA18B53AFA5A3#163) :=
  ⟨rfl, mul (by decide +kernel)⟩

private abbrev k : Range q := ⟨0x23AF4074C90A02B3FE61D286D5C87F425E6BDD81B, by decide⟩

private theorem r_eq : (ECDSA.ofDomain K163).r k = .ofNat q 0x113A63990598A3828C407C0F4D2438D990DF99A7F := by
  have of {F} (E : ECDSA F q) {X Y} (e : E.mul k = some (X, Y)) : E.r k = .ofNat q (E.toNat X) := by rw [ECDSA.r, e]
  exact of _ (mul (Q := (0x113A63990598A3828C407C0F4D2438D990DF99A7F#163, 0x473BC9AF412D743E70A7E3347DD8E081B787C459C#163))
    (by decide +kernel))

private theorem of_r {R : Range q → GF q} (r : R k = .ofNat q 0x113A63990598A3828C407C0F4D2438D990DF99A7F) :
    signDeterministic Fips180.SHA256.bytes R x m (by decide +kernel) =
      some (.ofNat q 0x113A63990598A3828C407C0F4D2438D990DF99A7F, .ofNat q 0x1313A2E03F5412DDB296A22E2C455335545672D9F) := by
  have e : pair R x h1 k = _ := .trans (by simp only [pair, r]) signature.1
  rw [signDeterministic, Rfc6979.k, hash, k_eq _ k rfl (by rw [suitable, e]; decide +kernel), Option.map_some, e]

/-- A.1.3. -/
theorem signDeterministic_eq :
    signDeterministic (q := q) Fips180.SHA256.bytes (ECDSA.ofDomain K163).r x m (by decide +kernel) =
      some (.ofNat q 0x113A63990598A3828C407C0F4D2438D990DF99A7F, .ofNat q 0x1313A2E03F5412DDB296A22E2C455335545672D9F) :=
  of_r r_eq

end Standards.Rfc6979.Example
