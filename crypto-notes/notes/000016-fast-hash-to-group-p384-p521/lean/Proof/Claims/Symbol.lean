import Proof.Symbol
import Spec.Points
import Theorems.Rfc9380.Field
import Theorems.Sp800186.Primes

namespace HashToGroup.Claim
open Standards Sp800186

private theorem symbol {p : ℕ} [NeZero p] [GF.OddPrime p] {F : Symbol.Field} (hF : F.Fits p)
    (x : List (BitVec 64)) (a : GF p) (hl : x.length = F.words) (hx : Symbol.value x = a.val) :
    let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    let (m, inv) := Symbol.invertIsSquare x F
    Symbol.isSquare x F = mask ∧ m = mask ∧ inv.length = F.words ∧ Symbol.value inv = a⁻¹.val := by
  have lt : Symbol.value x < p := hx ▸ a.val_lt
  have : Fact (3 < p) := ⟨by have := hF.big; omega⟩
  have v : ∀ b : GF p, (GF.equivZMod b).val = b.val := fun b => ZMod.val_cast_of_lt b.val_lt
  have e : (Symbol.value x : ZMod p) = GF.equivZMod a := by rw [hx, ← v, ZMod.natCast_zmod_val]
  have sq : IS_SQUARE a ↔ IsSquare (GF.equivZMod a) := Rfc9380.is_square_iff.trans
    ⟨fun h => h.map GF.equivZMod, fun h => by simpa using h.map GF.equivZMod.symm⟩
  obtain ⟨h1, h2, h3⟩ := Symbol.invert_spec hF hl lt
  have h0 := Symbol.isSquare_spec hF hl lt
  rw [e] at h0 h1 h3
  simp only [sq]
  refine ⟨by convert h0, by convert h1, h2, ?_⟩
  rw [h3, ← map_inv₀, v]

theorem fits384 : Symbol.P384.Fits P384.p :=
  (by decide +kernel : 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 = P384.p) ▸ Symbol.fits384
theorem fits521 : Symbol.P521.Fits P521.p := (by decide +kernel : 2 ^ 521 - 1 = P521.p) ▸ Symbol.fits521

theorem symbol_384 (x : List (BitVec 64)) (a : GF P384.p) (hl : x.length = 6) (hx : Symbol.value x = a.val) :
    let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    let m := (Symbol.invertIsSquare x Symbol.P384).1
    let inv := (Symbol.invertIsSquare x Symbol.P384).2
    Symbol.isSquare x Symbol.P384 = mask ∧ m = mask ∧ inv.length = 6 ∧ Symbol.value inv = a⁻¹.val :=
  symbol fits384 x a hl hx

theorem symbol_521 (x : List (BitVec 64)) (a : GF P521.p) (hl : x.length = 9) (hx : Symbol.value x = a.val) :
    let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    let m := (Symbol.invertIsSquare x Symbol.P521).1
    let inv := (Symbol.invertIsSquare x Symbol.P521).2
    Symbol.isSquare x Symbol.P521 = mask ∧ m = mask ∧ inv.length = 9 ∧ Symbol.value inv = a⁻¹.val :=
  symbol fits521 x a hl hx

end HashToGroup.Claim
