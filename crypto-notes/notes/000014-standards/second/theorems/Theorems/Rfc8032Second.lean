import Standards.Rfc8032Second.Agree
import Theorems.Rfc8032.Ed25519
import Theorems.Rfc8032.Ed448

/-! The two texts of RFC 8032 define the same functions, continued from `Standards.Rfc8032Second.Agree`. -/
namespace Standards.Rfc8032Second.Agree
open Rfc7748

namespace Ed25519

/-- The first text multiplies points with the formulas of 5.1.4, and the second with the addition of section 3. -/
theorem mul (n P) (h : Rfc8032Second.Ed25519.E.OnCurve P) : Rfc8032.Ed25519.mul n P = Rfc8032Second.Ed25519.E.mul n P :=
  (Rfc8032.Ed25519.mul_eq n ⟨P, h⟩).trans (Edwards.Point.val_nsmul n ⟨P, h⟩)

theorem onCurve_mul (n P) (h : Rfc8032Second.Ed25519.E.OnCurve P) :
    Rfc8032Second.Ed25519.E.OnCurve (Rfc8032Second.Ed25519.E.mul n P) :=
  Edwards.Point.val_nsmul (E := edwards25519) n ⟨P, h⟩ ▸ (n • (⟨P, h⟩ : edwards25519.Point)).2

theorem onCurve_decode (s P) (h : Rfc8032Second.Ed25519.decode s = some P) : Rfc8032Second.Ed25519.E.OnCurve P :=
  (Rfc8032.Ed25519.decode_eq_some.1 (decode ▸ h)).1

theorem onCurve_B : Rfc8032Second.Ed25519.E.OnCurve Rfc8032Second.Ed25519.B := by
  simp only [Edwards.OnCurve]; decide +kernel

theorem publicKey : Rfc8032.Ed25519.publicKey = Rfc8032Second.Ed25519.publicKey := by
  funext k; rw [Rfc8032.Ed25519.publicKey, mul _ _ onCurve_B, encode]; rfl

theorem pureSign (v k M h hM h') :
    Rfc8032.Ed25519.sign v k M h = Rfc8032Second.Ed25519.pureSign v.dom2 k (v.PH M hM) h' := by
  have (n : Nat) : ((n : Int) mod Rfc8032Second.Ed25519.L : GF _) = GF.ofNat _ n := mod_eq n
  simp only [Rfc8032.Ed25519.sign, Rfc8032Second.Ed25519.pureSign, mul _ _ onCurve_B, encode, publicKey, Rfc8032.Ed25519.Scheme.H,
    List.append_assoc, ← Int.natCast_mul, ← Int.natCast_add, this, ofNat_mod_add, block_one, secretScalar]
  rfl

theorem pureVerify (e v A M σ h hM h') :
    Rfc8032.Ed25519.verify e v A M σ h = Rfc8032Second.Ed25519.pureVerify (equation e) v.dom2 A (v.PH M hM) σ h' := by
  simp only [Rfc8032.Ed25519.verify, Rfc8032Second.Ed25519.pureVerify, decode, Rfc8032.Ed25519.Scheme.H, List.append_assoc,
    block_zero, block_one, GF.ofNat?]
  rcases hR : Rfc8032Second.Ed25519.decode (first _ σ.toList) with _ | R; · rfl
  generalize natOfBytesLE (first _ (σ.toList.drop _) _).toList = S
  by_cases c : S < Rfc8032Second.Ed25519.L
  case neg => simp only [dif_no c, if_no c]
  case pos =>
    simp only [dif_yes c, if_yes c]
    rcases hA : Rfc8032Second.Ed25519.decode A with _ | A'; · rfl
    cases e <;> simp only [equation, mul _ _ onCurve_B, mul _ _ (onCurve_decode _ _ hR),
      mul _ _ (onCurve_decode _ _ hA), mul _ _ (onCurve_mul _ _ onCurve_B),
      mul _ _ (onCurve_mul _ _ (onCurve_decode _ _ hA))] <;> rfl

end Ed25519

namespace Ed448

/-- The first text multiplies points with the formulas of 5.2.4, and the second with the addition of section 3. -/
theorem mul (n P) (h : Rfc8032Second.Ed448.E.OnCurve P) : Rfc8032.Ed448.mul n P = Rfc8032Second.Ed448.E.mul n P :=
  (Rfc8032.Ed448.mul_eq n ⟨P, h⟩).trans (Edwards.Point.val_nsmul n ⟨P, h⟩)

theorem onCurve_mul (n P) (h : Rfc8032Second.Ed448.E.OnCurve P) :
    Rfc8032Second.Ed448.E.OnCurve (Rfc8032Second.Ed448.E.mul n P) :=
  Edwards.Point.val_nsmul (E := edwards448) n ⟨P, h⟩ ▸ (n • (⟨P, h⟩ : edwards448.Point)).2

theorem onCurve_decode (s P) (h : Rfc8032Second.Ed448.decode s = some P) : Rfc8032Second.Ed448.E.OnCurve P :=
  (Rfc8032.Ed448.decode_eq_some.1 (decode ▸ h)).1

theorem onCurve_B : Rfc8032Second.Ed448.E.OnCurve Rfc8032Second.Ed448.B := by
  simp only [Edwards.OnCurve]; decide +kernel

theorem publicKey : Rfc8032.Ed448.publicKey = Rfc8032Second.Ed448.publicKey := by
  funext k; rw [Rfc8032.Ed448.publicKey, mul _ _ onCurve_B, encode]; rfl

theorem pureSign (v k M) :
    Rfc8032.Ed448.sign v k M = Rfc8032Second.Ed448.pureSign v.dom4 k (v.PH M) := by
  have (n : Nat) : ((n : Int) mod Rfc8032Second.Ed448.L : GF _) = GF.ofNat _ n := mod_eq n
  simp only [Rfc8032.Ed448.sign, Rfc8032Second.Ed448.pureSign, mul _ _ onCurve_B, encode, publicKey, Rfc8032.Ed448.Scheme.H,
    List.append_assoc, ← Int.natCast_mul, ← Int.natCast_add, this, ofNat_mod_add, block_one, secretScalar]
  rfl

theorem pureVerify (e v A M σ) :
    Rfc8032.Ed448.verify e v A M σ = Rfc8032Second.Ed448.pureVerify (equation e) v.dom4 A (v.PH M) σ := by
  simp only [Rfc8032.Ed448.verify, Rfc8032Second.Ed448.pureVerify, decode, Rfc8032.Ed448.Scheme.H, List.append_assoc,
    block_zero, block_one, GF.ofNat?]
  rcases hR : Rfc8032Second.Ed448.decode (first _ σ.toList) with _ | R; · rfl
  generalize natOfBytesLE (first _ (σ.toList.drop _) _).toList = S
  by_cases c : S < Rfc8032Second.Ed448.L
  case neg => simp only [dif_no c, if_no c]
  case pos =>
    simp only [dif_yes c, if_yes c]
    rcases hA : Rfc8032Second.Ed448.decode A with _ | A'; · rfl
    cases e <;> simp only [equation, mul _ _ onCurve_B, mul _ _ (onCurve_decode _ _ hR),
      mul _ _ (onCurve_decode _ _ hA), mul _ _ (onCurve_mul _ _ onCurve_B),
      mul _ _ (onCurve_mul _ _ (onCurve_decode _ _ hA))] <;> rfl

end Ed448

/-! The five schemes -/

theorem Ed25519.sign (k M h h') :
    Rfc8032.Ed25519.sign .Ed25519 k M h = Rfc8032Second.Ed25519.sign k M h' :=
  pureSign .Ed25519 k M h (by omega) (by simpa [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH])
theorem Ed25519.verify (e A M σ h h') :
    Rfc8032.Ed25519.verify e .Ed25519 A M σ h = Rfc8032Second.Ed25519.verify (equation e) A M σ h' :=
  pureVerify e .Ed25519 A M σ h (by omega) (by simpa [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH])

theorem Ed25519ctx.sign (k M C hC h h') :
    Rfc8032.Ed25519.sign (.Ed25519ctx ⟨C, hC⟩) k M h = Rfc8032Second.Ed25519ctx.sign k M C h' := by
  have := Ed25519.pureSign (.Ed25519ctx ⟨C, hC⟩) k M
    h (by omega) (by simp [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH, dom2]; omega)
  simp only [Rfc8032.Ed25519.Scheme.dom2, dom2] at this; exact this
theorem Ed25519ctx.verify (e A M σ C hC h h') :
    Rfc8032.Ed25519.verify e (.Ed25519ctx ⟨C, hC⟩) A M σ h = Rfc8032Second.Ed25519ctx.verify (equation e) A M σ C h' := by
  have := Ed25519.pureVerify e (.Ed25519ctx ⟨C, hC⟩) A M σ
    h (by omega) (by simp [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH, dom2]; omega)
  simp only [Rfc8032.Ed25519.Scheme.dom2, dom2] at this; exact this

theorem Ed25519ph.sign (k M C hC h h') :
    Rfc8032.Ed25519.sign (.Ed25519ph ⟨C, hC⟩) k M h = Rfc8032Second.Ed25519ph.sign k M C h' := by
  have := Ed25519.pureSign (.Ed25519ph ⟨C, hC⟩) k M
    h (by omega) (by simp [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH, dom2]; omega)
  simp only [Rfc8032.Ed25519.Scheme.dom2, dom2] at this; exact this
theorem Ed25519ph.verify (e A M σ C hC h h') :
    Rfc8032.Ed25519.verify e (.Ed25519ph ⟨C, hC⟩) A M σ h = Rfc8032Second.Ed25519ph.verify (equation e) A M σ C h' := by
  have := Ed25519.pureVerify e (.Ed25519ph ⟨C, hC⟩) A M σ
    h (by omega) (by simp [Rfc8032.Ed25519.Scheme.dom2, Rfc8032.Ed25519.Scheme.PH, dom2]; omega)
  simp only [Rfc8032.Ed25519.Scheme.dom2, dom2] at this; exact this

theorem Ed448.sign (k M C hC) :
    Rfc8032.Ed448.sign (.Ed448 ⟨C, hC⟩) k M = Rfc8032Second.Ed448.sign k M C hC := by
  have := Ed448.pureSign (.Ed448 ⟨C, hC⟩) k M
  simp only [Rfc8032.Ed448.Scheme.dom4, dom4] at this; exact this
theorem Ed448.verify (e A M σ C hC) :
    Rfc8032.Ed448.verify e (.Ed448 ⟨C, hC⟩) A M σ = Rfc8032Second.Ed448.verify (equation e) A M σ C hC := by
  have := Ed448.pureVerify e (.Ed448 ⟨C, hC⟩) A M σ
  simp only [Rfc8032.Ed448.Scheme.dom4, dom4] at this; exact this

theorem Ed448ph.sign (k M C hC) :
    Rfc8032.Ed448.sign (.Ed448ph ⟨C, hC⟩) k M = Rfc8032Second.Ed448ph.sign k M C hC := by
  have := Ed448.pureSign (.Ed448ph ⟨C, hC⟩) k M
  simp only [Rfc8032.Ed448.Scheme.dom4, dom4] at this; exact this
theorem Ed448ph.verify (e A M σ C hC) :
    Rfc8032.Ed448.verify e (.Ed448ph ⟨C, hC⟩) A M σ = Rfc8032Second.Ed448ph.verify (equation e) A M σ C hC := by
  have := Ed448.pureVerify e (.Ed448ph ⟨C, hC⟩) A M σ
  simp only [Rfc8032.Ed448.Scheme.dom4, dom4] at this; exact this

end Standards.Rfc8032Second.Agree
