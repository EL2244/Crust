import Gen.Small
import Spec.FourthRoot

/-! # Values on small curves, evaluated by the kernel -/
namespace HashToGroup.Small
open Standards

/-- y² = x³ − 3x + b. -/
def curve (p b : Nat) [NeZero p] : Weierstrass (GF p) := ⟨-3, .ofNat p b⟩

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

def numbers (x : GF p × GF p) : Nat × Nat := (x.1.val, x.2.val)
def elements (p : Nat) [NeZero p] (x : Nat × Nat) : GF p × GF p := (.ofNat p x.1, .ofNat p x.2)

def derives : (Nat × Nat) × (Nat × Nat) → Bool
  | (st, P) =>
    let st := elements p st
    (affine (formB E st)).map numbers = P ∧ formA E st = formB E st ∧ numbers (formC E st) = P ∧
      numbers (formAC E st) = P ∧ numbers (formC' E st) = P ∧ ((formD E st).1 / (formD E st).2).val = P.1

def tries : (Nat × Nat) × (Bool × Nat) × Option (Nat × Nat) → Bool
  | (P, (c, z), out) =>
    (TRY E (elements p P) (c, .ofNat p z)).map numbers = out ∧
      (TRY3 E (elements p P) (if c then 1 else 0, .ofNat p z)).map numbers = out

def fourthRoots : (Nat × Nat) × Option (Nat × Nat) → Bool
  | (uv, P) => (affine (FourthRoot.MAP E (elements p uv))).map numbers = P

def unmaps : (Nat × Nat) × (Nat × Bool) × Option (Nat × Nat) → Bool
  | (P, (s, bit), out) => (FourthRoot.TRY E (elements p P) (.ofNat p s, bit)).map numbers = out

theorem derive_31 : derive31_6.all (derives (curve 31 6)) := by decide +kernel
theorem derive_47 : derive47_12.all (derives (curve 47 12)) := by decide +kernel
theorem try_31 : try31_6.all (tries (curve 31 6)) := by decide +kernel
theorem try_47 : try47_12.all (tries (curve 47 12)) := by decide +kernel
theorem fourthRoot_31 : fourthRoot31_6.all (fourthRoots (curve 31 6)) := by decide +kernel
theorem fourthRoot_47 : fourthRoot47_12.all (fourthRoots (curve 47 12)) := by decide +kernel
theorem unmap_31 : unmap31_6.all (unmaps (curve 31 6)) := by decide +kernel
theorem unmap_47 : unmap47_12.all (unmaps (curve 47 12)) := by decide +kernel

theorem root_79 : FourthRoot.ROOT (3 : GF 79) 5 = (false, 32, 65) := by decide +kernel

theorem second_31 : FourthRoot.second (curve 31 6) 2 true = (true, 23, 17, 1, 1) ∧
    FourthRoot.second (curve 31 6) 3 true = (false, 20, 13, 25, 10) := by decide +kernel

/-- Here s = 1 is not good, so that form C′ has to test s = 0 and not its substitute. -/
theorem zero_23 : formC' (curve 23 15) (0, 3) = (11, 5) := by decide +kernel

/-- The third value of c serves P0 alone, and there the z that are not good. -/
theorem third_slot : P0 (curve 31 6) = (27, 4) ∧ P0 (curve 23 15) = (11, 18) ∧
    (GF.elements 23).filterMap (fun z => TRY3 (curve 23 15) (11, 18) (2, z)) =
      ((GF.elements 23).filter (· ∉ [0, 7, 10, 13, 16])).map (·, 0) ∧
    (GF.elements 23).filterMap (fun z => TRY3 (curve 23 15) (11, 5) (2, z)) = [] := by decide +kernel

/-! ## Bytes -/

/-- With p = 23 a half is one byte with three top bits, or two bytes with eleven. -/
theorem halves_23 : halves (p := 23) 1 #v[0xf8, 0x37] = (1, 0) ∧ halves (p := 23) 2 #v[0xff, 0xe5, 0x12, 0x1f] = (5, 8) ∧
    mix (p := 23) (3, 11) = (14, 2) ∧ unmix (p := 23) (14, 2) = (3, 11) := by decide +kernel

theorem write_23 : write (p := 23) 1 (22, 3) (.ofNat _ 7, .ofNat _ 1) = some #v[0xf6, 0x23] ∧
    write (p := 23) 2 (5, 8) (.ofNat _ 0x7ff, .ofNat _ 0x123) = some #v[0xff, 0xe5, 0x24, 0x68] ∧
    write (p := 263) 1 (256, 0) (.ofNat _ 0, .ofNat _ 0) = none ∧
    write (p := 263) 1 (0, 256) (.ofNat _ 0, .ofNat _ 0) = none := by decide +kernel

theorem pad_23 : (Fin.ofNat _ 15 : Pad 23 1).val = 7 ∧ (Fin.ofNat _ 4095 : Pad 23 2).val = 2047 := by decide +kernel

/-- Two tries with the coins c₀ and c₁, under the top bits 5 and 2. -/
def coins {Ω : Type} (c₀ c₁ : Ω) : Coins 31 1 2 Ω := (fun i => if i = 0 then c₀ else c₁, .ofNat _ 5, .ofNat _ 2)

/-- The first accepted try is written. -/
theorem invert_31 :
    let E := curve 31 6
    INVERT E 1 2 (some (2, 15)) (coins (false, 1) (false, 5)) = some #v[0xa3, 0x5e] ∧
    INVERT E 1 2 (some (2, 15)) (coins (true, 1) (false, 5)) = some #v[0xbe, 0x43] ∧
    INVERT E 1 2 (some (2, 15)) (coins (true, 1) (false, 2)) = none ∧
    INVERT E 1 1 (some (2, 15)) (fun i => (i.val = 0, 1), .ofNat _ 5, .ofNat _ 2) = none ∧
    INVERT E 1 2 none (coins (false, 1) (false, 5)) = none ∧
    affine (DERIVE E 1 #v[0xa3, 0x5e]) = some (2, 15) ∧ affine (DERIVE E 1 #v[0xbe, 0x43]) = some (2, 15) := by
  decide +kernel

theorem fourthRoot_invert_31 :
    let E := curve 31 6
    FourthRoot.INVERT E 1 2 (some (2, 15)) (coins (1, false) (4, true)) = some #v[0xb0, 0x47] ∧
    FourthRoot.INVERT E 1 2 (some (2, 15)) (coins (1, true) (4, true)) = some #v[0xad, 0x4d] ∧
    FourthRoot.INVERT E 1 2 (some (2, 15)) (coins (1, true) (0, false)) = none ∧
    FourthRoot.INVERT E 1 2 none (coins (4, true) (4, false)) = some #v[0xa0, 0x50] ∧
    affine (FourthRoot.DERIVE E 1 #v[0xb0, 0x47]) = some (2, 15) ∧ affine (FourthRoot.DERIVE E 1 #v[0xa0, 0x50]) = none := by
  decide +kernel

end HashToGroup.Small
