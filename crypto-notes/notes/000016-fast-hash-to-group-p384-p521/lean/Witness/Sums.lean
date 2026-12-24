import Spec.Distance
import Spec.Points
import Spec.Sums
import Witness.Curves
import Witness.Pins
import Witness.Small

/-! # Sums and variants on small curves, with curves on which a hypothesis and its conclusion fail -/
namespace HashToGroup.Small
open Standards FourthRoot.AnyPrime

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

open HashToGroup.Proof.Witness in
/-- A curve with p ≡ 3 mod 8, p ≡ 11 mod 12 and 7 points. -/
theorem oddOrder_11 : have := oddPrime 11 10 7 (h := ⟨by decide +kernel⟩)
    OddOrder (equation 11 10).weierstrass ∧ ¬3 ∣ N (equation 11 10).weierstrass := by
  have : Counted 11 10 7 := ⟨by decide +kernel⟩
  have := oddPrime 11 10 7
  have e : N (equation 11 10).weierstrass = 7 := (equation 11 10).card_eq.trans (by decide +kernel)
  exact ⟨{ smooth 11 10 7 with a_eq := rfl, odd_order := by rw [e]; decide, p_mod := rfl, three_lt := by decide },
    by rw [e]; decide⟩

theorem orders_sums : [(finite (curve 11 5)).length, (finite (curve 11 1)).length, (finite (curve 47 15)).length]
    = [14, 16, 40] := by decide +kernel

/-- Icart's map sends 0 to the identity, and leaves the curve for p ≡ 1 mod 3. -/
theorem icart_values : ICART (curve 23 15) 0 = none ∧
    ¬(GF.elements 7).all fun u => (ICART (curve 7 1) u).all (onCurve (curve 7 1)) := by decide +kernel

def sixth : Bool := (pairs p).all fun (t, u) => valid E (SixthRoot.MAP E (t, u)) ∧
  affine (SixthRoot.MAP E (t, u)) = E.add (ICART E (3 * if t = 0 then 1 else t)) (affine (TOTAL E u))

theorem sixth_11 : sixth (curve 11 10) ∧ sixth (curve 11 1) := by decide +kernel
theorem sixth_23 : sixth (curve 23 15) ∧ sixth (curve 23 8) := by decide +kernel

/-- With a point of order three (15 points), and with p ≡ 7 mod 12, the listing fails. -/
theorem sixth_fails : ¬sixth (curve 11 5) ∧ ¬sixth (curve 7 1) := by decide +kernel

def variant (k : Nat) : Bool := (pairs p).all fun uv =>
  valid E (points E (POWER k) uv).1 ∧ valid E (points E (POWER k) uv).2 ∧ valid E (MAP E (POWER k) uv)

theorem variant_11 : variant (curve 11 10) ((3 * 11 - 1) / 8) := by decide +kernel
theorem variant_23 : variant (curve 23 15) ((23 + 1) / 8) := by decide +kernel

/-- For p ≡ 3 mod 8 the other exponent fails. -/
theorem variant_fails : ¬variant (curve 11 10) ((11 + 1) / 8) := by decide +kernel

def sizes (f : GF p → Option (GF p × GF p)) : List Nat :=
  (none :: (finite E).map some).map fun P => (GF.elements p).countP (f · = P)

/-- The bounds on the number of preimages are attained. -/
theorem attained : 2 ∈ sizes (curve 23 15) (fun t => affine (TOTAL (curve 23 15) t)) ∧
    4 ∈ sizes (curve 47 15) (ICART (curve 47 15)) := by decide +kernel

def sources : Bool := (finite E).all fun P =>
  ([false, true].filterMap (SOURCE E P)).isPerm ((GF.elements p).filter fun t => affine (TOTAL E t) = some P)

theorem sources_23 : sources (curve 23 15) ∧ sources (curve 23 8) := by decide +kernel

/-- For p ≡ 3 mod 8 the rules for the sign fail. -/
theorem sources_fail : ¬sources (curve 11 10) := by decide +kernel

/-- The accepted coins of the inverse of a sum give each preimage once, at the identity too. -/
def sumInverse (f : GF p → Option (GF p × GF p)) : Bool := (none :: (finite E).map some).all fun P =>
  (((GF.elements p).flatMap fun j => [(j, false), (j, true)]).filterMap (TRYSUM E f P)).isPerm
    ((pairs p).filter fun (t, j) => E.add (affine (TOTAL E t)) (f j) = P)

theorem sumInverse_23 : sumInverse (curve 23 15) (ICART (curve 23 15)) := by decide +kernel

theorem printed_23 : (pairs 23).all fun uv => MAP (curve 23 15) (POWER 3) uv = FourthRoot.MAP (curve 23 15) uv := by
  decide +kernel

/-- With bits as coins, the top bits of each byte are cleared and the rest is reduced. -/
theorem invertBytes_31 : (finite (curve 31 6)).all fun P => [0, 30, 31, 0x45, 0xff].all fun z =>
    INVERT_BYTES (curve 31 6) 1 2 (some P) (fun i => (i = 1, #v[.ofNat 8 z]), 0, 0)
      = INVERT (curve 31 6) 1 2 (some P) (fun i => (i = 1, .ofNat 31 (z % 32)), 0, 0) := by decide +kernel

/-! ## Values of the definitions that are not executable -/

theorem collisions_value : collisions (fun i : Fin 3 => decide (i = 0)) = 5 := by
  rw [collisions, Set.ncard_eq_toFinset_card']; decide

theorem toPoint_value : (toPoint (curve 7 1) (some (0, 1))).1 = some (0, 1) ∧ toPoint (curve 7 1) (some (0, 2)) = 0 :=
  ⟨congrArg _ (dif_pos (by decide +kernel)), dif_neg (by decide +kernel)⟩

theorem totalBranch_value : (totalBranch (curve 23 15) 3).1 = affine (TOTAL (curve 23 15) 3) :=
  congrArg _ (dif_pos (by decide +kernel))

/-- Each condition on the primitive excludes a function that meets the other, nothing is asked at 0, and both signs
occur. -/
theorem isRoot_values : IsRoot (p := 7) (fun s q => if s = 0 ∨ q = 0 then (1, 1) else POWER 1 s q) ∧
    ¬IsRoot (p := 7) (fun _ _ => (0, 0)) ∧
    ¬IsRoot (p := 7) (fun s q => ((POWER 1 s q).1, 0)) ∧ (POWER (p := 7) 1 1 1).1 ^ 2 = 1 ∧
    (POWER (p := 7) 1 3 1).1 ^ 2 = -3 := by
  simp only [IsRoot]; decide +kernel

/-- Each condition excludes a curve that meets the others. -/
theorem not_oddOrder : ¬OddOrder (curve 23 4) ∧ ¬OddOrder (p := 23) ⟨1, 4⟩ :=
  ⟨fun h => absurd h.odd_order (by rw [Pins.N_eq]; decide +kernel), fun h => absurd h.a_eq (by decide +kernel)⟩

end HashToGroup.Small
