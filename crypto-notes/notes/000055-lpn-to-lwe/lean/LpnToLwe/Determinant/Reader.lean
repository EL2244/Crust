import LpnToLwe.Determinant.Code
import LpnToLwe.Determinant.Differentiate
import Shared.Algebra.Fields.Defs

/-!
# The determinant reader

The input wires say what the determinant code is at each Frobenius basis. The gates read a bit by differentiating the
code `r²` times, and each derivative is a series of interpolations. There are `q ^ O(r)` bases over a field of size
`q = 2 ^ O(r + J)`, which gives the size of the reader.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset Pricing

namespace Determinant
variable {r h j : ℕ}

/-- **Lemma 12.6.** Gates make the bit `y T` known together with each symbol of the code. -/
theorem builds_bit {R K : Type} [CommRing R] [Field K] [Fintype K] [CharP K 2]
    {V : Submodule R ((Tableau r → F2) → R)} (large : LargeField (Fintype.card K) r h j) (T : Tableau r)
    (known : ∀ g : FrobeniusBasis K r, Known V (code · g.vec)) :
    (balancedGates h j).Builds V (r * (r * (4 * r * Fintype.card K ^ (18 * r + 6))))
      fun V' => ∀ g : FrobeniusBasis K r, Known V' fun y => (code y g.vec, y T) := by
  let Knows (i t : ℕ) (V : Submodule R ((Tableau r → F2) → R)) :=
    ∀ g : FrobeniusBasis K r, Known V fun y => (code y g.vec, stage T i t y g.vec)
  refine (Builds.descend (Knows · 0) (fun V' le g => ?first) fun i hi V known =>
    Builds.descend (Knows i) (fun V' le g => ?next) fun t ht V known => ?step).imp fun V' _ known g => ?last
  case first => rw [stage_first]; exact ((known g).mono le).comp fun a => (a, a)
  case next => rw [stage_next]; exact (known g).mono le
  case step =>
    obtain ⟨e, derivative⟩ := differentiates_stage (K := K) T hi ⟨t, ht⟩
    exact builds_derivative large (degreeAlong_code (by omega)) derivative (by omega) known
  case last =>
    refine (known g).of_determined fun y y' => ?_
    simp only [stage_last, Prod.mk.injEq, CharP.natCast_eq_natCast K 2]
    exact And.imp_right (by generalize y T = a; generalize y' T = b; revert a b; decide)

/-- A field with `q = u⁴` elements is large enough, if `u` bounds the degrees and the number of checks. -/
theorem largeField {u : ℕ} (hu : 2 ≤ u) (degree : 2 ^ (3 * r) ≤ u) (checks : h ≤ u) :
    LargeField (u ^ 4) r h (4 * r + 6) where
  degree := degree.trans_lt (by simpa using Nat.pow_lt_pow_right hu (show 1 < 4 by decide))
  count :=
    calc 3 * (u ^ 4) ^ (2 * (r + 1)) * (h * 2 ^ (3 * r)) ^ (4 * r + 6 + 1)
      _ ≤ 3 * (u ^ 4) ^ (2 * (r + 1)) * (u * u) ^ (4 * r + 6 + 1) := by gcongr
      _ < u ^ 6 * (u ^ 4) ^ (2 * (r + 1)) * (u * u) ^ (4 * r + 6 + 1) := by
        gcongr
        exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hu 6)
      _ = _ := by ring

/-- The input wires and the gates for all bits number at most `q ^ (22 r)`. -/
theorem size_le {u : ℕ} (hr : 2 ≤ r) (degree : 2 ^ (3 * r) ≤ u) :
    (u ^ 4) ^ (8 * r) * u ^ 4 + (2 ^ r) ^ r * (r * (r * (4 * r * (u ^ 4) ^ (18 * r + 6)))) ≤ (u ^ 4) ^ (22 * r) := by
  have power : 2 ^ r ≤ u := (Nat.pow_le_pow_right two_pos (by omega)).trans degree
  have four : 4 ≤ u := (Nat.pow_le_pow_right two_pos hr).trans power
  have small : r ≤ u := Nat.lt_two_pow_self.le.trans power
  calc _ ≤ (u ^ 4) ^ (8 * r) * u ^ 4 + u ^ r * (u * (u * (u * u * (u ^ 4) ^ (18 * r + 6)))) := by gcongr
    _ = u ^ (32 * r + 4) + u ^ (73 * r + 28) := by ring
    _ ≤ 2 * u ^ (73 * r + 28) := by
      rw [two_mul]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) _
    _ ≤ u ^ (73 * r + 28 + 1) := by rw [pow_succ' u (73 * r + 28)]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

end Determinant
open Determinant

/-- **Proposition 12.1.** There is a balanced parity reader on `2 ^ r²` bits of size `2 ^ O(r² + r J)`, whose gates
have order `j = 4 r + 6` and `(j + 1) 2 ^ J` checks. -/
theorem determinantReader (R : Type) [CommRing R] (r J : ℕ) (hr : 2 ≤ r) :
    ∃ ρ : LinearReader R (Fin r → Fin r → Fin 2) (Fin (12 * r + 4 * J) → F2),
      ρ.toReader.size ≤ 2 ^ (264 * r ^ 2 + 88 * r * J) ∧ ρ.toReader.Fits ((4 * r + 7) * 2 ^ J) (4 * r + 6) ∧
        Balanced ρ.gates := by
  let K := GaloisField 2 (12 * r + 4 * J)
  let bits : K ≃ₗ[F2] Fin (12 * r + 4 * J) → F2 :=
    (Module.finBasisOfFinrankEq F2 K (GaloisField.finrank 2 (by omega))).equivFun
  have card : Fintype.card K = (2 ^ (3 * r + J)) ^ 4 := (GaloisField.fintype_card 2 _ (by omega)).trans (by ring)
  have degree : 2 ^ (3 * r) ≤ 2 ^ (3 * r + J) := Nat.pow_le_pow_right two_pos (by omega)
  have checks : (4 * r + 7) * 2 ^ J ≤ 2 ^ (3 * r + J) := by
    have : 2 ^ 3 + r * 2 ^ 2 ≤ 2 ^ (3 * r) := exponent_le (by omega) (by omega)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have large := card ▸ largeField (Nat.le_self_pow (by omega) 2) degree checks
  -- The maps of the reader are the values of the code at the Frobenius bases.
  let f (g : FrobeniusBasis K r) (T : Tableau r) := bits (∏ t, minor (T.row t) r g.vec)
  have encodes (g y) : linearMap (f g) y = bits (code y g.vec) := by
    rw [code, map_sum]
    exact sum_congr rfl fun T _ => (map_nsmul bits _ _).symm.trans (congrArg bits (nsmul_eq_mul _ _))
  have inputs (g : FrobeniusBasis K r) : Known (linearForms R f) (code · g.vec) := by
    simpa only [encodes, LinearEquiv.symm_apply_apply] using (known_linearMap (R := R) f g).comp bits.symm
  obtain ⟨ρ, size, rest⟩ := exists_linearReader f <| Builds.all fun T =>
    (builds_bit large T inputs).imp fun _ _ known g => by
      simpa only [encodes] using (known g).comp fun a => (bits a.1, a.2)
  rw [show 264 * r ^ 2 + 88 * r * J = (3 * r + J) * 4 * (22 * r) by ring, pow_mul, pow_mul 2]
  refine ⟨ρ, size.trans (le_trans ?_ (size_le hr degree)), rest⟩
  rw [← card, ← Fintype.card_congr bits.toEquiv]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ FrobeniusBasis.card_le) (Nat.mul_le_mul_right _ (by simp))

end LpnToLwe
