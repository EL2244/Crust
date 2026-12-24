import Proof.Program.Curve
import Spec.Program
import Theorems.Rfc9380.Roots
import Proof.Claims.Derive
import Proof.Claims.FourthRoot
/-! # Triples that stand for points, and squares -/
namespace HashToGroup.Program
open Standards HashToGroup Code
open Rfc9380 (CMOV q)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} [A : Admissible E] {L : ℕ} {w : Which} {S : Sem E L w}

include A in
theorem three_lt : Fact (3 < p) := ⟨by have := A.p_mod; omega⟩

theorem represents_iff {T : Triple p} {P : E.Point} : Represents E T P ↔ Stands T P.1 := by
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P <;> rfl

omit A in
theorem Stands.affine {T : Triple p} {P} (h : Stands T P) : affine T = P := by
  obtain ⟨X, Y, Z⟩ := T
  rcases P with _ | ⟨x, y⟩
  · simp [HashToGroup.affine, h.2.2]
  · obtain ⟨rfl, rfl, h⟩ := h
    simp [HashToGroup.affine, h]

/-- A result that stands for a point of the curve. -/
def Lands (E : Weierstrass (GF p)) (T : Triple p) (P : Option (GF p × GF p)) : Prop := Stands T P ∧ E.OnCurve P

theorem Lands.add {a b c d e f x y z P Q} (h : S.D .point_add [a, b, c, d, e, f] [x, y, z])
    (hP : Lands E (a.f, b.f, c.f) P) (hQ : Lands E (d.f, e.f, f.f) Q) : Lands E (x.f, y.f, z.f) (E.add P Q) := by
  rw [point_add h]
  exact ⟨represents_iff.1 (Claim.FourthRoot.complete_addition E _ _ ⟨P, hP.2⟩ ⟨Q, hQ.2⟩
    (represents_iff.2 hP.1) (represents_iff.2 hQ.1)), (⟨P, hP.2⟩ + ⟨Q, hQ.2⟩ : E.Point).2⟩

omit A in
theorem stands_affine {X Y Z : GF p} (h : Z ≠ 0) : Stands (X, Y, Z) (affine (X, Y, Z)) := by
  simp [affine, h, Stands]

theorem lands_affine {X Y Z : GF p} (h : Z ≠ 0) (e : (Y / Z) ^ 2 = g E (X / Z)) : Lands E (X, Y, Z) (affine (X, Y, Z)) :=
  ⟨stands_affine h, by rw [affine, if_neg h]; exact (Claim.onCurve_iff E ..).2 e⟩

omit A in
theorem CNEG_sq (y : GF p) (c : Bool) : CNEG y c ^ 2 = y ^ 2 := by cases c <;> simp [CNEG, CMOV]

include A in
theorem root_sq {a : GF p} (h : IS_SQUARE a) : (SQRT a).2 ^ 2 = a := by
  simpa [h] using (Claim.sqrt A.p_mod a).2.2.1

/-- One of three values of x³ + a x + b is a square, since their product is. -/
theorem third_square [Fact (3 < p)] {a b u v y : GF p} (hy : y ≠ 0) (h : y ^ 2 * (u ^ 2 + u * v + v ^ 2 + a) = -Rfc9380.g a b u)
    (h₁ : ¬IsSquare (Rfc9380.g a b (u + y ^ 2))) (h₂ : ¬IsSquare (Rfc9380.g a b v)) : IsSquare (Rfc9380.g a b (-u - v)) := by
  obtain ⟨r, e⟩ := Rfc9380.isSquare_mul h₁ h₂
  have h0 : Rfc9380.g a b v ≠ 0 := fun z => h₂ (z ▸ .zero)
  refine ⟨r * (u ^ 2 + u * v + v ^ 2 + a) / (y * Rfc9380.g a b v), ?_⟩
  have k : y ^ 2 * Rfc9380.g a b v * Rfc9380.g a b (-u - v) = Rfc9380.g a b (u + y ^ 2) * (u ^ 2 + u * v + v ^ 2 + a) ^ 2 := by
    simp only [Rfc9380.g] at h ⊢
    generalize y ^ 2 = Y at *
    grind
  field_simp
  linear_combination Rfc9380.g a b v * k + (u ^ 2 + u * v + v ^ 2 + a) ^ 2 * e

end HashToGroup.Program
