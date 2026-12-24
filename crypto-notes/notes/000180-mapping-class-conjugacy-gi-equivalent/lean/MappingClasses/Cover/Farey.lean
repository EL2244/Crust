import MappingClasses.Circle.Order
import MappingClasses.Cover.Defs

/-!
# The Farey tessellation

The determinants of the fractions satisfy Ptolemy's relation. From this we derive that edges do not cross, and that each
edge has exactly one triangle on its left, whose third corner we call its *apex*. After this file we hardly ever look at
the numerator or the denominator of a cusp.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {a b c d x y z z' : Cusp}

/-- The determinant of two cusps. Its absolute value is Penner's λ-length of the chord between them. -/
def Cusp.det (x y : Cusp) : ℤ := x.num * y.den - x.den * y.num

open Cusp

theorem Cusp.det_comm (x y : Cusp) : det y x = -det x y := by unfold det; ring

theorem Cusp.det_pos_iff : 0 < det x y ↔ y < x := by
  match x, y with
  | ⊤, ⊤ => exact iff_of_false (by decide) (lt_irrefl _)
  | ⊤, (r : ℚ) =>
    exact iff_of_true (show 0 < 1 * (r.den : ℤ) - 0 * r.num by have := r.den_pos; omega) (WithTop.coe_lt_top r)
  | (q : ℚ), ⊤ => exact iff_of_false (show ¬ 0 < q.num * 0 - (q.den : ℤ) * 1 by omega) not_top_lt
  | (q : ℚ), (r : ℚ) =>
    show 0 < q.num * r.den - q.den * r.num ↔ _
    rw [WithTop.coe_lt_coe, Rat.lt_iff, sub_pos, mul_comm]

@[simp] theorem Cusp.det_eq_zero_iff : det x y = 0 ↔ x = y := by
  rw [le_antisymm_iff (a := x), ← not_lt, ← not_lt, ← det_pos_iff, ← det_pos_iff, det_comm x y]
  omega

theorem Cusp.abs_det_pos (h : x ≠ y) : 0 < |det x y| := abs_pos.2 (mt det_eq_zero_iff.1 h)

theorem Cusp.abs_det_comm (x y : Cusp) : |det x y| = |det y x| := by rw [det_comm, abs_neg]

theorem Ccw.det_pos (h : Ccw x y z) : 0 < det x y * det y z * det z x := by
  have key {x y z : Cusp} (h : x < y ∧ y < z) : 0 < det x y * det y z * det z x := by
    rw [det_comm y x, det_comm z y, neg_mul_neg]
    exact mul_pos (mul_pos (det_pos_iff.2 h.1) (det_pos_iff.2 h.2)) (det_pos_iff.2 (h.1.trans h.2))
  rcases h with h | h | h <;> exact (key h).trans_eq (by ring)

/-- Ptolemy's relation for the diagonals `ab` and `cd` of a quadrilateral. -/
theorem Linked.ptolemy (h : Linked a b c d) :
    |det a b| * |det c d| = |det a c| * |det b d| + |det a d| * |det b c| := by
  have relation : det a b * det c d = det a c * det b d - det a d * det b c := by unfold det; ring
  have signs : 0 < -(det a c * det b d * (det a d * det b c)) * (det a b * det a b) := by
    rcases h with h | h <;> exact (mul_pos h.1.det_pos h.2.det_pos).trans_eq (by unfold det; ring)
  have opposite : ¬ 0 ≤ det a c * det b d * (det a d * det b c) := fun k =>
    signs.not_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) (mul_self_nonneg _))
  rw [← abs_mul, ← abs_mul, ← abs_mul, relation]
  generalize det a c * det b d = P, det a d * det b c = Q at opposite
  have h₁ : ¬ (0 ≤ P ∧ 0 ≤ Q) := fun k => opposite (mul_nonneg k.1 k.2)
  have h₂ : ¬ (P ≤ 0 ∧ Q ≤ 0) := fun k => opposite (mul_nonneg_of_nonpos_of_nonpos k.1 k.2)
  simp only [Int.abs_eq_natAbs]
  omega

/-- Every primitive vector is a cusp, up to its sign. -/
private theorem exists_cusp {p q : ℤ} (h : IsCoprime p q) :
    ∃ z : Cusp, z.num = p ∧ z.den = q ∨ z.num = -p ∧ z.den = -q := by
  have positive {p q : ℤ} (h : IsCoprime p q) (pos : 0 < q) : ∃ z : Cusp, z.num = p ∧ z.den = q :=
    have coprime := Int.isCoprime_iff_gcd_eq_one.1 h
    ⟨(p / q : ℚ), Rat.num_div_eq_of_coprime pos coprime, Rat.den_div_eq_of_coprime pos coprime⟩
  obtain neg | rfl | pos := lt_trichotomy q 0
  · obtain ⟨u, v, h⟩ := h
    exact (positive (p := -p) (q := -q) ⟨-u, -v, by simpa using h⟩ (by omega)).imp fun _ => .inr
  · have : p.natAbs = 1 := by simpa using Int.isCoprime_iff_gcd_eq_one.1 h
    exact ⟨⊤, show 1 = p ∧ (0 : ℤ) = 0 ∨ 1 = -p ∧ (0 : ℤ) = -0 by omega⟩
  · exact (positive h pos).imp fun _ => .inl

theorem Farey.abs_det (h : Farey x y) : |det x y| = 1 := h
theorem Farey.symm (h : Farey x y) : Farey y x := (abs_det_comm y x).trans h
theorem Farey.ne (h : Farey x y) : x ≠ y := fun e => by simpa [det_eq_zero_iff.2 e] using h.abs_det
theorem farey_base : Farey ⊤ 0 := by unfold Farey; rfl

/-- Edges do not cross. -/
theorem Farey.not_linked (h : Farey a b) (h' : Farey x y) : ¬ Linked a b x y := fun l => by
  have relation := l.ptolemy
  have ne : a ≠ x ∧ b ≠ y ∧ a ≠ y ∧ b ≠ x := by by_picture [l]
  have := mul_pos (abs_det_pos ne.1) (abs_det_pos ne.2.1)
  have := mul_pos (abs_det_pos ne.2.2.1) (abs_det_pos ne.2.2.2)
  rw [h.abs_det, h'.abs_det] at relation
  omega

/-- The third corner of the triangle on the left of an edge. -/
def apex (x y : Cusp) : Cusp := Classical.epsilon (FareyTriangle x y)

/-- Every edge has a triangle on its left. -/
theorem Farey.triangle (h : Farey x y) : FareyTriangle x y (apex x y) := by
  refine Classical.epsilon_spec (p := FareyTriangle x y) ?_
  have unit : det x y = 1 ∨ det x y = -1 := by have := h.abs_det; rw [Int.abs_eq_natAbs] at this; omega
  have square : det x y * det x y = 1 := by rcases unit with e | e <;> simp [e]
  -- The apex is the sum or the difference of the two vectors.
  obtain ⟨z, hz⟩ := exists_cusp (p := x.num + det x y * y.num) (q := x.den + det x y * y.den)
    ⟨-x.den, x.num, Eq.trans (by unfold det; ring) square⟩
  have dets : det y z = -det x y ∧ det z x = -(det x y * det x y) ∨
      det y z = det x y ∧ det z x = det x y * det x y := by
    refine hz.imp ?_ ?_ <;> rintro ⟨e, e'⟩ <;> simp only [det, e, e'] <;> constructor <;> ring
  obtain ⟨yz, zx, pos⟩ : |det y z| = 1 ∧ |det z x| = 1 ∧ ¬ 0 < det y x * det x z * det z y := by
    rw [det_comm x y, det_comm z x, det_comm y z]
    rcases dets with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases unit with u | u <;> simp [e, e', u]
  exact ⟨z, h, yz, zx, (ccw_or_ccw h.ne (Farey.ne yz) (Farey.ne zx).symm).resolve_right fun k => pos k.det_pos⟩

namespace FareyTriangle

theorem farey (h : FareyTriangle x y z) : Farey x y := h.1
theorem ccw (h : FareyTriangle x y z) : Ccw x y z := h.2.2.2
theorem rotate (h : FareyTriangle x y z) : FareyTriangle y z x := ⟨h.2.1, h.2.2.1, h.1, h.ccw.rotate⟩

/-- An edge has only one triangle on its left, since the sides of two would cross. -/
theorem unique (h : FareyTriangle x y z) (h' : FareyTriangle x y z') : z = z' := by
  by_picture [h.ccw, h'.ccw, h.2.1.not_linked h'.2.2.1, h'.2.1.not_linked h.2.2.1]

theorem apex_eq (h : FareyTriangle x y z) : apex x y = z := h.farey.triangle.unique h

end FareyTriangle

theorem fareyTriangle_base : FareyTriangle ⊤ 0 1 :=
  ⟨farey_base, by unfold Farey; rfl, by unfold Farey; rfl,
    .inr (.inl ⟨WithTop.coe_lt_coe.2 zero_lt_one, WithTop.coe_lt_top 1⟩)⟩

end MappingClasses
