import MappingClasses.Periodic.Counting.Sides
import MappingClasses.Compute.Chords

/-!
# An invariant angle between chords

We have no invariant metric, and yet must tell by what angle a lift rotates. The Rademacher function counts left turns
less right turns in the tree of Farey triangles. It gives an angle between any two chords, in sixths of a turn, which
deck transformations preserve. Angles are additive, except for a full turn that depends only on the cyclic order of the
initial points.

We sum this angle over the `n` powers of a periodic class. The sum is preserved by all lifts of the class, and is
additive modulo `6 n`. So a lift turns all chords by the same angle, and for a rotation this is its angle of rotation.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Equiv Triangulation

variable {T : Triangulation} {h φ γ : Perm Cusp} {A B C E F : Chord} {a b c x y z : Cusp} {n : ℕ}

/-! ## Full turns -/

/-- One if the way from `a` counterclockwise to `b` leaves `∞` behind. -/
def wraps (a b : Cusp) : ℤ := if b < a then 1 else 0

/-- One if the way from `a` to `b` and on to `c` is a full turn longer than the way from `a` to `c`. -/
def euler (a b c : Cusp) : ℤ := wraps a b + wraps b c - wraps a c

open Classical in
theorem euler_eq (a b c : Cusp) : euler a b c = if Ccw a c b ∨ c = a ∧ b ≠ a then 1 else 0 := by
  unfold euler wraps
  split_ifs with h₁ h₂ h₃ h₄ h₄ h₃ h₄ h₄ h₂ h₃ h₄ h₄ h₃ h₄ h₄ <;> first | rfl | (exfalso; by_picture [h₁, h₂, h₃, h₄])

theorem euler_apply (order : PreservesOrder φ) (a b c : Cusp) : euler (φ a) (φ b) (φ c) = euler a b c := by
  classical
  rw [euler_eq, euler_eq]
  exact if_congr (by simp [order.ccw_iff]) rfl rfl

theorem wraps_self (a : Cusp) : wraps a a = 0 := ite_eq_right (lt_irrefl a)

theorem wraps_swap (ne : a ≠ b) : wraps a b + wraps b a = 1 := by
  simpa [euler, wraps_self, ne.symm] using euler_eq a b a

theorem wraps_add (direct : ¬ (Ccw a c b ∨ c = a ∧ b ≠ a)) : wraps a b + wraps b c = wraps a c :=
  sub_eq_zero.1 ((euler_eq a b c).trans (ite_eq_right direct))

theorem wraps_triangle (ccw : Ccw a b c) : wraps a b + wraps b c + wraps c a = 1 := by
  rw [wraps_add (by by_picture [ccw]), wraps_swap ccw.ne₁₃]

/-! ## The angle between two edges -/

theorem exists_rademacher : ∃ w : Chord → ℤ, w (⊤, 0) = 0 ∧
    (∀ x y, Farey x y → w (y, x) = w (x, y) + 3 - 6 * wraps x y) ∧
    ∀ x y z, FareyTriangle x y z → w (y, z) = w (x, y) + 2 - 6 * wraps x y :=
  have ⟨w, spec⟩ := farey_base.exists_rec (0 : ℤ) (fun x y s => s + 3 - 6 * wraps x y)
    (fun x y s => s + 2 - 6 * wraps x y)
    (fun x y s e => by have := wraps_swap e.ne; omega) fun x y z s t => by have := wraps_triangle t.ccw; omega
  ⟨fun E => w E.1 E.2, spec⟩

/-- The direction of an edge. Reversing an edge turns it by three sixths, and passing to the next side by two. -/
@[irreducible] def rademacher : Chord → ℤ := exists_rademacher.choose

unseal rademacher in
theorem rademacher_base : rademacher (⊤, 0) = 0 := exists_rademacher.choose_spec.1

unseal rademacher in
theorem rademacher_rev (e : Farey x y) : rademacher (y, x) = rademacher (x, y) + 3 - 6 * wraps x y :=
  exists_rademacher.choose_spec.2.1 x y e

unseal rademacher in
theorem rademacher_next (t : FareyTriangle x y z) : rademacher (y, z) = rademacher (x, y) + 2 - 6 * wraps x y :=
  exists_rademacher.choose_spec.2.2 x y z t

/-- Along a walk, the direction changes by the left turns less the right turns, up to a full turn. -/
theorem rademacher_walkEdge (hE : Farey E.1 E.2) (w : List Bool) : rademacher (walkEdge E w) - rademacher E =
    (w.map fun t => if t then 1 else -1).sum + 6 * wraps (walkEdge E w).1 E.1 := by
  induction w generalizing E with
  | nil => simp [wraps_self]
  | cons t w ih =>
    have hF := farey_turnEdge hE t
    have rest := ih hF
    have add := wraps_add (a := (walkEdge (turnEdge E t) w).1) (b := (turnEdge E t).1) (c := E.1) (by
      have first : Beyond E.1 E.2 (turnEdge E t).1 (turnEdge E t).2 := beyond_walkEdge hE [t]
      by_picture [hE.ne, first, beyond_walkEdge hF w])
    have step : rademacher (turnEdge E t) - rademacher E = (if t then 1 else -1) + 6 * wraps (turnEdge E t).1 E.1 := by
      obtain ⟨x, y⟩ := E
      have tri : FareyTriangle x y (apex x y) := hE.triangle
      have := wraps_triangle tri.ccw
      cases t <;> simp [turnEdge, rademacher_rev tri.rotate.farey, rademacher_rev tri.rotate.rotate.farey,
        rademacher_next tri.rotate, rademacher_next tri, wraps_self] <;> omega
    rw [walkEdge_cons, List.map_cons, List.sum_cons]
    omega

/-- The angle from `E` to `F`, if the initial point travels counterclockwise. -/
def edgeAngle (E F : Chord) : ℤ := rademacher F - rademacher E + 6 * wraps E.1 F.1

/-- The modular group preserves the angle between edges. -/
theorem edgeAngle_smul (hγ : γ ∈ modular) (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) :
    edgeAngle (γ • E) (γ • F) = edgeAngle E F := by
  have same := euler_apply (modular.preservesOrder hγ) E.1
  refine hE.induction (P := fun x y => edgeAngle (γ E.1, γ E.2) (γ x, γ y) = edgeAngle E (x, y))
    (by simp [edgeAngle, wraps_self]) (fun x y e => ?_) (fun x y z t => ?_) hF <;> specialize same x y
  · simp only [edgeAngle, euler, rademacher_rev e, rademacher_rev (e.map hγ)] at same ⊢
    omega
  · simp only [edgeAngle, euler, rademacher_next t, rademacher_next (t.map hγ)] at same ⊢
    omega

/-! ## The angle between two chords -/

/-- A chord starts along this edge, or in the corner on its left. -/
def startEdge (A : Chord) : Chord := (A.1, cornerOf A.1 A.2)

theorem farey_startEdge (hA : A.1 ≠ A.2) : Farey (startEdge A).1 (startEdge A).2 := (cornerOf_spec hA).1

theorem startEdge_smul (hγ : γ ∈ T.deck) (A : Chord) : startEdge (γ • A) = γ • startEdge A :=
  Prod.ext rfl (modular.cornerOf_apply (deck_le_modular hγ) A.1 A.2)

theorem smul_ne (φ : Perm Cusp) (hA : A.1 ≠ A.2) : (φ • A).1 ≠ (φ • A).2 := φ.injective.ne hA

/-- The angle from `A` to `B`, added up over the first `n` powers of `h`. A full turn is `6 * n`. -/
def angle (h : Perm Cusp) (n : ℕ) (A B : Chord) : ℤ :=
  ∑ i ∈ Finset.range n, edgeAngle (startEdge (h ^ i • A)) (startEdge (h ^ i • B))

theorem edgeAngle_startEdge_smul (hγ : γ ∈ T.deck) (hA : A.1 ≠ A.2) (hB : B.1 ≠ B.2) :
    edgeAngle (startEdge (γ • A)) (startEdge (γ • B)) = edgeAngle (startEdge A) (startEdge B) := by
  rw [startEdge_smul hγ, startEdge_smul hγ]
  exact edgeAngle_smul (deck_le_modular hγ) (farey_startEdge hA) (farey_startEdge hB)

/-- Angles are additive up to full turns. -/
theorem angle_add (order : PreservesOrder h) (n : ℕ) (A B C : Chord) :
    angle h n A B + angle h n B C ≡ angle h n A C [ZMOD 6 * n] := by
  refine (Int.modEq_iff_dvd.2 ⟨euler A.1 B.1 C.1, ?_⟩).symm
  rw [angle, angle, angle, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (g := fun _ => 6 * euler A.1 B.1 C.1) fun i _ => ?_]
  · simp [mul_assoc, mul_left_comm]
  · rw [← euler_apply (order.pow i)]
    simp only [edgeAngle, euler, startEdge, smul_chord]
    omega

theorem angle_deck_smul (hh : IsLift T T h) (hγ : γ ∈ T.deck) (hA : A.1 ≠ A.2) (hB : B.1 ≠ B.2) :
    angle h n (γ • A) (γ • B) = angle h n A B :=
  Finset.sum_congr rfl fun i _ => by
    simpa only [mul_smul, inv_smul_smul] using
      edgeAngle_startEdge_smul ((hh.pow i).conj_mem hγ) (smul_ne (h ^ i) hA) (smul_ne (h ^ i) hB)

/-- The angle depends only on the class. -/
theorem angle_congr (hh : IsLift T T h) (hφ : φ * h⁻¹ ∈ T.deck) (hA : A.1 ≠ A.2) (hB : B.1 ≠ B.2) :
    angle φ n A B = angle h n A B :=
  Finset.sum_congr rfl fun i _ => by
    simpa only [mul_smul, inv_smul_smul] using
      edgeAngle_startEdge_smul (hh.pow_mul_inv_mem hφ i) (smul_ne (h ^ i) hA) (smul_ne (h ^ i) hB)

/-- Every lift of a periodic class preserves the angle. -/
theorem angle_smul (hh : IsLift T T h) (periodic : h ^ n ∈ T.deck) (hφ : φ * h⁻¹ ∈ T.deck) (hA : A.1 ≠ A.2)
    (hB : B.1 ≠ B.2) : angle h n (φ • A) (φ • B) = angle h n A B := by
  have same := angle_deck_smul (n := n) hh hφ (smul_ne h hA) (smul_ne h hB)
  have shift := Finset.sum_range_sub (fun i => edgeAngle (startEdge (h ^ i • A)) (startEdge (h ^ i • B))) n
  simp only [mul_smul, inv_smul_smul, Finset.sum_sub_distrib, pow_succ, pow_zero, one_smul,
    edgeAngle_startEdge_smul periodic hA hB, sub_self] at same shift
  exact same.trans (sub_eq_zero.1 shift)

/-- So it turns all chords by the same angle. -/
theorem angle_smul_modEq (hh : IsLift T T h) (periodic : h ^ n ∈ T.deck) (hφ : φ * h⁻¹ ∈ T.deck) (hA : A.1 ≠ A.2)
    (hB : B.1 ≠ B.2) : angle h n A (φ • A) ≡ angle h n B (φ • B) [ZMOD 6 * n] := by
  have := (angle_add hh.preservesOrder n A (φ • A) (φ • B)).trans (angle_add hh.preservesOrder n A B (φ • B)).symm
  rw [angle_smul hh periodic hφ hA hB, add_comm] at this
  exact this.add_left_cancel' _

/-! ## The angle of a rotation -/

open Classical in
/-- If `φ ^ n = 1`, and `n` steps take a point `k` times around the circle, then `φ` turns a chord by `6 * k`. -/
theorem angle_of_pow_eq_one (pow : φ ^ n = 1) (A : Chord) : angle φ n A (φ • A) =
    6 * ((Finset.range n).filter fun i =>
      Ccw ((φ ^ i) A.1) A.1 ((φ ^ i) (φ A.1)) ∨ A.1 = (φ ^ i) A.1 ∧ (φ ^ i) (φ A.1) ≠ (φ ^ i) A.1).card := by
  have closed := Finset.sum_range_sub (fun i => rademacher (startEdge (φ ^ i • A)) - 6 * wraps ((φ ^ i) A.1) A.1) n
  rw [pow, pow_zero, sub_self] at closed
  rw [← sub_eq_zero, ← closed, ← Finset.sum_boole, Finset.mul_sum, angle, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← euler_eq]
  simp only [edgeAngle, euler, startEdge, smul_chord, pow_succ, Perm.mul_apply]
  omega

/-- The rotations by the least positive angle are those that turn a chord by `6` parts in `6 * n`. -/
theorem isRotation_iff_angle (order : PreservesOrder φ) (pos : 0 < n) (pow : φ ^ n = 1) (ne : φ ≠ 1) (A : Chord) :
    IsRotation φ n ↔ angle φ n A (φ • A) ≡ 6 [ZMOD 6 * n] := by
  classical
  obtain ⟨I, sub, mem, eq⟩ : ∃ I ⊆ Finset.range n,
      (∀ i < n, i ∈ I ↔ Ccw A.1 ((φ ^ (n - i)) A.1) (φ A.1) ∨ φ ^ i = 1) ∧ angle φ n A (φ • A) = 6 * I.card := by
    refine ⟨_, Finset.filter_subset _ _, fun i lt => ?_, angle_of_pow_eq_one pow A⟩
    rw [Finset.mem_filter, and_iff_right (Finset.mem_range.2 lt), ← (order.pow i).ccw_iff (x := A.1),
      ← Perm.mul_apply _ (φ ^ _), ← pow_add, Nat.add_sub_cancel' lt.le, pow]
    exact or_congr_right ⟨fun a => (order.pow i).eq_one_of_apply_eq pos (by rw [pow_right_comm, pow, one_pow]) a.1.symm,
      fun one => one ▸ ⟨rfl, fun eq => ne (order.eq_one_of_apply_eq pos pow eq)⟩⟩
  have zero : 0 ∈ I := (mem 0 pos).2 (.inr rfl)
  have once : 6 * (I.card : ℤ) ≡ 6 [ZMOD 6 * n] ↔ ∀ i ∈ I, i = 0 := by
    have le := Finset.card_range n ▸ Finset.card_le_card sub
    have ge := Finset.card_pos.2 ⟨0, zero⟩
    refine ⟨fun mod i hi => Finset.card_le_one.1 ?_ i hi 0 zero, fun only => ?_⟩
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) mod.symm.dvd
      omega
    · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨zero, only⟩]
      rfl
  rw [eq, once]
  refine ⟨fun r i hi => ?_, fun only => ?_⟩
  · have lt := Finset.mem_range.1 (sub hi)
    exact Nat.eq_zero_of_dvd_of_lt
      (r.orderOf_eq ▸ orderOf_dvd_of_pow_eq_one (((mem i lt).1 hi).resolve_left (r.next _ _))) lt
  have least : orderOf φ = n :=
    (orderOf_eq_iff pos).2 ⟨pow, fun i lt pos one => pos.ne' (only i ((mem i lt).2 (.inr one)))⟩
  have : n ≠ 1 := fun one => ne (by simpa [one] using pow)
  refine order.isRotation (x := A.1) (by omega) least fun k ccw => ?_
  rw [← pow_mod_orderOf, least] at ccw
  have lt := Nat.mod_lt k pos
  have : k % n ≠ 0 := fun zero => by simp [zero] at ccw
  have := only (n - k % n) ((mem _ (by omega)).2 (.inl (by rwa [Nat.sub_sub_self lt.le])))
  omega

end MappingClasses.Lefschetz
