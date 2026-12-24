import RelationGap.Group.Gluing

/-!
# The line of finite groups, as a tape

A tape has a matrix of SL₂(𝔽₃) in each cell, and a head. The group G acts on tapes.

* t moves the head one cell to the left.
* a negates the cell to the left of the head.
* An element of B multiplies the cell under the head. Of each pair of matrices ±x, call one positive and the other
  negative. If the cell to the left is negative, then the element is twisted first, by an automorphism that inverts u.

So z and tat⁻¹ both negate the cell under the head, and a conjugates u to its inverse, as it does in S₃. In terms of the
line (6.1), the group Bₙ works on the cell n places to the right of the head. What happens to a cell depends only on the
cells to its left, and this is how the retractions of Lemma 6.3 appear.

The cells are indexed by a ring Z. With ℤ the tape is endless, and with ℤ/2 it is a loop of two cells.
-/

noncomputable section

namespace RelationGap

open SL₂₃ (z twist positive)

@[ext] structure Tape (Z : Type) where
  head : Z
  cell : Z → SL₂₃

namespace Tape

variable {Z : Type} [CommRing Z] [Nontrivial Z] [DecidableEq Z]

/-- The action of a matrix. -/
instance : MulAction SL₂₃ (Tape Z) where
  smul x s :=
    ⟨s.head, fun i => (if i = s.head then (if positive (s.cell (s.head - 1)) then x else twist x) else 1) * s.cell i⟩
  one_smul s := Tape.ext rfl (funext fun i => show ite _ _ _ * _ = _ by simp)
  mul_smul x y s := Tape.ext rfl <| funext fun i => by
    show ite _ _ _ * _ = ite (i = s.head) (ite (positive (ite (s.head - 1 = s.head) _ _ * s.cell (s.head - 1))) _ _) _ *
      (ite _ _ _ * _)
    rw [ite_eq_right (by simp : s.head - 1 ≠ s.head), one_mul]
    split_ifs <;> simp [mul_assoc]

@[simp] theorem smul_head (x : SL₂₃) (s : Tape Z) : (x • s).head = s.head := rfl

theorem smul_cell (x : SL₂₃) (s : Tape Z) (i : Z) :
    (x • s).cell i = (if i = s.head then (if positive (s.cell (s.head - 1)) then x else twist x) else 1) * s.cell i := rfl

/-- The action of a. -/
def negate : Equiv.Perm (Tape Z) :=
  Function.Involutive.toPerm (fun s => ⟨s.head, fun i => (if i = s.head - 1 then z else 1) * s.cell i⟩) fun s =>
    Tape.ext rfl <| funext fun i => by dsimp only; split_ifs <;> simp [← mul_assoc, SL₂₃.z_mul_z]

omit [Nontrivial Z] in
@[simp] theorem negate_apply (s : Tape Z) : negate s = ⟨s.head, fun i => (if i = s.head - 1 then z else 1) * s.cell i⟩ :=
  rfl

/-- The action of t. -/
def move : Equiv.Perm (Tape Z) :=
  ⟨fun s => ⟨s.head - 1, s.cell⟩, fun s => ⟨s.head + 1, s.cell⟩, fun _ => by simp, fun _ => by simp⟩

variable (Z) in
/-- These operations satisfy the relations of G. -/
theorem exists_action : ∃ f : G →* Equiv.Perm (Tape Z),
    f G.a = negate ∧ f G.t = move ∧ f.comp G.ofSL = MulAction.toPermHom SL₂₃ (Tape Z) := by
  set write := MulAction.toPermHom SL₂₃ (Tape Z)
  have square : (negate : Equiv.Perm (Tape Z)) * negate = 1 := Equiv.ext negate.left_inv
  have twists (x) : negate * write x = write (twist x) * negate := Equiv.ext fun s => by
    show negate (x • s) = twist x • negate s
    refine Tape.ext rfl (funext fun i => ?_)
    by_cases hi : i = s.head <;> cases h : positive (s.cell (s.head - 1)) <;>
      simp [smul_cell, hi, h, SL₂₃.positive_z_mul, SL₂₃.twist_twist, eq_sub_iff_add_eq]
  have four : FourRelations negate (negate * write SL₂₃.u) (write SL₂₃.u) (write SL₂₃.v) move := by
    have conj : negate * write SL₂₃.u * negate = write SL₂₃.u⁻¹ := by
      rw [twists, mul_assoc, square, mul_one, SL₂₃.twist_u]
    refine ⟨?_, SL₂₃.braid.map write, ?_, ?_⟩
    · rw [Braid, mul_assoc, conj, twists, twists, ← mul_assoc, ← map_mul]
      congr 2
      decide +kernel
    · rw [eq_mul_inv_iff_mul_eq, twists, SL₂₃.twist_u, map_inv, mul_inv_cancel_left]
    · rw [← map_mul, ← map_pow, SL₂₃.uv_cube, mul_inv_eq_iff_eq_mul]
      refine Equiv.ext fun s => Tape.ext rfl (funext fun i => ?_)
      show (negate s).cell i = (z • (⟨s.head - 1, s.cell⟩ : Tape Z)).cell i
      simp [smul_cell, SL₂₃.twist_z]
  obtain ⟨f, ha, -, hu, hv, ht⟩ := G.exists_hom four ((pow_two _).trans square)
  refine ⟨f, ha, ht, MonoidHom.eq_of_eqOn_dense SL₂₃.generators ?_⟩
  rintro _ (rfl | rfl) <;> simpa

instance : MulAction G (Tape Z) := .compHom _ (exists_action Z).choose

@[simp] theorem a_smul (s : Tape Z) : G.a • s = negate s := DFunLike.congr_fun (exists_action Z).choose_spec.1 s

@[simp] theorem t_smul (s : Tape Z) : G.t • s = ⟨s.head - 1, s.cell⟩ :=
  DFunLike.congr_fun (exists_action Z).choose_spec.2.1 s

@[simp] theorem t_inv_smul (s : Tape Z) : G.t⁻¹ • s = ⟨s.head + 1, s.cell⟩ := inv_smul_eq_iff.2 (by simp)

@[simp] theorem ofSL_smul (x : SL₂₃) (s : Tape Z) : G.ofSL x • s = x • s :=
  DFunLike.congr_fun (DFunLike.congr_fun (exists_action Z).choose_spec.2.2 x) s

/-! ## The finite groups act freely -/

/-- A matrix can be read off from what it does to the cell under the head. -/
theorem eq_one_of_ofSL_smul {x : SL₂₃} {s : Tape Z} (h : G.ofSL x • s = s) : x = 1 := by
  have := congrArg (cell · s.head) h
  simp only [ofSL_smul, smul_cell, ite_true, mul_eq_right] at this
  split_ifs at this
  · exact this
  · rw [← SL₂₃.twist_twist x, this, map_one]

/-- An element of S₃ is a power of u, or else it negates the cell to the left of the head. -/
theorem eq_one_of_ofS₃_smul {x : S₃} {s : Tape Z} (h : G.ofS₃ x • s = s) : x = 1 := by
  have rotation (k : ℕ) : G.ofS₃ ((S₃.a * S₃.b⁻¹) ^ k) = G.ofSL (SL₂₃.u ^ k) := by simp [G.relations.u_eq]
  have forms : ∀ x : S₃, ∃ k : Fin 3, x = (S₃.a * S₃.b⁻¹) ^ k.1 ∨ x = (S₃.a * S₃.b⁻¹) ^ k.1 * S₃.a := by decide +kernel
  obtain ⟨k, rfl | rfl⟩ := forms x
  · rw [(by decide +kernel : ∀ k : Fin 3, SL₂₃.u ^ k.1 = 1 → k.1 = 0) k (eq_one_of_ofSL_smul (rotation k ▸ h)), pow_zero]
  · rw [map_mul, rotation, mul_smul, ofSL_smul] at h
    exact absurd (by simpa [smul_cell] using congrArg (cell · (s.head - 1)) h) (by decide +kernel : z ≠ 1)

/-- A subgroup of G that fixes a tape is free. -/
theorem isFreeGroup_of_fixes {H : Subgroup G} (s : Tape Z) (h : ∀ g ∈ H, g • s = s) : IsFreeGroup H := by
  refine G.isFreeGroup fun x hx g mem => ?_
  have fixed : x • g • s = g • s := by simpa [mul_smul, inv_smul_eq_iff] using h _ mem
  rw [← G.range_ofS₃, ← G.range_ofSL] at hx
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hx
  · rw [eq_one_of_ofS₃_smul fixed, map_one]
  · rw [eq_one_of_ofSL_smul fixed, map_one]

variable (Z) in
/-- The head is at 0, and every cell holds the identity matrix. -/
def blank : Tape Z := ⟨0, fun _ => 1⟩

instance {Z : Type} [Finite Z] : Finite (Tape Z) :=
  .of_surjective (fun p : Z × (Z → SL₂₃) => ⟨p.1, p.2⟩) fun s => ⟨(s.head, s.cell), rfl⟩

end Tape

end RelationGap
