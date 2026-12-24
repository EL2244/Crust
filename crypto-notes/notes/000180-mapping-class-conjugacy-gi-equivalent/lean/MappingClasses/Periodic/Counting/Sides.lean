import MappingClasses.Arcs.Basic
import MappingClasses.Circle.Rotation

/-!
# To which side a lift moves an edge

A lift of a periodic class is a rotation, or a root of a non-trivial deck transformation. A rotation moves an edge to
its left side if a whole orbit of triangles lies on that side. A root moves an edge to the left if the deck
transformation does. We prove these two facts from the cyclic order alone.

Throughout this folder, an oriented edge `M` of the Farey tessellation also stands for the triangle on its left.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Equiv

variable {T : Triangulation} {φ : Perm Cusp} {A B E M : Chord} {x y z : Cusp} {n : ℕ}

/-- The chord `A` has an end on the left of `E`. -/
def Reaches (A E : Chord) : Prop := Ccw E.1 E.2 A.1 ∨ Ccw E.1 E.2 A.2

/-- The triangle of `M` lies on the left of `E`. -/
def OnLeft (M E : Chord) : Prop := Reaches M E ∨ M.1 = E.1 ∧ M.2 = E.2

open Classical in
/-- One if the triangle of `M` lies on the left of `E`, and zero if it lies on the right. -/
def side (M E : Chord) : ℤ := if OnLeft M E then 1 else 0

theorem onLeft_smul (h : PreservesOrder φ) : OnLeft (φ • M) (φ • E) ↔ OnLeft M E := by
  simp [OnLeft, Reaches, smul_chord, h.ccw_iff]

theorem side_smul (h : PreservesOrder φ) : side (φ • M) (φ • E) = side M E := by
  rw [side, side, onLeft_smul h]

theorem onLeft_swap (hM : Farey M.1 M.2) (hE : Farey E.1 E.2) : OnLeft M E.swap ↔ ¬ OnLeft M E := by
  simp only [OnLeft, Reaches, Prod.fst_swap, Prod.snd_swap]
  by_picture [hM.ne, hE.ne, hM.not_linked hE]

theorem side_swap (hM : Farey M.1 M.2) (hE : Farey E.1 E.2) : side M E.swap = 1 - side M E := by
  by_cases h : OnLeft M E <;> simp [side, onLeft_swap hM hE, h]

/-- The sides of a triangle all stand for that triangle. -/
theorem side_next (t : FareyTriangle x y z) (hE : Farey E.1 E.2) : side (y, z) E = side (x, y) E := by
  have : OnLeft (y, z) E ↔ OnLeft (x, y) E := by
    simp only [OnLeft, Reaches]
    by_picture [t.ccw, hE.ne, t.farey.not_linked hE, t.rotate.farey.not_linked hE, t.rotate.rotate.farey.not_linked hE]
  rw [side, side, this]

/-- Only the edge itself separates the two triangles at an edge. -/
theorem onLeft_swap_left (h : M ≠ E) (h' : M.swap ≠ E) : OnLeft M.swap E ↔ OnLeft M E := by
  rw [Ne, Prod.ext_iff] at h h'
  rw [OnLeft, OnLeft, or_iff_left h, or_iff_left h']
  exact or_comm

/-- A triangle lies beyond exactly one side of any other triangle, and beyond none of its own. -/
theorem side_triangle (hM : Farey M.1 M.2) (t : FareyTriangle x y z) :
    side M (x, y) + side M (y, z) + side M (z, x) =
      2 + (if M = (x, y) then 1 else 0) + (if M = (y, z) then 1 else 0) + (if M = (z, x) then 1 else 0) := by
  obtain ⟨u, v⟩ := M
  let P (x y z : Cusp) : Prop := OnLeft (u, v) (y, z) ∧ OnLeft (u, v) (z, x) ∧ ¬ (u = y ∧ v = z) ∧ ¬ (u = z ∧ v = x) ∧
    (OnLeft (u, v) (x, y) ↔ u = x ∧ v = y)
  have : P x y z ∨ P y z x ∨ P z x y := by
    have hM : Farey u v := hM
    simp only [P, OnLeft, Reaches]
    by_picture [t.ccw, hM.ne, t.farey.not_linked hM, t.rotate.farey.not_linked hM, t.rotate.rotate.farey.not_linked hM]
  obtain ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ := this <;>
    simp only [side, Prod.mk.injEq, a, b, c, d, e, ite_true, ite_false] <;> split_ifs <;> rfl

/-- The edges that have `A` on their left and `B` on their right. -/
def between (A B : Chord) : Set Chord := {E | Farey E.1 E.2 ∧ OnLeft A E ∧ OnLeft B E.swap}

theorem finite_between (A B : Chord) : (between A B).Finite := by
  have ends (a : Cusp) := (finite_edgesCrossed B.1 a).union (finite_edgesCrossed B.2 a)
  refine ((((ends A.1).union (ends A.2)).insert B.swap).insert A).subset fun E ⟨hE, a, b⟩ => ?_
  simp only [OnLeft, Reaches, edgesCrossed, Prod.fst_swap, Prod.snd_swap, Set.mem_insert_iff, Set.mem_union,
    Set.mem_ofPred_eq, Prod.ext_iff] at a b ⊢
  grind

/-! ## Rotations -/

/-- Under a map of finite order that moves `a`, every orbit meets the half-open interval from `a` to its image. -/
theorem exists_pow_apply_mem (h : PreservesOrder φ) (pos : 0 < n) (pow : φ ^ n = 1) (a u : Cusp) :
    ∃ i : ℤ, (φ ^ i) u = φ a ∨ Ccw a ((φ ^ i) u) (φ a) ∨ φ a = a := by
  by_contra! miss
  have step (j : ℕ) : Ccw u ((φ ^ j) a) ((φ ^ (j + 1)) a) := by
    have ne : (φ ^ (-j : ℤ)) u ≠ a := fun eq => (miss (1 + -j)).1 (by rw [zpow_add, Perm.mul_apply, eq, zpow_one])
    have : Ccw ((φ ^ (-j : ℤ)) u) a (φ a) := by by_picture [ne, miss (-j)]
    simpa [pow_succ] using h.pow j this
  have all (j : ℕ) : Ccw u a ((φ ^ (j + 1)) a) := by
    induction j with
    | zero => exact step 0
    | succ j ih => exact ih.trans (step _)
  simpa [Nat.sub_add_cancel pos, pow] using all (n - 1)

/-- A rotation moves an edge to the left, if a whole orbit of triangles lies there. -/
theorem reaches_of_pow_eq_one (h : PreservesOrder φ) (pos : 0 < n) (pow : φ ^ n = 1) (ne : φ ≠ 1) (hE : E.1 ≠ E.2)
    (left : OnLeft M E) (orbit : ∀ i : ℤ, ¬ OnLeft (φ ^ i • M) E.swap) : Reaches (φ • E) E := by
  obtain ⟨x, y⟩ := E
  have hE : x ≠ y := hE
  have moves (a : Cusp) : φ a ≠ a := fun eq => ne (h.eq_one_of_apply_eq pos pow eq)
  have miss (i : ℤ) : ¬ Ccw y x ((φ ^ i) M.1) := fun c => orbit i (.inl (.inl c))
  have flip : ¬ (φ x = y ∧ φ y = x) := fun ⟨a, b⟩ => orbit 1 (by
    simpa [smul_chord φ (x, y), a, b] using (onLeft_smul h).2 left)
  have end₁ : ¬ Ccw y x (φ x) := by
    obtain ⟨i, hi⟩ := exists_pow_apply_mem h pos pow x M.1
    by_picture [miss i, hi, moves x]
  have end₂ : ¬ Ccw y x (φ y) := by
    obtain ⟨i, hi⟩ := exists_pow_apply_mem h.inv pos (by simp [pow]) (φ y) M.1
    rw [inv_zpow', show φ⁻¹ (φ y) = y by simp] at hi
    obtain eq | hi := hi
    · simpa only [zpow_add, Perm.mul_apply, eq, zpow_one] using miss (1 + -i)
    · by_picture [miss (-i), hi, moves y]
  show Ccw x y (φ x) ∨ Ccw x y (φ y)
  by_picture [hE, end₁, moves x, end₂, moves y, flip]

/-! ## Roots of deck transformations -/

private theorem beyond_pow (h : PreservesOrder φ) (b : Beyond x y (φ x) (φ y)) :
    ∀ k : ℕ, Beyond x y ((φ ^ k) x) ((φ ^ k) y)
  | 0 => .refl x y
  | k + 1 => (beyond_pow h b k).trans ((h.pow k).beyond_iff.2 b)

/-- A deck transformation has only one attracting point, which no commuting map can take across an edge. -/
private theorem eq_one_of_beyond {τ : Perm Cusp} (hτ : τ ∈ T.deck) (h : PreservesOrder φ) (comm : Commute φ τ)
    (hE : Farey x y) (inwards : Beyond x y (τ x) (τ y)) (across : Beyond y x (φ x) (φ y)) : τ = 1 := by
  have order := Triangulation.preservesOrder_of_mem hτ
  obtain ⟨b, hb⟩ : ∃ b, Ccw x y b := ⟨_, hE.triangle.ccw⟩
  have inside {x y u v b : Cusp} (ne : x ≠ y) (h : Beyond x y u v) (c : Ccw u v b) : Ccw x y b := by
    by_picture [ne, h, c]
  have crossed (k : ℕ) : ((τ ^ k)⁻¹ x, (τ ^ k)⁻¹ y) ∈ edgesCrossed (φ b) b := by
    have left := inside hE.ne (beyond_pow order inwards k) (order.pow k hb)
    have right := inside hE.ne.symm across (h left)
    rw [← Perm.mul_apply, (comm.pow_right k).eq] at right
    exact ⟨hE.map (Triangulation.deck_le_modular (inv_mem (pow_mem hτ k))), by simpa using (order.pow k).inv right,
      by simpa using (order.pow k).inv left⟩
  obtain ⟨i, j, lt, eq⟩ := (finite_edgesCrossed (φ b) b).exists_lt_map_eq_of_forall_mem crossed
  have same := Triangulation.deck_ext (inv_mem (pow_mem hτ i)) (inv_mem (pow_mem hτ j)) hE.ne
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact Triangulation.eq_one_of_pow_eq_one hτ (Nat.sub_pos_of_lt lt) (by rw [pow_sub _ lt.le, same, mul_inv_cancel])

/-- A root of a deck transformation moves an edge to the left if the deck transformation does. -/
theorem reaches_of_reaches_pow (h : PreservesOrder φ) (mem : φ ^ n ∈ T.deck) (hE : Farey E.1 E.2)
    (left : Reaches (φ ^ n • E) E) : Reaches (φ • E) E := by
  obtain ⟨x, y⟩ := E
  have hE : Farey x y := hE
  have left : Ccw x y ((φ ^ n) x) ∨ Ccw x y ((φ ^ n) y) := left
  have cases : (Ccw x y (φ x) ∨ Ccw x y (φ y)) ∨ Beyond y x (φ y) (φ x) ∨ Beyond y x (φ x) (φ y) := by
    by_picture [hE.ne, φ.injective.ne hE.ne]
  obtain done | inwards | across := cases
  · exact done
  · exfalso
    by_picture [beyond_pow h inwards n, left]
  exfalso
  have comm := Commute.self_pow φ n
  generalize φ ^ n = τ at mem left comm
  have cases : Beyond x y (τ x) (τ y) ∨ Beyond x y (τ y) (τ x) := by
    by_picture [left, τ.injective.ne hE.ne, hE.not_linked (hE.map (Triangulation.deck_le_modular mem))]
  obtain inwards | back := cases
  · simp [eq_one_of_beyond mem h comm hE inwards across] at left
  -- Now `τ * φ = φ * τ` would map each side of the edge into itself, and one of them properly.
  have first := (Triangulation.preservesOrder_of_mem mem).beyond_iff.2 across
  have second := across.trans (h.beyond_iff.2 back)
  rw [← Perm.mul_apply, ← Perm.mul_apply, comm.eq, Perm.mul_apply, Perm.mul_apply] at second
  by_picture [back, left, first, second]

end MappingClasses.Lefschetz
