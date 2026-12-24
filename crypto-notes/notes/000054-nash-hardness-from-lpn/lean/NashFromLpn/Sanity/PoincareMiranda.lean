import Shared.Complexity.Math.F2

/-!
# The theorem of Poincaré and Miranda, on a grid

There is a bit `f i x` for each direction `i` and each point `x` of a grid with side `M`. It is 0 on the bottom face in that
direction and 1 on the top face. Then on some unit cube none of these bits is constant. This is a form of Sperner's lemma.

The form `df₁ ∧ ⋯ ∧ dfₙ` vanishes on all other cubes, so it is enough that its sum over the grid is 1, modulo 2. By Stokes's
formula this sum equals that of `df₂ ∧ ⋯ ∧ dfₙ` over the first top face, and so on down to the top corner, where it is 1.
-/

noncomputable section
namespace NashFromLpn.PoincareMiranda
open Complexity Finset Function

variable {ι : Type} [DecidableEq ι]

/-! ## Forms -/

/-- A form gives a bit to each unit cube. The cube is named by its lowest corner and its set of directions. -/
abbrev Form (ι : Type) : Type := (ι → ℕ) → Finset ι → F2

/-- The neighbor of `x` in the direction `i`. -/
def step (x : ι → ℕ) (i : ι) : ι → ℕ := update x i (x i + 1)

/-- The point `y` is a corner of the cube at `x` with the directions `S`. -/
def IsCorner (x : ι → ℕ) (S : Finset ι) (y : ι → ℕ) : Prop := ∀ i, y i = x i ∨ i ∈ S ∧ y i = x i + 1

theorem IsCorner.lowest {x : ι → ℕ} {S : Finset ι} : IsCorner x S x := fun _ => .inl rfl

theorem IsCorner.of_face {x y : ι → ℕ} {S : Finset ι} {j : ι} (hj : j ∈ S) (h : IsCorner (step x j) (S.erase j) y) :
    IsCorner x S y := fun i => by
  have := h i
  simp only [step, update_apply] at this
  grind

/-- The derivative of a form is its sum over the faces of a cube. -/
def d (φ : Form ι) : Form ι := fun x S => ∑ i ∈ S, (φ (step x i) (S.erase i) - φ x (S.erase i))

/-- A sum over ordered pairs vanishes modulo 2 if the order does not matter. -/
theorem sum_pairs_eq_zero {g : ι → ι → F2} (symmetric : ∀ i j, g i j = g j i) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = 0 := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S new ih =>
    have row (i) (hi : i ∈ S) : ∑ j ∈ (insert a S).erase i, g i j = g a i + ∑ j ∈ S.erase i, g i j := by
      rw [erase_insert_of_ne (by grind), sum_insert (by grind), symmetric]
    rw [sum_insert new, erase_insert new, sum_congr rfl row, sum_add_distrib, ih, add_zero, CharTwo.add_self_eq_zero]

/-- Each face of a face is counted twice. -/
theorem d_d (φ : Form ι) (x : ι → ℕ) (S : Finset ι) : d (d φ) x S = 0 := by
  simp only [d, ← sum_sub_distrib]
  refine sum_pairs_eq_zero (fun i j => ?_) S
  have commute : step (step x i) j = step (step x j) i := by
    funext k
    simp only [step, update_apply]
    grind
  rw [erase_right_comm, commute]
  ring

variable (f : ι → (ι → ℕ) → F2)

/-- The product of the forms `d (f i)`, for the directions `i` in a list. -/
def wedge : List ι → Form ι
  | [] => fun _ _ => 1
  | i :: l => d fun x S => f i x * wedge l x S

theorem d_wedge (l : List ι) (x : ι → ℕ) (S : Finset ι) : d (wedge f l) x S = 0 := by
  cases l
  exacts [sum_eq_zero fun _ _ => sub_self _, d_d ..]

/-- The product rule. -/
theorem wedge_cons (i : ι) (l : List ι) (x : ι → ℕ) (S : Finset ι) :
    wedge f (i :: l) x S = ∑ j ∈ S, (f i (step x j) - f i x) * wedge f l (step x j) (S.erase j) := by
  rw [← sub_eq_zero, ← mul_zero (f i x), ← d_wedge f l x S, wedge, d, d, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The product vanishes on a cube on which one of its bits is constant. -/
theorem wedge_eq_zero {i : ι} {l : List ι} (mem : i ∈ l) {x : ι → ℕ} {S : Finset ι} {c : F2}
    (constant : ∀ y, IsCorner x S y → f i y = c) : wedge f l x S = 0 := by
  induction l generalizing x S with
  | nil => cases mem
  | cons a l ih =>
    refine (wedge_cons ..).trans (sum_eq_zero fun j hj => ?_)
    obtain rfl | later := List.mem_cons.1 mem
    · rw [constant x .lowest, constant (step x j) (.of_face hj .lowest), sub_self, zero_mul]
    · rw [ih later fun y corner => constant y (.of_face hj corner), mul_zero]

/-! ## Sums over the grid -/

variable [Fintype ι] (M : ℕ)

/-- The lowest corners of the cubes that tile the top face with the directions `S`. -/
def face (S : Finset ι) : Finset (ι → ℕ) := Fintype.piFinset fun i => if i ∈ S then range M else {M}

theorem mem_face {S : Finset ι} {x : ι → ℕ} : x ∈ face M S ↔ ∀ i, if i ∈ S then x i < M else x i = M :=
  Fintype.mem_piFinset.trans (forall_congr' fun i => by split_ifs <;> simp)

theorem update_top {S : Finset ι} {x : ι → ℕ} {i : ι} (hx : x ∈ face M S) (other : i ∉ S) : update x i M = x :=
  update_eq_self_iff.2 (Eq.symm (by simpa [other] using (mem_face M).1 hx i))

/-- **Stokes's formula.** In each direction the sum telescopes. -/
theorem stokes (φ : Form ι) (S : Finset ι) : ∑ x ∈ face M S, d φ x S =
    ∑ i ∈ S, ∑ x ∈ face M (S.erase i), (φ (update x i M) (S.erase i) - φ (update x i 0) (S.erase i)) := by
  refine sum_comm.trans (sum_congr rfl fun i hi => ?_)
  rw [← sum_congr rfl fun x _ => sum_range_sub (fun a => φ (update x i a) (S.erase i)) M, ← sum_product']
  refine sum_nbij' (fun x => (update x i M, x i)) (fun p => update p.1 i p.2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product, mem_face, mem_range, update_apply]
    grind
  · simp only [mem_product, mem_face, mem_range, update_apply]
    grind
  · simp
  · intro p hp
    simp [update_top M (mem_product.1 hp).1 (notMem_erase i S)]
  · simp [step]

variable {f M} (bottom : ∀ i x, x i = 0 → f i x = 0) (top : ∀ i x, x i = M → f i x = 1)
include bottom top

/-- On the top face with any set of directions, the product for those directions has the sum 1. -/
theorem sum_wedge {l : List ι} (distinct : l.Nodup) : ∑ x ∈ face M l.toFinset, wedge f l x l.toFinset = 1 := by
  induction l with
  | nil => simp [wedge, face]
  | cons i l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    rw [← List.mem_toFinset] at new
    -- On the two faces in any other direction `j`, the bit `f j` is constant.
    have side {j : ι} (hj : j ∈ l.toFinset) {a : ℕ} {c : F2} (constant : ∀ y, y j = a → f j y = c) (x : ι → ℕ) :
        wedge f l (update x j a) ((insert i l.toFinset).erase j) = 0 :=
      wedge_eq_zero f (List.mem_toFinset.1 hj) fun y corner => constant y (by simpa using corner j)
    rw [wedge, stokes, List.toFinset_cons, sum_insert new, erase_insert new,
      sum_eq_zero (s := l.toFinset) fun j hj => by simp [side hj (bottom j), side hj (top j)]]
    rw [add_zero, ← ih distinct]
    refine sum_congr rfl fun x hx => ?_
    rw [top i (update x i M) (update_self ..), bottom i (update x i 0) (update_self ..), update_top M hx new]
    ring

end PoincareMiranda

open Complexity PoincareMiranda in
/-- **Poincaré–Miranda.** If each property `high i` fails on the bottom face in the direction `i` and holds on the top face, then
each of them both holds and fails somewhere on one unit cube. -/
theorem poincare_miranda {ι : Type} [Fintype ι] (M : ℕ) (high : ι → (ι → ℕ) → Prop)
    (bottom : ∀ i x, x i = 0 → ¬high i x) (top : ∀ i x, x i = M → high i x) :
    ∃ x : ι → ℕ, ∀ i, x i < M ∧ (∃ y ∈ Set.Icc x (x + 1), high i y) ∧ ∃ y ∈ Set.Icc x (x + 1), ¬high i y := by
  classical
  have odd := sum_wedge (f := fun i x => if high i x then 1 else 0) (fun i x h => ite_eq_right (bottom i x h))
    (fun i x h => ite_eq_left (top i x h)) Finset.univ.nodup_toList
  rw [Finset.toList_toFinset] at odd
  obtain ⟨x, inside, counted⟩ := Finset.exists_ne_zero_of_sum_ne_zero (odd.trans_ne one_ne_zero)
  have near {y : ι → ℕ} (corner : IsCorner x .univ y) : y ∈ Set.Icc x (x + 1) :=
    ⟨fun i => show x i ≤ y i by have := corner i; omega, fun i => show y i ≤ x i + 1 by have := corner i; omega⟩
  refine ⟨x, fun i => ⟨by simpa using (mem_face M).1 inside i, ?_, ?_⟩⟩ <;> by_contra never
  · exact counted (wedge_eq_zero _ (i := i) (by simp) fun y corner => ite_eq_right fun h => never ⟨y, near corner, h⟩)
  · exact counted (wedge_eq_zero _ (i := i) (by simp) fun y corner => ite_eq_left (by_contra fun h => never ⟨y, near corner, h⟩))

end NashFromLpn
