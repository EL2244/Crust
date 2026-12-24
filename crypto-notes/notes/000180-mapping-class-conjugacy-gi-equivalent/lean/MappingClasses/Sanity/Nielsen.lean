import Shared.Algebra.Groups.ReducedWords

/-!
# Pairs with a given commutator

Nielsen showed that every pair `(u, v)` in the free group on `a` and `b` with `u v u⁻¹ v⁻¹ = a b a⁻¹ b⁻¹` arises from
`(a, b)` by repeatedly multiplying one member by the other or its inverse. If no such move shortens the pair, then so
little cancels in the commutator that `u` and `v` have at most two letters each.
-/

noncomputable section

namespace MappingClasses.Sanity

open FreeGroup

variable {α : Type} [DecidableEq α]

/-- The length of the longest common prefix. -/
private def common : List α → List α → ℕ
  | a :: x, b :: y => if a = b then common x y + 1 else 0
  | _, _ => 0

private theorem min_common_le (x y z : List α) : min (common x y) (common y z) ≤ common x z := by
  induction x generalizing y z <;> cases y <;> cases z <;> grind [common]

private theorem getElem?_of_lt_common {x y : List α} {i : ℕ} (h : i < common x y) : x[i]? = y[i]? := by
  induction x generalizing y i <;> cases y <;> cases i <;> grind [common]

private theorem norm_inv_mul (g h : FreeGroup α) : (g⁻¹ * h).norm + 2 * common g.toWord h.toWord = g.norm + h.norm := by
  obtain ⟨x, hx, rfl⟩ := exists_isReduced g
  obtain ⟨y, hy, rfl⟩ := exists_isReduced h
  have length {w : List (α × Bool)} (h : IsReduced w) : (mk w).norm = w.length := by
    rw [FreeGroup.norm, toWord_mk, h.reduce_eq]
  rw [length hx, length hy, toWord_mk, toWord_mk, hx.reduce_eq, hy.reduce_eq]
  induction x generalizing y with
  | nil => simp [common, length hy]
  | cons a x ih =>
    obtain _ | ⟨b, y⟩ := y
    · rw [← one_eq_mk, mul_one, norm_inv_eq, length hx]
      rfl
    obtain rfl | ne := eq_or_ne a b
    · have := ih hx.tail y hy.tail
      rw [mk_cons a x, mk_cons a y, mul_inv_rev, mul_assoc, inv_mul_cancel_left, common, ite_eq_left rfl]
      simp only [List.length_cons]
      omega
    have back : IsReduced (invRev (a :: x)) := by
      rw [← hx.reduce_eq, ← toWord_mk, ← toWord_inv]
      exact isReduced_toWord
    rw [inv_mk, mul_mk, length (List.IsChain.append back hy (by simp [invRev]; grind))]
    simp [common, ne]

/-- The four-point condition in the Cayley tree. -/
private theorem four_points (x y z : FreeGroup α) :
    (x * y).norm + (y * z).norm ≤ max (x.norm + z.norm) ((x * y * z).norm + y.norm) := by
  have := min_common_le x⁻¹.toWord (y * z).toWord y.toWord
  have h₁ := norm_inv_mul x⁻¹ (y * z)
  have h₂ := norm_inv_mul (y * z) y
  have h₃ := norm_inv_mul x⁻¹ y
  simp only [inv_inv, norm_inv_eq, mul_inv_rev, inv_mul_cancel_right, ← mul_assoc] at h₁ h₂ h₃
  omega

/-- A reduced word cannot cancel against itself as far as its middle. -/
private theorem norm_lt_norm_mul_self {g : FreeGroup α} (ne : g ≠ 1) : g.norm < (g * g).norm := by
  have total := norm_inv_mul g⁻¹ g
  rw [inv_inv, norm_inv_eq, toWord_inv] at total
  have pos := mt FreeGroup.norm_eq_zero.1 ne
  have reduced : IsReduced g.toWord := isReduced_toWord
  rw [show g.norm = g.toWord.length from rfl] at total pos ⊢
  generalize g.toWord = w at *
  by_contra short
  obtain ⟨i, hi⟩ : ∃ i, w.length = 2 * i + 1 ∨ w.length = 2 * i + 2 := ⟨(w.length - 1) / 2, by omega⟩
  have middle := getElem?_of_lt_common (x := invRev w) (y := w) (i := i) (by omega)
  rw [invRev, List.getElem?_reverse (by simp; omega), List.length_map, List.getElem?_map] at middle
  obtain odd | even := hi
  · rw [show w.length - 1 - i = i by omega, List.getElem?_eq_getElem (by omega)] at middle
    simp [Prod.ext_iff] at middle
  · rw [show w.length - 1 - i = i + 1 by omega, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at middle
    simpa [← Option.some.inj middle] using List.IsChain.getElem reduced i (by omega)

/-- If the commutator has four letters and no move shortens the pair, then both members are short. -/
private theorem short_of_minimal {u v : FreeGroup α} (four : (u * v * u⁻¹ * v⁻¹).norm = 4)
    (h₁ : u.norm ≤ (u * v).norm) (h₂ : u.norm ≤ (u * v⁻¹).norm) (h₃ : v.norm ≤ (v * u).norm)
    (h₄ : v.norm ≤ (v * u⁻¹).norm) : u.norm ≤ 2 ∧ v.norm ≤ 2 := by
  have middle {u v : FreeGroup α} (ne : v ≠ 1) (h : u.norm ≤ (u * v).norm) (h' : u.norm ≤ (v * u⁻¹).norm) :
      2 * u.norm + 2 ≤ (u * v).norm + (v * u⁻¹).norm := by
    have strict : 2 * u.norm < (u * v).norm + (v * u⁻¹).norm := by
      have := norm_lt_norm_mul_self ne
      have square := four_points (v * u⁻¹) (u * v) v⁻¹
      simp only [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right, norm_inv_eq] at square
      omega
    have parity := And.intro (norm_inv_mul u⁻¹ v) (norm_inv_mul v⁻¹ u⁻¹)
    simp only [inv_inv, norm_inv_eq] at parity
    generalize common u⁻¹.toWord _ = i, common v⁻¹.toWord _ = j at parity
    omega
  have same : (u * v⁻¹).norm = (v * u⁻¹).norm := by rw [← norm_inv_eq, mul_inv_rev, inv_inv]
  have := middle (v := v) (by rintro rfl; simp at four) h₁ (same ▸ h₂)
  have := middle (v := u) (by rintro rfl; simp at four) h₃ (same ▸ h₄)
  have whole := And.intro (four_points u v u⁻¹) (four_points (u * v) u⁻¹ v⁻¹)
  simp only [← mul_inv_rev, norm_inv_eq] at whole
  omega

/-- The pair has the same commutator as the two generators. -/
abbrev IsHandle (u v : FreeGroup (Fin 2)) : Prop := u * v * u⁻¹ * v⁻¹ = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹

variable {u v : FreeGroup (Fin 2)}

theorem IsHandle.left (h : IsHandle u v) (k : ℤ) : IsHandle (u * v ^ k) v := .trans (by group) h

theorem IsHandle.right (h : IsHandle u v) (k : ℤ) : IsHandle u (v * u ^ k) := .trans (by group) h

set_option synthInstance.maxSize 1000 in
/-- **Nielsen's theorem.** The moves `u ↦ u v` and `v ↦ v u` connect all such pairs. -/
theorem IsHandle.induction {P : FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop} (base : P (of 0) (of 1))
    (left : ∀ u v, IsHandle u v → (P (u * v) v ↔ P u v)) (right : ∀ u v, IsHandle u v → (P u (v * u) ↔ P u v))
    (h : IsHandle u v) : P u v := by
  induction size : u.norm + v.norm using Nat.strong_induction_on generalizing u v with | _ n ih
  -- If one of the moves or its inverse shortens the pair, we use induction.
  obtain lt | h₁ := lt_or_ge (u * v).norm u.norm
  · exact (left u v h).1 (ih _ (by omega) (by simpa using h.left 1) rfl)
  obtain lt | h₂ := lt_or_ge (u * v⁻¹).norm u.norm
  · simpa using (left _ _ (h.left (-1))).2 (ih _ (by simp; omega) (h.left (-1)) rfl)
  obtain lt | h₃ := lt_or_ge (v * u).norm v.norm
  · exact (right u v h).1 (ih _ (by omega) (by simpa using h.right 1) rfl)
  obtain lt | h₄ := lt_or_ge (v * u⁻¹).norm v.norm
  · simpa using (right _ _ (h.right (-1))).2 (ih _ (by simp; omega) (h.right (-1)) rfl)
  -- Otherwise we go through all pairs of short words. Three remain, and these are at most two moves from `(a, b)`.
  obtain ⟨hu, hv⟩ := short_of_minimal (by rw [h]; decide +kernel) h₁ h₂ h₃ h₄
  let letters : List (List (Fin 2 × Bool)) := [[], [(0, true)], [(0, false)], [(1, true)], [(1, false)]]
  let words := letters.flatMap fun x => letters.map fun y => mk (x ++ y)
  have listed {g : FreeGroup (Fin 2)} (short : g.toWord.length ≤ 2) : g ∈ words := by
    have all : mk [] ∈ words ∧ ∀ i s, mk [(i, s)] ∈ words ∧ ∀ j t, mk [(i, s), (j, t)] ∈ words := by decide +kernel
    rw [← mk_toWord (x := g)]
    match g.toWord, short with
    | [], _ => exact all.1
    | [(i, s)], _ => exact (all.2 i s).1
    | [(i, s), (j, t)], _ => exact (all.2 i s).2 j t
  have table : ∀ u ∈ words, ∀ v ∈ words, IsHandle u v → u.norm ≤ (u * v).norm → u.norm ≤ (u * v⁻¹).norm →
      v.norm ≤ (v * u).norm → v.norm ≤ (v * u⁻¹).norm →
      u = of 0 ∧ v = of 1 ∨ u = of 0 * of 1 ∧ v = (of 0)⁻¹ ∨ u = (of 1)⁻¹ ∧ v = of 1 * of 0 := by decide +kernel
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := table u (listed hu) v (listed hv) h h₁ h₂ h₃ h₄
  · exact base
  · exact (right _ _ (by decide +kernel)).1 (by simpa using (left _ _ rfl).2 base)
  · exact (left _ _ (by decide +kernel)).1 (by simpa using (right _ _ rfl).2 base)

end MappingClasses.Sanity
