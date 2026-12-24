import Shared.Algebra.Groups.ReducedWords

/-!
# Lengths in a free group

The Cayley graph of a free group is a tree. Here this is put as three facts about `norm g`, the length of the reduced
word for `g`. They show that no factor of a long product cancels away unless one does so in a product of three.
-/

namespace SubgroupMembership.Nielsen

open FreeGroup

variable {α ι : Type} [DecidableEq α]

/-- The length of the longest common prefix of two words. -/
def common : List (α × Bool) → List (α × Bool) → ℕ
  | a :: u, b :: v => if a = b then common u v + 1 else 0
  | _, _ => 0

theorem min_common_le (u v w : List (α × Bool)) : min (common u v) (common v w) ≤ common u w := by
  induction u generalizing v w with
  | nil => simp [common]
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · simp [common]
    rcases w with _ | ⟨c, w⟩
    · simp [common]
    have := ih v w
    simp only [common]
    grind

/-- In `u⁻¹ v`, the common prefix of `u` and `v` cancels, and nothing else does. -/
theorem norm_add_common {u v : List (α × Bool)} (hu : IsReduced u) (hv : IsReduced v) :
    norm ((mk u)⁻¹ * mk v) + 2 * common u v = u.length + v.length := by
  have length {w : List (α × Bool)} (h : IsReduced w) : norm (mk w) = w.length := congrArg List.length h.reduce_eq
  induction u generalizing v with
  | nil => simpa [common] using length hv
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · rw [← one_eq_mk, mul_one, norm_inv_eq, length hu]; rfl
    by_cases same : a = b
    · have cancel : (mk (b :: u))⁻¹ * mk (b :: v) = (mk u)⁻¹ * mk v := by
        rw [mk_cons b u, mk_cons b v, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      have := ih hu.tail hv.tail
      simp only [same, cancel, common, ite_true, List.length_cons]
      omega
    · have inverse : IsReduced (invRev (a :: u)) := by
        rw [← hu.reduce_eq, ← toWord_mk, ← toWord_inv]; exact isReduced_toWord
      have reduced : IsReduced (invRev (a :: u) ++ b :: v) := List.IsChain.append inverse hv <| by
        rw [invRev, List.getLast?_reverse]
        rintro _ ⟨⟩ _ ⟨⟩ name
        exact (Bool.eq_not_iff.2 fun sign => same (Prod.ext name sign.symm)).symm
      simp [length reduced, common, same]

theorem norm_mul_add_common (g h : FreeGroup α) :
    norm (g * h) + 2 * common g⁻¹.toWord h.toWord = norm g + norm h := by
  have := norm_add_common (isReduced_toWord (x := g⁻¹)) (isReduced_toWord (x := h))
  rw [mk_toWord, mk_toWord, inv_inv] at this
  exact norm_inv_eq (x := g) ▸ this

/-! ## The three facts -/

/-- Letters cancel in pairs. -/
theorem norm_mul_mod_two (g h : FreeGroup α) : norm (g * h) % 2 = (norm g + norm h) % 2 := by
  have := norm_mul_add_common g h
  omega

/-- The four-point condition of a tree, for the points `1`, `g⁻¹`, `h` and `k`. -/
theorem four_point (g h k : FreeGroup α) :
    norm (g * k) + norm h ≤ max (norm (g * h) + norm k) (norm (h⁻¹ * k) + norm g) := by
  have gk := norm_mul_add_common g k
  have gh := norm_mul_add_common g h
  have hk := norm_mul_add_common h⁻¹ k
  rw [inv_inv, norm_inv_eq] at hk
  have := min_common_le g⁻¹.toWord h.toWord k.toWord
  omega

open reduceCyclically in
/-- Squaring makes an element longer, because it repeats the cyclically reduced core. -/
theorem norm_lt_norm_mul_self {g : FreeGroup α} (h : g ≠ 1) : norm g < norm (g * g) := by
  have once := conj_conjugator_reduceCyclically g.toWord
  have twice := (toWord_pow g 2).trans (reduce_flatten_replicate_succ isReduced_toWord 1)
  have core : reduceCyclically g.toWord ≠ [] := fun empty => h <| by
    rw [← mk_toWord (x := g), ← once, empty, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel]
  rw [FreeGroup.norm, ← once, FreeGroup.norm, ← sq, twice]
  simpa using List.length_pos_of_ne_nil core

/-! ## Reduced families -/

/-- A member of a family, or its inverse. -/
def letter (f : ι → FreeGroup α) (l : ι × Bool) : FreeGroup α := cond l.2 (f l.1) (f l.1)⁻¹

/-- Nielsen's condition: the middle factor does not cancel away in a product of three members or their inverses, and
neither does the last factor in a product of two. -/
structure IsReducedFamily (f : ι → FreeGroup α) : Prop where
  two {a b} : IsReduced [a, b] → norm (letter f a) < norm (letter f a * letter f b) + norm (letter f b)
  three {a b c} : IsReduced [a, b, c] →
    norm (letter f a) + norm (letter f c) < norm (letter f a * letter f b) + norm (letter f b * letter f c)

/-- Every factor leaves at least one letter in the product. -/
theorem IsReducedFamily.norm_le [DecidableEq ι] {f : ι → FreeGroup α} (hf : IsReducedFamily f) (g : FreeGroup ι) :
    norm g ≤ norm (lift f g) := by
  -- with a further factor `a` in front of `b :: w`, something is left of `b`, and of each factor of `w`
  have survives (w : List (ι × Bool)) : ∀ a b, IsReduced (a :: b :: w) →
      norm (letter f a) + norm (evalWord f w) < norm (letter f a * letter f b) + norm (letter f b * evalWord f w) ∧
        norm (letter f b) + norm (letter f a) + 2 * w.length <
          norm (letter f a * letter f b) + 2 * norm (letter f b * evalWord f w) := by
    induction w with
    | nil =>
      intro a b h
      have := hf.two h
      simp only [evalWord_nil, mul_one, FreeGroup.norm_one, List.length_nil]
      omega
    | cons c w ih =>
      intro a b h
      have rest := ih b c h.tail
      have three := hf.three (a := a) (b := b) (c := c) (List.isChain_append.1 (show IsReduced ([a, b, c] ++ w) from h)).1
      have tree := four_point (letter f b)⁻¹ (letter f b * letter f c) (letter f b * (letter f c * evalWord f w))
      have := norm_mul_mod_two (letter f a) (letter f b)
      have := norm_mul_mod_two (letter f b) (letter f c)
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, norm_inv_eq] at tree
      rw [show evalWord f (c :: w) = letter f c * evalWord f w from rfl, List.length_cons]
      omega
  obtain ⟨_ | ⟨b, w⟩, reduced, rfl⟩ := exists_isReduced g
  · exact Nat.zero_le _
  have := (survives w b b (by simpa using reduced)).2
  have := FreeGroup.norm_mul_le (letter f b) (letter f b)
  exact norm_mk_le.trans (show w.length + 1 ≤ norm (letter f b * evalWord f w) by omega)

end SubgroupMembership.Nielsen
