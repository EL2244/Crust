import AffineExtractors.Ladder.Time
import AffineExtractors.Recursion.Construction
import AffineExtractors.Recursion.Tree

/-!
# The running time of the recursive extractor

The time is polynomial in the size `2 ^ χ` of the field and the number `K ^ H` of leaves. All arguments are padded to
the length of the top level.
-/

namespace AffineExtractors.Recursion

open Complexity

variable {α : Type*} {c : α → Tree} {C : α → Recursion} {H : α → ℕ}

theorem ptime_level {n : α → ℕ} {x : ∀ a, BitString (n a)} (pos : ∀ a, 0 < (C a).m)
    (leaves : PBound c fun a => (C a).K ^ H a) (size : PTime c fun a => 2 ^ (C a).χ) (hχ : PTime c fun a => (C a).χ)
    (hr : PTime c fun a => (C a).r) (hH : PTime c H) (hx : PTime c x) :
    PTime c fun a => (C a).level (H a) (resize _ (x a)) := by
  have χ_pos (a) : 0 < (C a).χ := Nat.pos_of_mul_pos_left (pos a)
  have K_pos (a) : 0 < (C a).K := Nat.mul_pos (Nat.mul_pos four_pos (pos a)) (χ_pos a)
  have m_le (a) : (C a).m ≤ (C a).K := le_mul_of_le_of_one_le (by omega) (χ_pos a)
  have χ_le (a) : 2 * (C a).χ ≤ (C a).K := Nat.mul_le_mul_right _ (by have := pos a; omega)
  have hm : PTime c fun a => (C a).m := hr.mulNat hχ
  have he : PTime c fun a => (C a).e := by unfold e; polytime
  have hK : PTime c fun a => (C a).K := by unfold K; polytime
  have hT : PTime c fun a => (C a).T := by unfold T; polytime
  -- The lengths and the degrees grow more slowly than the number of calls.
  have power {b : α → ℕ} (hb : PTime c b) (le : ∀ a, b a ≤ (C a).K) (i : ℕ) (hi : i ≤ 1) :
      PTime (ext c fun a => Fin (H a)) fun p => b p.1 ^ (p.2.val + i) :=
    .powNat hb.weaken (by polytime) <| (leaves.pull _ ptree_ext).of_le fun p =>
      (Nat.pow_le_pow_left (le p.1) _).trans (Nat.pow_le_pow_right (K_pos p.1) (by omega))
  have hwidth (i : ℕ) (hi : i ≤ 1) : PTime (ext c fun a => Fin (H a)) fun p => (C p.1).width (p.2 + i) :=
    .mulNat (by polytime) (power hm m_le i hi)
  have top : PTime c fun a => (C a).width (H a) :=
    .mulNat (by polytime) (.powNat hm hH (leaves.of_le fun a => Nat.pow_le_pow_left (m_le a) _))
  have below : PTime (ext c fun a => Fin (H a)) fun p => (C p.1).width p.2 := hwidth 0 zero_le_one
  have above := hwidth 1 le_rfl
  have hR : PTime (ext c fun a => Fin (H a)) fun p => (C p.1).R (p.2 + 1) :=
    .mulNat (by polytime) (power (by polytime) χ_le 1 le_rfl)
  refine (ptime_tree (β := fun a => BitString ((C a).width (H a) * (C a).χ)) (fun a j y => (C a).level j (resize _ y))
    (fun a j b y => resize _ (window (C a).χ ((C a).width j) b (resize ((C a).width (j + 1) * (C a).χ) y)))
    (fun a j ζ y => (C a).combine ((C a).R (j + 1)) ζ (resize ((C a).width (j + 1) * (C a).χ) y))
    (fun a j y => ?step) K_pos leaves hH hK (by polytime) (by polytime) (ptime_resize (top.mulNat hχ) hx)
    ?leaf ?child ?join).congr fun a => ?root
  case step =>
    have le : (C a).width j * (C a).χ ≤ (C a).width (H a) * (C a).χ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pos a) j.2.le))
    simp only [level, resize_resize le]
  case leaf => simp only [level, R, pow_zero]; polytime
  case child => polytime
  case join => unfold combine; polytime [PTime.pbound]
  case root => rw [resize_self]

end AffineExtractors.Recursion
