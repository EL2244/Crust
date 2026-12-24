import AnyHardCode.Exponential.Cycle.Conjugation

/-! # Good names

A name is good over `B` if it forms a 3-cycle over `B` with the two parity anchors. Any two good names can be swapped, at the
price of swapping the parity anchors as well. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Equiv.Perm Finset

namespace Setting
variable {c : ℕ} (S : Setting c)

/-- The name `w` is good over `B`. -/
@[efficient] abbrev good (w : S.W) (B : Finset S.P) : Line F2 := S.cycle w (S.anchor (.parity true)) (S.anchor (.parity false)) B

/-- The anchors are good over `B`. -/
@[efficient] abbrev anchors (B : Finset S.P) : Line F2 := ⋀ a : {a : Anchor // ∀ β, a ≠ .parity β}, S.good (S.anchor a.1) B

/-- The cell `C` has an option that is good over `B`. -/
@[efficient] abbrev opened (C : Cell S.h S.logH) (B : Finset S.P) : Line F2 := ⋁ o : S.Opt C, S.good o.1 B

/-- The anchors and one option of each cell are good over `B`. -/
@[efficient] abbrev goods (B : Finset S.P) : Line F2 := S.anchors B ⋏ ⋀ C, S.opened C B

/-- The names other than the parity anchors. -/
@[efficient] def real : Finset S.W := univ.filter fun w => w ≠ S.anchor (.parity true) ∧ w ≠ S.anchor (.parity false)

@[simp] theorem mem_real {S : Setting c} {w} : w ∈ S.real ↔ w ≠ S.anchor (.parity true) ∧ w ≠ S.anchor (.parity false) := by
  simp [real]

variable {g g' g'' : Perm S.W} {B : Finset S.P} {a b p q : S.W}

/-- One good anchor. -/
@[efficient] def goodAnchor (a : Anchor) (real : ∀ β, a ≠ .parity β := by simp) : S.anchors B ⊢ S.good (S.anchor a) B :=
  conjunct (fun a : {a : Anchor // ∀ β, a ≠ .parity β} => S.good (S.anchor a.1) B) ⟨a, real⟩

/-- A product over `B`. -/
@[efficient] def times (product : g' * g = g'') : S.permutes g B ⋏ S.permutes g' B ⊢ S.permutes g'' B :=
  S.multiply (by simp [← product]) (by grind)

/-- An inverse over `B`. -/
@[efficient] def inverse : S.permutes g B ⊢ S.permutes g⁻¹ B := S.invert (by simp)

/-- Two double transpositions with a common swap. -/
theorem swaps_mul_swaps {W : Type} [DecidableEq W] {a b a' b' p q : W} (apart : a' ≠ p ∧ a' ≠ q ∧ b' ≠ p ∧ b' ≠ q) :
    swap a b * swap p q * (swap a' b' * swap p q) = swap a b * swap a' b' := by
  rw [mul_assoc, ← mul_assoc (swap p q), mul_swap_eq_swap_mul (swap p q)]
  simp [swap_apply_of_ne_of_ne, apart]

theorem swap_mem {W : Type} [DecidableEq W] {a b w : W} {D : Finset W} (ha : a ∈ D) (hb : b ∈ D) (hw : w ∈ D) :
    swap a b w ∈ D := (bijOn_swap (s := (D : Set W)) ha hb).mapsTo hw

theorem double_transposition {W : Type} [DecidableEq W] {a b p q : W} (distinct : [a, b, p, q].Nodup) :
    (threeCycle a p q)⁻¹ * (threeCycle b p q * (threeCycle a p q)⁻¹) = swap a b * swap p q := by
  ext w
  simp_all [threeCycle]
  grind

/-- Two 3-cycles that share two names give a double transposition. -/
@[efficient] def swapPair (distinct : [a, b, p, q].Nodup := by simp) :
    S.cycle a p q B ⋏ S.cycle b p q B ⊢ S.permutes (swap a b * swap p q) B :=
  derive first & second =>
    have back := S.inverse ⟮first⟯
    S.times (double_transposition distinct) ⟮S.times rfl ⟮back, second⟯, back⟯

/-- Two good names can be swapped. -/
@[efficient] def swapGood (distinct : a ∈ S.real ∧ b ∈ S.real ∧ a ≠ b) :
    S.good a B ⋏ S.good b B ⊢ S.claim (swap a b) S.real B.diag :=
  S.swapPair (by simp_all) ≫ S.widen (by simp +contextual [swap_apply_of_ne_of_ne])

/-- A good name can be swapped with an anchor. -/
@[efficient] def swapAnchor (a : Anchor) (distinct : S.anchor a ∈ S.real ∧ b ∈ S.real ∧ S.anchor a ≠ b := by simp) :
    S.anchors B ⋏ S.good b B ⊢ S.claim (swap (S.anchor a) b) S.real B.diag :=
  inAnd (S.goodAnchor a (by simpa [and_comm] using distinct.1)) (.refl _) ≫ S.swapGood distinct

/-- A swap followed by another permutation. -/
@[efficient] def afterSwap (real : a ∈ S.real ∧ b ∈ S.real := by simp) :
    S.claim (swap a b) S.real B.diag ⋏ S.claim g S.real B.diag ⊢ S.claim (g * swap a b) S.real B.diag :=
  S.multiply (fun w hw => ⟨hw, swap_mem real.1 real.2 hw, rfl⟩) (by grind)

end Setting

end AnyHardCode
