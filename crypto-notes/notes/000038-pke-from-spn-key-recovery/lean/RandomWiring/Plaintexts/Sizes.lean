import RandomWiring.Plaintexts.FirstFamily

/-! # Counting plaintexts and advice, in powers of `a` -/

namespace RandomWiring
open Complexity Finset

/-- `x ≤ a ^ i`, for a base `a ≥ 2`. Such bounds can be added and multiplied without side conditions. -/
def AtMostPow (a i x : ℕ) : Prop := 2 ≤ a ∧ x ≤ a ^ i

namespace AtMostPow
variable {a i j x y : ℕ}

theorem le (bound : AtMostPow a i x) (le : i ≤ j) : x ≤ a ^ j :=
  bound.2.trans (Nat.pow_le_pow_right (by have := bound.1; omega) le)

theorem of_le (bound : AtMostPow a i x) (le : y ≤ x) : AtMostPow a i y := ⟨bound.1, le.trans bound.2⟩

theorem mul (first : AtMostPow a i x) (second : AtMostPow a j y) : AtMostPow a (i + j) (x * y) :=
  ⟨first.1, pow_add a i j ▸ Nat.mul_le_mul first.2 second.2⟩

theorem add (first : AtMostPow a i x) (second : AtMostPow a j y) : AtMostPow a (max i j + 1) (x + y) := by
  have := first.le (le_max_left i j)
  have := second.le (le_max_right i j)
  have := Nat.mul_le_mul_left (a ^ max i j) first.1
  exact ⟨first.1, by rw [pow_succ]; omega⟩

theorem of_le_base (two_le : 2 ≤ a) (le : x ≤ a) : AtMostPow a 1 x := ⟨two_le, by rwa [pow_one]⟩

end AtMostPow

/-- The block is so large that `a ^ H₂` exceeds the constants of the construction, and the gadgets are a small part of
it. -/
structure Windows.Large (P : Windows) (F : Type) [Words F] (a h : ℕ) : Prop where
  three_le : 3 ≤ a
  twenty_le : 20 ≤ P.H₂
  heights : 10 * P.H₂ ≤ P.H₁
  constants : width F + Fintype.card (Query F a) + tableSize F (Query F a) ≤ a ^ P.H₂
  le_blockLength : a ^ (2 * P.H₁) ≤ blockLength F a h

namespace Windows.Large
variable {F : Type} [Words F] {a h : ℕ} {P : Windows} (large : P.Large F a h)
include large

theorem bound {i x : ℕ} (le : x ≤ a ^ i) : AtMostPow a i x := ⟨Nat.le_of_succ_le large.three_le, le⟩

theorem pos : 0 < P.H₂ := Nat.lt_of_lt_of_le (by norm_num) large.twenty_le

theorem base : AtMostPow a 1 a := large.bound (pow_one a).ge

theorem two : AtMostPow a 1 2 := large.base.of_le large.base.1

theorem width : AtMostPow a P.H₂ (width F) := large.bound (by have := large.constants; omega)

theorem query : AtMostPow a P.H₂ (Fintype.card (Query F a)) := large.bound (by have := large.constants; omega)

theorem column : AtMostPow a P.H₂ (Fintype.card (Fin a → F)) :=
  large.query.of_le (Fintype.card_le_of_surjective _ Prod.fst_surjective)

theorem pair : AtMostPow a P.H₂ (Fintype.card (F × F)) :=
  large.query.of_le (Fintype.card_le_of_surjective _ Prod.snd_surjective)

theorem word : AtMostPow a P.H₂ (Fintype.card F) :=
  large.pair.of_le (Fintype.card_le_of_surjective _ Prod.snd_surjective)

theorem probe : AtMostPow a (18 * P.H₂) (Fintype.card (Probe F a P.L)) := by
  have paths : AtMostPow a (8 * P.H₂) (Fintype.card (Fin P.L → Fin a)) := large.bound (i := P.L) (by simp)
  rw [Fintype.card_prod, Fintype.card_prod Bool, Fintype.card_prod (Fin P.L → Fin a), Fintype.card_bool]
  exact large.bound (((large.two.mul (paths.mul paths)).mul large.pair).le (by have := large.twenty_le; omega))

/-- The number of words in one table for the side wires of a gadget. -/
theorem table {U : Bottom a h} {i : ℕ} (few : U.wires.card ≤ a ^ i) :
    AtMostPow a (i + P.H₂) (Fintype.card (U.sides × F)) := by
  rw [Fintype.card_prod, Fintype.card_coe]
  exact (large.bound (Finset.card_erase_le.trans few)).mul large.word

/-- The number of words in the tables for all base plaintexts. -/
theorem tables {U : Bottom a h} {i : ℕ} (few : U.wires.card ≤ a ^ i) :
    AtMostPow a (P.J + P.H₂ + (i + P.H₂)) (Fintype.card (BaseIndex F a P × U.sides × F)) := by
  rw [Fintype.card_prod, Fintype.card_prod (Fin _), Fintype.card_fin]
  exact ((large.bound le_rfl).mul large.column).mul (large.table few)

theorem cone (W : Wiring a h) (v : Position a h) : AtMostPow a (1 + 8 * P.H₂) (W.cone P.L v).card :=
  (large.two.mul (large.bound le_rfl)).of_le (W.card_cone_le large.two.1 P.L v)

theorem guessedWires {N : Network F a h} {U₁ U₂ : Bottom a h} {reserved : Finset (Position a h)} {i : ℕ}
    (Y : Layout N.W P U₁ U₂ reserved) (few : U₂.wires.card ≤ a ^ (3 * P.H₂))
    (unusable : AtMostPow a i Y.unusable.card) :
    AtMostPow a (max (3 * P.H₂ + (1 + 8 * P.H₂)) (i + 1) + 1) Y.guessedWires.card :=
  (((large.bound few).mul (large.two.mul (large.bound le_rfl))).add (unusable.mul large.base)).of_le
    (Y.card_guessedWires_le large.two.1)

/-- A few items for each word of the block are at most `n ^ 2` in all. -/
theorem le_sq {i x : ℕ} (few : AtMostPow a i x) (le : i ≤ 20 * P.H₂) : h * a * x ≤ blockLength F a h ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ width_pos)
    ((few.le (by have := large.heights; omega)).trans large.le_blockLength)

theorem card_le_sq {Q : Type} [Fintype Q] {i : ℕ} (few : AtMostPow a i (Fintype.card Q)) (le : i ≤ 20 * P.H₂) :
    Fintype.card (Fin h × Q) ≤ blockLength F a h ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by have := few.1; omega))).trans (large.le_sq few le)

theorem firstKey_le : h * a * tableSize F (Query F a) ≤ blockLength F a h ^ 2 :=
  large.le_sq (i := P.H₂) (large.bound (by have := large.constants; omega)) (by omega)

/-- The advice for the attack with two gadgets has at most `a ^ (24 H₁)` bits. Most are key words of unusable nodes. -/
theorem advice_for_two {N : Network F a h} {U₁ U₂ : Bottom a h} {r μ₁ e₁ μ₂ e₂ : ℕ} {C : Controls N.W P.ℓ₁ U₁}
    (Y : Layout N.W P U₁ U₂ (univ.image C.control)) (J_eq : P.J = 10 * P.H₁)
    (faults₁ : Faults N r P.ℓ₁ P.H₁ μ₁ e₁ U₁) (faults₂ : Faults N r P.ℓ₂ P.H₂ μ₂ e₂ U₂) :
    Words.width F * ((faults₁.inner ∪ faults₂.inner ∪ Y.guessedWires).card +
      Fintype.card ((U₁.sides × F) ⊕ (BaseIndex F a P × U₁.sides × F) ⊕ (BaseIndex F a P × U₂.sides × F))) ≤
      a ^ (24 * P.H₁) := by
  have reserved : AtMostPow a (3 * P.H₁) (univ.image C.control).card :=
    large.bound (card_image_le.trans
      (by rw [card_univ, Fintype.card_coe]; exact card_erase_le.trans faults₁.card_wires))
  have unusable := ((large.bound le_rfl).add (reserved.mul ((large.bound le_rfl).mul (large.bound le_rfl)))).of_le
    Y.card_unusable
  have gadgets := ((large.bound faults₁.card_inner).add (large.bound faults₂.card_inner)).of_le (card_union_le _ _)
  have wires := (gadgets.add (large.guessedWires Y faults₂.card_wires unusable)).of_le (card_union_le _ _)
  have tables := (large.table faults₁.card_wires).add
    ((large.tables faults₁.card_wires).add (large.tables faults₂.card_wires))
  rw [Fintype.card_sum, Fintype.card_sum]
  have := large.twenty_le
  have := large.heights
  have wires := large.bound (wires.le (j := 23 * P.H₁ + 4) (by omega))
  have tables := large.bound (tables.le (j := 23 * P.H₁) (by omega))
  exact (large.width.mul (wires.add tables)).le (by omega)

/-- The advice for the attack with one gadget has at most `a ^ (J + 6 H₁)` bits. -/
theorem advice_for_one {N : Network F a h} {U₁ U₂ : Bottom a h} {r μ e : ℕ} (Y : Layout N.W P U₁ U₂ ∅)
    (halfway : P.ℓ₂ ≤ 2 * P.J + P.H₁) (faults : Faults N r P.ℓ₂ P.H₂ μ e U₂) :
    Words.width F * ((faults.inner ∪ Y.injections.biUnion (N.W.cone P.L) ∪ Y.guessedWires).card +
      Fintype.card (BaseIndex F a P × U₂.sides × F)) ≤ a ^ (P.J + 6 * P.H₁) := by
  have unusable : AtMostPow a (P.J + 5 * P.H₁) Y.unusable.card := large.bound (by simpa using Y.card_unusable)
  have injections := ((large.bound Y.card_injections).mul (large.bound le_rfl)).of_le
    (card_biUnion_le_card_mul _ _ _ fun v _ => (large.cone N.W v).2)
  have wires := ((((large.bound faults.card_inner).add injections).of_le (card_union_le _ _)).add
    (large.guessedWires Y faults.card_wires unusable)).of_le (card_union_le _ _)
  have := large.twenty_le
  have := large.heights
  have wires := large.bound (wires.le (j := P.J + 5 * P.H₁ + 3) (by omega))
  exact (large.width.mul (wires.add (large.tables faults.card_wires))).le (by omega)

/-! The sizes of the attacks have the form `2 ^ a ^ j`. A fixed polynomial in such a size costs an increase of `j` by a
constant. -/

theorem tower {i j x : ℕ} (le : x ≤ 2 ^ a ^ i) (i_le : i ≤ j) : AtMostPow (2 ^ a ^ j) 1 x :=
  .of_le_base (Nat.le_self_pow (pow_ne_zero _ (by have := large.three_le; omega)) 2)
    (le.trans (Nat.pow_le_pow_right two_pos ((large.bound le_rfl).le i_le)))

theorem procedure {i j μ : ℕ} (le : μ ≤ a ^ i) (i_le : 2 * i ≤ j) : AtMostPow (2 ^ a ^ j) 1 (2 ^ μ ^ 2) :=
  large.tower (Nat.pow_le_pow_right two_pos (by rw [pow_mul']; exact Nat.pow_le_pow_left le 2)) i_le

theorem tower_le {i j k x : ℕ} (bound : AtMostPow (2 ^ a ^ i) k x) (k_le : k ≤ 27) (i_le : i + 3 ≤ j) :
    x ≤ 2 ^ a ^ j := by
  have factor : AtMostPow a 3 k := large.bound (k_le.trans (Nat.pow_le_pow_left large.three_le 3))
  refine bound.2.trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (((large.bound le_rfl).mul factor).le i_le)

end Windows.Large
end RandomWiring
