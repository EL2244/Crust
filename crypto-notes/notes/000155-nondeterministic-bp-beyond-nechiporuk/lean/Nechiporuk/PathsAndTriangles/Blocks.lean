import Nechiporuk.Basic.Networks
import Nechiporuk.Definitions.Functions

/-!
# Blocks that probe a matrix (Section 8.1)

Each of the three problems has `k` disjoint blocks of O(k) variables. Outside the block we write a `k × k` matrix `B`, in
such a way that one assignment to the block can ask about a whole row of `B`.
-/

namespace Nechiporuk

open Finset

variable {k : ℕ}

/-! ## Paths through four layers -/

namespace Layers

/-- The arcs at the vertex `j` of the first layer and at the vertex `j` of the last. -/
def block (j : Fin k) : Set (Fin 3 × Fin k × Fin k) := {a | a.1 = 0 ∧ a.2.1 = j ∨ a.1 = 2 ∧ a.2.2 = j}

theorem blocks_disjoint (j j' : Fin k) : ∀ a ∈ block j, a ∈ block j' → j = j' := by
  rintro a (⟨_, rfl⟩ | ⟨_, rfl⟩) (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> omega

/-- Outside the block there are only the arcs of `B`, in the middle. -/
def middle (B : Fin k → Fin k → Bool) (a : Fin 3 × Fin k × Fin k) : Bool := a.1 = 1 ∧ B a.2.1 a.2.2

/-- The block chooses the vertex `i` of the second layer and the set `v` in the third. -/
def probe (i : Fin k) (v : Fin k → Bool) (a : Fin 3 × Fin k × Fin k) : Bool := if a.1 = 0 then a.2.2 = i else v a.2.1

theorem layeredPaths_probe (j : Fin k) (B : Fin k → Fin k → Bool) (i : Fin k) (v : Fin k → Bool) :
    layeredPaths (combine (block j) (middle B) (probe i v)) = #{l | B i l ∧ v l} := by
  set x := combine (block j) (middle B) (probe i v)
  have first (a b) : x (0, a, b) ↔ a = j ∧ b = i := by simp [x, combine_apply, block, middle, probe]
  have second (a b) : x (1, a, b) ↔ B a b := by simp [x, combine_apply, block, middle]
  have third (a b) : x (2, a, b) ↔ b = j ∧ v a := by simp [x, combine_apply, block, middle, probe]
  simp only [layeredPaths, Matrix.mul_apply, bitMatrix, Matrix.of_apply, first, second, third]
  rw [Fintype.sum_eq_single j fun a ha => by simp [ha], Fintype.sum_eq_single j fun b hb => by simp [hb], card_filter]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_eq_single i fun a ha => by simp [ha]]
  cases B i l <;> simp

theorem somePath_probe (j : Fin k) (B : Fin k → Fin k → Bool) (i : Fin k) (v : Fin k → Bool) :
    somePath k (combine (block j) (middle B) (probe i v)) ↔ ∃ l, B i l ∧ v l := by
  simp [somePath, layeredPaths_probe, Finset.Nonempty]

end Layers

/-! ## Triangles

The vertices form three parts, which begin at 0, at `k` and at `2k`. -/

namespace Triangles

/-- The possible edges. -/
abbrev Pair (k : ℕ) := {e : Fin (3 * k) × Fin (3 * k) // e.1 < e.2}

/-- The edges from the vertex `j` of the first part to later vertices. -/
def block (j : Fin k) : Set (Pair k) := {e | e.1.1.val = j}

theorem blocks_disjoint (j j' : Fin k) : ∀ e ∈ block j, e ∈ block j' → j = j' := fun _ h h' => Fin.ext (h.symm.trans h')

/-- Outside the block there are only the edges of `B`, between the second and the third part. -/
def middle (B : Fin k → Fin k → Bool) (e : Pair k) : Bool :=
  ∃ i l : Fin k, e.1.1.val = k + i ∧ e.1.2.val = 2 * k + l ∧ B i l

/-- The block joins its vertex to the vertex `i` of the second part and to the set `v` in the third. -/
def probe (i : Fin k) (v : Fin k → Bool) (e : Pair k) : Bool := e.1.2.val = k + i ∨ ∃ l : Fin k, e.1.2.val = 2 * k + l ∧ v l

theorem triangle_probe (j : Fin k) (B : Fin k → Fin k → Bool) (i : Fin k) (v : Fin k → Bool) :
    triangle (3 * k) (combine (block j) (middle B) (probe i v)) ↔ ∃ l, B i l ∧ v l := by
  have edge (a b : Fin (3 * k)) (h : a < b) : combine (block j) (middle B) (probe i v) ⟨(a, b), h⟩ ↔
      a.val = j ∧ (b.val = k + i ∨ ∃ l : Fin k, b.val = 2 * k + l ∧ v l) ∨
        ∃ i l : Fin k, a.val = k + i ∧ b.val = 2 * k + l ∧ B i l := by
    have apart (i : Fin k) : j.val ≠ k + i := by omega
    by_cases ha : a.val = j <;> simp [combine_apply, block, middle, probe, ha, apart]
  simp only [triangle, edge]
  constructor
  · rintro ⟨a, b, c, -, -, ab, bc, ac⟩
    obtain ⟨_, _⟩ | ⟨i', l, hb, hc, present⟩ := bc
    · obtain ⟨_, _ | ⟨_, _, _⟩⟩ | ⟨_, _, _, _, _⟩ := ab <;> omega
    obtain ⟨ha, rfl⟩ : a.val = j ∧ i' = i := by obtain ⟨_, _ | ⟨_, _, _⟩⟩ | ⟨_, _, _, _, _⟩ := ab <;> omega
    obtain ⟨_, _ | ⟨l', _, chosen⟩⟩ | ⟨_, _, _, _⟩ := ac
    exacts [by omega, ⟨l, present, (by omega : l' = l) ▸ chosen⟩, by omega]
  · rintro ⟨l, present, chosen⟩
    exact ⟨⟨j, by omega⟩, ⟨k + i, by omega⟩, ⟨2 * k + l, by omega⟩, Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega),
      .inl ⟨rfl, .inl rfl⟩, .inr ⟨i, l, rfl, rfl, present⟩, .inl ⟨rfl, .inr ⟨l, rfl, chosen⟩⟩⟩

end Triangles

/-! ## Linear systems -/

namespace Systems

/-- The column `j` of the system. -/
def block (j : Fin k) : Set (Fin (2 * k) × Option (Fin k)) := {a | a.2 = some j}

theorem blocks_disjoint (j j' : Fin k) : ∀ a ∈ block j, a ∈ block j' → j = j' :=
  fun _ h h' => Option.some.inj (h.symm.trans h')

/-- The equations form two halves. -/
def halves : Fin (2 * k) ≃ Fin k ⊕ Fin k := (finCongr (two_mul k)).trans finSumFinEquiv.symm

/-- The `i`-th unit vector, followed by the row `i` of `B`. -/
def tagged (B : Fin k → Fin k → Bool) (i : Fin k) : Fin k ⊕ Fin k → ZMod 2 :=
  Sum.elim (fun t => if t = i then 1 else 0) fun l => if B i l then 1 else 0

/-- The right-hand side is the tagged row `j`, and the other columns are its sums with the other tagged rows. -/
def rest (j : Fin k) (B : Fin k → Fin k → Bool) : Fin (2 * k) × Option (Fin k) → Bool
  | (row, none) => tagged B j (halves row) = 1
  | (row, some t) => tagged B j (halves row) + tagged B t (halves row) = 1

/-- The block proposes a tagged row. -/
def probe (B : Fin k → Fin k → Bool) (i : Fin k) (a : Fin (2 * k) × Option (Fin k)) : Bool := tagged B i (halves a.1) = 1

private theorem feasible_iff (j : Fin k) (B B' : Fin k → Fin k → Bool) (i : Fin k) :
    feasibleSystem k (combine (block j) (rest j B) (probe B' i)) ↔
      ∃ z : Fin k → ZMod 2, ∑ t, z t • (if t = j then tagged B' i else tagged B j + tagged B t) = tagged B j := by
  have bit : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  refine exists_congr fun z => ?_
  rw [funext_iff, ← halves.forall_congr_right]
  refine forall_congr' fun row => iff_of_eq (congrArg₂ _ ?_ (by simp [bitMatrix, combine_apply, block, rest, bit]))
  rw [Finset.sum_apply]
  refine sum_congr rfl fun t _ => (mul_comm _ _).trans (congrArg (z t * ·) ?_)
  by_cases h : t = j <;> simp [bitMatrix, combine_apply, block, rest, probe, bit, h]

/-- The system has a solution exactly if the proposed row is right. -/
theorem feasible_probe (j : Fin k) (B B' : Fin k → Fin k → Bool) (i : Fin k) :
    feasibleSystem k (combine (block j) (rest j B) (probe B' i)) ↔ B i = B' i := by
  have twice := CharTwo.add_self_eq_zero (R := ZMod 2)
  rw [feasible_iff]
  refine ⟨fun ⟨z, solves⟩ => funext fun l => ?_, fun same => ?_⟩
  · -- A linear form that has one value on all the tagged rows of `B` vanishes on all the columns but one.
    have test (form : Fin k ⊕ Fin k → ZMod 2) (a : ZMod 2) (h : ∀ t, form ⬝ᵥ tagged B t = a) :
        z j * form ⬝ᵥ tagged B' i = a := by
      rw [← h j, ← solves, dotProduct_sum, Fintype.sum_eq_single j fun t ht => by simp [ht, h, twice]]
      simp
    have used := test (Sum.elim 1 0) 1 (by simp [dotProduct, tagged])
    have entry := test (Sum.elim (tagged B · (.inr l)) (Pi.single l 1)) 0 fun t => by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_eq_single t fun s hs => by simp [tagged, hs],
        Fintype.sum_eq_single l fun s hs => by simp [hs]]
      simp [tagged, twice]
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_eq_single i fun s hs => by simp [tagged, hs],
      Fintype.sum_eq_single l fun s hs => by simp [hs], show z j = 1 by simpa [dotProduct, tagged] using used] at entry
    revert entry
    cases h : B i l <;> cases h' : B' i l <;> simp [tagged, h, h']
  · have : tagged B' i = tagged B i := by simp only [tagged, same]
    obtain rfl | different := eq_or_ne i j
    · exact ⟨Pi.single i 1, by rw [Fintype.sum_eq_single i fun t ht => by simp [ht]]; simp [this]⟩
    refine ⟨Pi.single j 1 + Pi.single i 1, ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, one_smul, sum_ite_eq',
      mem_univ, ite_true, ite_eq_right different, this]
    funext row
    simp [add_left_comm (tagged B i row), twice]

end Systems

end Nechiporuk
