import ShannonKEM.Quantum.Simulation.HashQuery.Addresses
import ShannonKEM.Quantum.Simulation.HashQuery.Answer
/-!
# The entries of the challenges

Each challenge has one entry for its point and one for its pre-key. A query that needs one of them gets
it. Any other query may get a wrong one, since fingerprints collide, but the run notices that. So the
answer is right in either case.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {P : Params} {u S : ℕ} (seed : Seed) (xs : Fin S → P.Point) (x₀ : P.Point) (H₀ : P.Hash)
  (keys : Fin S → Seed) (focus : Focus S)

def pointEntry (x : P.Point) : Bits Entry :=
  (fun o => if o.1 < 320 then H₀ (coinsInput seed H₀ x 0) o
    else if o.1 < 528 then bitAt (chainSum H₀ seed x) (o.1 - 320)
    else bitAt (fun i => x (finSumFinEquiv.symm i)) (o.1 - 528)) ⧺ fun i => truth (i = 2)

/-- The flag that the pre-key of a challenge raises. -/
def flagOf (key : Seed) : Focus S → Option (Fin 4)
  | .nothing => none
  | .all => some 0
  | .one n => some (if key = keys n then 0 else 1)

def keyEntry (key : Seed) : Bits Entry :=
  (fun o => bitAt key o.1) ⧺ fun i => truth (flagOf keys key focus = some i)

def entryOf : P.Point ⊕ Seed → Bits Entry := Sum.elim (pointEntry seed H₀) (keyEntry keys focus)

/-- What the table returns for a query whose block is not frozen. -/
structure Serves (q : Bits P.HashInput) (E : Bits Entry) : Prop where
  listed : E = 0 ∨ ∃ i, E = entryOf seed H₀ keys focus (Sum.map xs keys i)
  own : useOf q = 6 ∨ useOf q = 20 ∨ useOf q = 5 ∧ blockOf q = 0 →
    ∀ i, Sum.map xs keys i = subjectOf q → E = entryOf seed H₀ keys focus (Sum.map xs keys i)

theorem sumIn_pointEntry (x : P.Point) : sumIn (pointEntry seed H₀ x) = chainSum H₀ seed x := by
  funext i
  rw [sumIn, piece]
  split_ifs with low
  · rw [bitAt_of_lt _ (by omega), pointEntry, Sum.elim_inl]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, bitAt_val]
  · rw [chainSum, Finset.sum_apply]
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right low).symm

theorem pointEntry_point (sizes : Sizes P) (x : P.Point) :
    (fun p => pointEntry seed H₀ x (pointPlace p)) = x := by
  funext p
  have short := sizes.2.1
  have place : (Fin.ofNat 1088 (528 + (finSumFinEquiv p).1)).1 = 528 + (finSumFinEquiv p).1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [pointPlace, pointEntry, Sum.elim_inl, ite_eq_right (by omega), ite_eq_right (by omega), place,
    Nat.add_sub_cancel_left, bitAt_val, Equiv.symm_apply_apply]

theorem keyEntry_key (key : Seed) : (fun k => keyEntry keys focus key (keyPlace k)) = key :=
  funext (bitAt_val key)

theorem keyEntry_marks (key : Seed) :
    keyEntry keys focus key (inr 2) ≠ 1 ∧ keyEntry keys focus key (inr 3) ≠ 1 := by
  cases focus <;> simp [keyEntry, flagOf]
  split_ifs <;> decide

variable {seed xs x₀ H₀ keys focus} {q : Bits P.HashInput} {E : Bits Entry}

/-- A frozen block is no value of the final hash function, and no tag ends in it. -/
theorem IsBlock.ordinary (h : IsBlock seed x₀ H₀ q) : useOf q ≠ 20 ∧ ¬ IsSecond seed q := by
  rw [isSecond_iff_fields]
  rcases h with ⟨⟨use, -⟩, -⟩ | ⟨block, _, ⟨other, h⟩ | h⟩
  · simp [use]
  · obtain ⟨use, number, -⟩ := (eq_hashInput_iff (use := 5) (block := block) (by omega)).1 h
    simp [use, number, other]
  · simp [((eq_hashInput_iff (use := 2) (block := block) (by omega)).1 h).1]

namespace Serves
variable (h : Serves seed xs H₀ keys focus q E)
include h

theorem not_frozen : ¬ E (inr 3) = 1 := by
  obtain rfl | ⟨s | s, rfl⟩ := h.listed
  exacts [by simp, by simp [entryOf, pointEntry], (keyEntry_marks ..).2]

theorem hasPoint_iff (sizes : Sizes P) (use : useOf q = 6 ∨ useOf q = 5 ∧ blockOf q = 0) :
    HasPoint seed q E ↔ seedOf q = seed ∧ ∃ s, xs s = pointOf q := by
  refine ⟨fun ⟨⟨mark, _⟩, same, point⟩ => ⟨same, ?_⟩, fun ⟨same, s, point⟩ => ?_⟩
  · obtain rfl | ⟨s | s, rfl⟩ := h.listed
    · simp at mark
    · exact ⟨s, (point.trans (pointEntry_point seed H₀ sizes _)).symm⟩
    · exact ((keyEntry_marks ..).1 mark).elim
  have frozen := h.not_frozen
  obtain rfl := h.own (by omega) (inl s) (by rw [subjectOf, ite_eq_right (by omega), ← point]; rfl)
  exact ⟨⟨truth_pos rfl, frozen⟩, same, ((pointEntry_point seed H₀ sizes _).trans point).symm⟩

theorem sumIn_eq (use : useOf q = 6 ∨ useOf q = 5 ∧ blockOf q = 0) {s} (point : xs s = pointOf q) :
    sumIn E = chainSum H₀ seed (pointOf q) := by
  rw [h.own (by omega) (inl s) (by rw [subjectOf, ite_eq_right (by omega), ← point]; rfl), ← point]
  exact sumIn_pointEntry ..

theorem asksStep_iff (sizes : Sizes P) : AsksStep seed q E ↔ IsChainStep seed xs q := by
  rw [AsksStep, and_congr_right fun use => h.hasPoint_iff sizes (.inl use.1), IsChainStep, and_assoc,
    and_left_comm (a := blockOf q < P.κ)]

theorem asksPreKey_iff (sizes : Sizes P) : AsksPreKey seed q E ↔ ∃ s, q = coinsInput seed H₀ (xs s) 0 := by
  simp only [coinsInput, eq_hashInput_iff (use := 5) (block := 0) (by omega)]
  refine ⟨fun ⟨use, link, has⟩ => ?_, fun ⟨s, use, block, same, link, point⟩ => ?_⟩
  · obtain ⟨same, s, point⟩ := (h.hasPoint_iff sizes (.inr use)).1 has
    exact ⟨s, use.1, use.2, same, by rw [link, h.sumIn_eq (.inr use) point, point], point.symm⟩
  · exact ⟨⟨use, block⟩, by rw [link, h.sumIn_eq (.inr ⟨use, block⟩) point.symm, point],
      (h.hasPoint_iff sizes (.inr ⟨use, block⟩)).2 ⟨same, s, point.symm⟩⟩

/-- **The hash value is right.** -/
theorem value_eq (sizes : Sizes P) (free : ¬ IsBlock seed x₀ H₀ q) (split : Fin u ⊕ Fin P.m ≃ Fin 1088)
    (hash final pads) : value split seed hash final pads q E =
      if useOf q = 20 then final q else changeTags split seed (freeze seed xs x₀ H₀ hash) pads q := by
  have frozen : freeze seed xs x₀ H₀ hash q = fun o =>
      if AsksPreKey seed q E ∧ o.1 < 320 then H₀ q o else withSums seed xs (chainSum H₀ seed) hash q o :=
    funext fun o => if_congr (by
      rw [IsFrozen, ← or_assoc, ← IsBlock, or_iff_right free, h.asksPreKey_iff sizes, and_comm]) rfl rfl
  rw [value, ite_eq_right h.not_frozen, changeTags, frozen]
  refine if_congr Iff.rfl rfl ?_
  clear frozen
  by_cases isStep : IsChainStep seed xs q
  · have ⟨use, _, _, s, point⟩ := isStep
    have isKey : ¬ AsksPreKey seed q E := fun h => by have := h.1.1; omega
    have isTag : ¬ IsSecond seed q := fun h => by have := ((isSecond_iff_fields ..).1 h).1.1; omega
    simp only [isTag, isKey, h.asksStep_iff sizes, isStep, withSums, h.sumIn_eq (.inl use) point,
      false_and, ite_false, ite_true]
  simp only [h.asksStep_iff sizes, isStep, withSums, ite_false]
  by_cases isKey : AsksPreKey seed q E
  swap
  · simp only [isKey, false_and, ite_false]
  have use := isKey.1
  have isTag : ¬ IsSecond seed q := fun h => by have := ((isSecond_iff_fields ..).1 h).1.2; omega
  obtain ⟨s, asked⟩ := (h.asksPreKey_iff sizes).1 isKey
  have point : pointOf q = xs s := by rw [asked, coinsInput, pointOf_hashInput]
  rw [ite_eq_right isTag, ite_eq_right isTag]
  refine funext fun o => ite_congr rfl (fun low => ?_) fun _ => rfl
  rw [h.own (by omega) (inl s) (by rw [subjectOf, ite_eq_right (by omega), point]; rfl), asked, entryOf,
    Sum.map_inl, Sum.elim_inl, pointEntry, Sum.elim_inl, ite_eq_left low.2]

/-- The entry raises a flag exactly if the query has a pre-key that should raise it. -/
theorem flag_iff {i : Fin 4} (flag : i ≠ 2) :
    (useOf q = 20 ∧ seedOf q = fun k => E (keyPlace k)) ∧ E (inr i) = 1 ↔
      (useOf q = 20 ∧ ∃ s, seedOf q = keys s) ∧ flagOf keys (seedOf q) focus = some i := by
  refine ⟨fun ⟨⟨use, key⟩, mark⟩ => ?_, fun ⟨⟨use, s, key⟩, mark⟩ => ?_⟩
  · obtain rfl | ⟨s | s, rfl⟩ := h.listed
    · simp at mark
    · exact (flag (truth_eq_one.1 mark)).elim
    replace key := key.trans (keyEntry_key keys focus _)
    exact ⟨⟨use, s, key⟩, key ▸ truth_eq_one.1 mark⟩
  obtain rfl := h.own (by omega) (inr s) (by rw [subjectOf, ite_eq_left use, key]; rfl)
  exact ⟨⟨use, key.trans (keyEntry_key keys focus _).symm⟩, truth_pos (key ▸ mark)⟩

end Serves
end ShannonKEM.KEM.Simulation.HashQuery
