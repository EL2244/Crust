import EkexMemory.Pass.Tails
import EKEX.Cost.Codes

/-! # From some images, a few of them wrong, to the whole permutation

Take the parity checks of the first code that the guessed images carry to parity checks of the second. What they are carried to differs
from their true image in few places, and so does not differ at all. These checks pin down every coordinate whose image was guessed
right. Linear algebra then gives the others. -/

noncomputable section
namespace EkexMemory
open EKEX Geometry Finset Matrix LinearCode
open Classical
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] (Y Y' : Code p I) (guess : I → I → Prop)

/-- The matrix that moves the entry at `o` to its guessed image. -/
def carry : Matrix I I (ZMod p) := of fun j o => if guess o j then 1 else 0

/-- The parity checks of `Y` that involve only coordinates with a guess, and are carried to parity checks of `Y'`. -/
def carried : Code p I := Y.dual ⊓ ofParityCheck (echelon Y' * carry guess) ⊓
  ofParityCheck (of fun o i => if i = o ∧ ¬∃ j, guess o j then (1 : ZMod p) else 0)

/-- Each of these checks has, after it is carried, its entry of `o` at `j`, and `j` is the only such place. -/
def Pinned (o j : I) : Prop :=
  ∀ j', (∀ r, echelon (carried Y Y' guess) r o = (carry guess * (echelon (carried Y Y' guess))ᵀ : Matrix I I (ZMod p)) j' r) ↔ j' = j

/-- Column `o` of the first code, on top of column `j` of the second. -/
def columns (o j : I) : I ⊕ I → ZMod p := Sum.elim (fun r => echelon Y r o) fun r => echelon Y' r j

/-- `j` depends on the pinned images as `o` does on the pinned coordinates. -/
def Decoded (o j : I) : Prop :=
  columns Y Y' o j ∈ ofGenerator (of fun x : I × I => if Pinned Y Y' guess x.1 x.2 then columns Y Y' x.1 x.2 else 0)

variable {Y Y' guess} {κ : Equiv.Perm I} {E : ℕ}

/-- The guesses are good enough. -/
structure GoodGuesses (Y : Code p I) (κ : Equiv.Perm I) (guess : I → I → Prop) (E : ℕ) : Prop where
  unique : ∀ o j j', guess o j → guess o j' → j = j'
  wrong : #{x : I × I | guess x.1 x.2 ∧ x.2 ≠ κ x.1} ≤ E
  range : 1 ≤ E ∧ 2 * E ≤ Fintype.card I
  checks : FewZeros Y.dual univ (Fintype.card I - 2 * E)
  /-- Every nonzero codeword has weight at least three on the coordinates that were guessed right. -/
  right : ∀ v ∈ Y, ∀ o o', (∀ i, guess i (κ i) → i ≠ o → i ≠ o' → v i = 0) → v = 0

theorem mem_dual_permuted {b : I → ZMod p} : b ∈ (Y.restrict ⇑κ⁻¹).dual ↔ b ∘ κ ∈ Y.dual := by
  simp [mem_dual, mem_restrict]

/-- If the coordinates in `B` determine a codeword, then every coordinate is a combination of them. -/
theorem exists_combination {B : I → Prop} (h : ∀ v ∈ Y, (∀ i, B i → v i = 0) → v = 0) (o : I) :
    ∃ a ∈ Y.dual, ∀ i, ¬B i → a i = if i = o then 1 else 0 := by
  have detects : Detects (space p {i | B i}) Y := detects_iff.2 fun v mem orth => h v mem fun i hi => by
    simpa using orth _ (single_mem_space (by simpa using hi) 1)
  obtain ⟨t, ht, a, ha, sum⟩ := Submodule.mem_sup.1 (detects.sup_dual ▸ Submodule.mem_top (x := (Pi.single o 1 : I → ZMod p)))
  exact ⟨a, ha, fun i hi => by simpa [mem_space.1 ht i (by simpa using hi), Pi.single_apply] using congrFun sum i⟩

theorem mem_carried {a : I → ZMod p} :
    a ∈ carried Y Y' guess ↔ a ∈ Y.dual ∧ carry guess *ᵥ a ∈ Y'.dual ∧ ∀ o, (¬∃ j, guess o j) → a o = 0 := by
  rw [carried, Submodule.mem_inf, Submodule.mem_inf, mem_ofParityCheck, mem_ofParityCheck, ← mulVec_mulVec, ← mem_dual_iff_echelon, and_assoc, funext_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun o => ?_))
  by_cases h : ∃ j, guess o j <;> simp only [mulVec, dotProduct, of_apply, h] <;> simp

/-- Where no wrong guess interferes, an entry is carried to its true image. -/
theorem carry_right {a : I → ZMod p} {i : I} (own : a i ≠ 0 → guess i (κ i)) (others : ∀ o ≠ i, guess o (κ i) → a o = 0) :
    (carry guess *ᵥ a) (κ i) = a i := by
  refine (sum_eq_single i (fun o _ ne => ?_) (by simp)).trans ?_
  · simpa [carry] using others o ne
  · by_cases zero : a i = 0 <;> simp [carry, zero, own]

namespace GoodGuesses
variable (h : GoodGuesses Y κ guess E)
include h

theorem short_check {d : I → ZMod p} (mem : d ∈ Y.dual) (s : Finset I) (few : #s ≤ 2 * E) (zero : ∀ i ∉ s, d i = 0) : d = 0 :=
  h.checks.eq_zero mem s (by have := h.range; rw [card_univ]; omega) fun i _ => zero i

/-- A check that is carried to a check is carried to its true image. -/
theorem carried_true {a : I → ZMod p} (mem : a ∈ carried Y (Y.restrict ⇑κ⁻¹) guess) (i : I) : (carry guess *ᵥ a) (κ i) = a i := by
  obtain ⟨check, check', guessed⟩ := mem_carried.1 mem
  set wrong : Finset (I × I) := {x : I × I | guess x.1 x.2 ∧ x.2 ≠ κ x.1} with hw
  refine sub_eq_zero.1 (congrFun (h.short_check (Submodule.sub_mem _ (mem_dual_permuted.1 check') check)
    (wrong.image Prod.fst ∪ wrong.image fun x => κ⁻¹ x.2) ?_ fun i out => sub_eq_zero.2 (carry_right (fun ne => ?_) fun o ne hit => ?_)) i)
  · rw [two_mul]; exact (card_union_le _ _).trans (add_le_add (card_image_le.trans h.wrong) (card_image_le.trans h.wrong))
  · obtain ⟨j, hj⟩ := not_not.1 (mt (guessed i) ne)
    by_contra missed
    exact out (mem_union_left _ (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hj, fun e : j = κ i => missed (e ▸ hj)⟩, rfl⟩))
  · exact absurd (mem_union_right _ (mem_image.2 ⟨(o, κ i), by simp [hw, hit, ne.symm], by simp⟩)) out

theorem pinned_iff {o j : I} : Pinned Y (Y.restrict ⇑κ⁻¹) guess o j ↔
    ∀ i, (∀ r, echelon (carried Y (Y.restrict ⇑κ⁻¹) guess) r o = echelon (carried Y (Y.restrict ⇑κ⁻¹) guess) r i) ↔ κ i = j :=
  κ.surjective.forall.trans <| forall_congr' fun i => iff_congr
    (forall_congr' fun r => by rw [← h.carried_true (echelon_row_mem _ r) i]; rfl) Iff.rfl

theorem pinned_sound {o j : I} (pinned : Pinned Y (Y.restrict ⇑κ⁻¹) guess o j) : κ o = j := (h.pinned_iff.1 pinned o).1 fun _ => rfl

theorem pinned_right {o : I} (hit : guess o (κ o)) : Pinned Y (Y.restrict ⇑κ⁻¹) guess o (κ o) := by
  refine h.pinned_iff.2 fun i => ⟨fun same => ?_, fun e _ => by rw [κ.injective e]⟩
  obtain ⟨a, check, entries⟩ := exists_combination (B := fun k => guess k (κ k) ∧ k ≠ o ∧ k ≠ i)
    (fun v mem zero => h.right v mem o i fun k a b c => zero k ⟨a, b, c⟩) o
  have right k (ne : a k ≠ 0) : guess k (κ k) := by_contra fun miss => ne ((entries k (miss ·.1)).trans (ite_eq_right fun e : k = o => miss (e ▸ hit)))
  have image : (carry guess *ᵥ a) ∘ κ = a := funext fun k =>
    carry_right (right k) fun l ne hit => by_contra fun nonzero => ne (κ.injective (h.unique _ _ _ (right l nonzero) hit))
  have mem : a ∈ carried Y (Y.restrict ⇑κ⁻¹) guess :=
    mem_carried.2 ⟨check, mem_dual_permuted.2 (by rwa [image]), fun k none => by_contra fun ne => none ⟨_, right k ne⟩⟩
  have : a o = a i := by rw [← mem_iff_vecMul_echelon.1 mem]; simp only [vecMul, dotProduct, same]
  by_contra ne
  simp [entries, mt (congrArg κ) ne] at this

/-- **The decoder finds the permutation.** -/
theorem decoded_iff (o j : I) : Decoded Y (Y.restrict ⇑κ⁻¹) guess o j ↔ κ o = j := by
  obtain ⟨i, rfl⟩ := κ.surjective j
  let all : Matrix I (I ⊕ I) (ZMod p) := of fun k => columns Y (Y.restrict ⇑κ⁻¹) k (κ k)
  have combines (t : I → ZMod p) : t ᵥ* all = columns Y (Y.restrict ⇑κ⁻¹) o (κ i) ↔ t - Pi.single o 1 ∈ Y.dual ∧ t - Pi.single i 1 ∈ Y.dual := by
    have second := mem_dual_permuted (Y := Y) (κ := κ) (b := (t - Pi.single i 1) ∘ κ.symm)
    rw [show ((t - Pi.single i 1) ∘ κ.symm) ∘ κ = t - Pi.single i 1 from funext fun _ => by simp] at second
    rw [← second, mem_dual_iff_echelon, mem_dual_iff_echelon, funext_iff, funext_iff, funext_iff, Sum.forall]
    refine and_congr (forall_congr' fun r => ?_) (forall_congr' fun r => ?_)
    · simp [all, columns, vecMul, mulVec, dotProduct, mul_sub, Pi.single_apply, sub_eq_zero, mul_comm (t _)]
    · rw [mulVec, dotProduct, ← Equiv.sum_comp κ]
      simp [all, columns, vecMul, dotProduct, mul_sub, Pi.single_apply, sub_eq_zero, mul_comm (t _)]
  constructor
  · intro mem
    obtain ⟨t, ht⟩ : ∃ t, t ᵥ* all = columns Y (Y.restrict ⇑κ⁻¹) o (κ i) := by
      refine mem_ofGenerator.1 (ofGenerator_le.2 (fun ⟨k, j⟩ => ?_) mem)
      change (if Pinned Y _ guess k j then columns Y _ k j else 0) ∈ _
      split_ifs with pinned
      exacts [h.pinned_sound pinned ▸ row_mem_ofGenerator all k, zero_mem _]
    obtain ⟨first, second⟩ := (combines t).1 ht
    have := congrFun (h.short_check (Submodule.sub_mem _ second first) {o, i} (card_le_two.trans (by have := h.range; omega))
      (by simp +contextual)) o
    by_contra ne
    simp [mt (congrArg κ) ne] at this
  · intro e
    obtain rfl := κ.injective e
    obtain ⟨a, check, entries⟩ := exists_combination (B := fun k => guess k (κ k)) (fun v mem zero => h.right v mem o o fun k a _ _ => zero k a) o
    rw [Decoded, ← (combines (Pi.single o 1 - a)).2 (by simpa using check), vecMul_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hit : guess k (κ k)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, κ k), ite_eq_left (h.pinned_right hit)⟩)
    · simp [entries k hit, Pi.single_apply]

end GoodGuesses
end EkexMemory
