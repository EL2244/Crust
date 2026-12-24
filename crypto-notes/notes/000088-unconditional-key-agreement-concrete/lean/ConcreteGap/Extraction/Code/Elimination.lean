import ConcreteGap.Extraction.Code.Collisions

/-!
# Linear algebra on truth tables

The kernel computes with a word by writing its truth table as one number. This file has the leading part of a word in
that form, and Gaussian elimination. The inner loops use recursors, which the kernel runs fastest.
-/

noncomputable section
namespace ConcreteGap.Code
open Complexity Finset

/-! ## Gaussian elimination -/

/-- Clears the highest bit of `b` in `v`. -/
def clear (b v : ℕ) : ℕ := (v.ble (v.xor b)).rec (v.xor b) v

/-- Reduces `v` by a basis in echelon form. -/
def eliminate (B : List ℕ) (v : ℕ) : ℕ := B.rec v fun b _ => clear b

/-- A basis, in echelon form, of the span of some vectors. -/
def basis : List ℕ → List ℕ
  | [] => []
  | v :: rest => bif (eliminate (basis rest) v).beq 0 then basis rest else eliminate (basis rest) v :: basis rest

theorem eliminate_cons (b : ℕ) (B : List ℕ) (v : ℕ) : eliminate (b :: B) v = clear b (eliminate B v) := rfl

theorem clear_eq (b v : ℕ) : clear b v = if v.testBit b.log2 then v ^^^ b else v := by
  have least : clear b v = bif v.ble (v ^^^ b) then v else v ^^^ b := by rw [clear, Nat.xor_eq]; cases v.ble (v ^^^ b) <;> rfl
  simp only [least, cond_eq_ite, Nat.ble_eq]
  by_cases zero : b = 0
  · simp [zero]
  have smaller (v : ℕ) (h : v.testBit b.log2 = true) : v ^^^ b < v :=
    Nat.lt_of_testBit b.log2 (by simp [h, Nat.testBit_log2 zero]) h fun j lt => by
      simp [Nat.testBit_lt_two_pow ((Nat.log2_lt zero).1 lt)]
  by_cases h : v.testBit b.log2 = true
  · rw [ite_eq_right (Nat.not_le.2 (smaller v h)), ite_eq_left h]
  · have := smaller (v ^^^ b) (by simpa [Nat.testBit_log2 zero] using h)
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    rw [ite_eq_left this.le, ite_eq_right h]

theorem eliminate_xor (B : List ℕ) (u v : ℕ) : eliminate B (u ^^^ v) = eliminate B u ^^^ eliminate B v := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    simp only [eliminate_cons, ih, clear_eq, Nat.testBit_xor]
    refine Nat.eq_of_testBit_eq fun i => ?_
    cases (eliminate B u).testBit b.log2 <;> cases (eliminate B v).testBit b.log2 <;> grind

variable {r : ℕ}

/-- `τ` is a linear map from words to vectors. -/
def IsLinear (τ : Word r → ℕ) : Prop := ∀ f g, τ (f + g) = τ f ^^^ τ g

namespace IsLinear
variable {τ : Word r → ℕ} (linear : IsLinear τ)
include linear

theorem zero : τ 0 = 0 := by simpa using linear 0 0

/-- The words that `τ` sends to zero. -/
def kernel : Submodule F2 (Word r) where
  carrier := {f | τ f = 0}
  add_mem' {f g} (hf : τ f = 0) (hg : τ g = 0) := show τ (f + g) = 0 by rw [linear, hf, hg, Nat.xor_self]
  zero_mem' := linear.zero
  smul_mem' c f (hf : τ f = 0) := show τ (c • f) = 0 by rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [hf, linear.zero]

theorem mem_kernel {f : Word r} : f ∈ linear.kernel ↔ τ f = 0 := Iff.rfl

theorem modulo (B : List ℕ) : IsLinear fun f => eliminate B (τ f) := fun f g => by simp only [linear f g, eliminate_xor]

theorem kernel_le_modulo (B : List ℕ) : linear.kernel ≤ (linear.modulo B).kernel := fun f (hf : τ f = 0) =>
  show eliminate B (τ f) = 0 by simpa [hf] using eliminate_xor B 0 0

end IsLinear

theorem eliminate_basis {l : List ℕ} {v : ℕ} (mem : v ∈ l) : eliminate (basis l) v = 0 := by
  induction l with
  | nil => cases mem
  | cons u l ih =>
    simp only [basis, cond_eq_ite, Nat.beq_eq]
    split_ifs with zero <;> rcases List.mem_cons.1 mem with rfl | mem
    · exact zero
    · exact ih mem
    · rw [eliminate_cons, clear_eq, ite_eq_left (Nat.testBit_log2 zero), Nat.xor_self]
    · simp [eliminate_cons, clear_eq, ih mem]

/-- Elimination finds as many independent words as the basis has vectors. -/
theorem IsLinear.exists_independent {ι : Type} [DecidableEq ι] {τ : Word r → ℕ} (linear : IsLinear τ) (P : ι → Word r)
    (l : List ι) : ∃ R ⊆ l.toFinset, #R = (basis (l.map fun i => τ (P i))).length ∧ Independent linear.kernel P R := by
  induction l with
  | nil => exact ⟨∅, by simp, rfl, by simp [Independent]⟩
  | cons i l ih =>
    obtain ⟨R, subset, size, independent⟩ := ih
    simp only [List.map_cons, basis, cond_eq_ite, Nat.beq_eq, List.toFinset_cons]
    split_ifs with zero
    · exact ⟨R, subset.trans (subset_insert _ _), size, independent⟩
    have old (j) (mem : j ∈ R) : P j ∈ (linear.modulo (basis (l.map fun i => τ (P i)))).kernel :=
      eliminate_basis (List.mem_map.2 ⟨j, List.mem_toFinset.1 (subset mem), rfl⟩)
    have new : i ∉ R := fun mem => zero (old i mem)
    refine ⟨insert i R, insert_subset_insert _ subset, by rw [card_insert_of_notMem new, size, List.length_cons],
      independent_iff.2 fun c relation => ?_⟩
    rw [sum_insert new] at relation
    have first : c i = 0 := (F2.eq_zero_or_one _).resolve_right fun one => zero <| by
      have := (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun j mem => Submodule.smul_mem _ (c j) (old j mem))).1
        (linear.kernel_le_modulo _ relation)
      rwa [one, one_smul] at this
    rw [first, zero_smul, zero_add] at relation
    exact forall_mem_insert _ _ _ |>.2 ⟨first, independent_iff.1 independent c relation⟩

/-! ## Truth tables -/

/-- The truth table of the coordinate `i`. -/
def coordinateTable (r i : ℕ) : ℕ := 1 <<< 2 ^ r / (1 <<< 2 ^ i + 1)

/-- The position that belongs to the `n`-th digit of a truth table. -/
def point (r n : ℕ) (i : Fin r) : F2 := if (coordinateTable r i).testBit n then 1 else 0

/-- The truth table of a word. -/
def table (f : Word r) : ℕ := Nat.ofBits fun n : Fin (2 ^ r) => decide (f (point r n) = 1)

theorem testBit_table (f : Word r) (n : ℕ) : (table f).testBit n = (decide (n < 2 ^ r) && decide (f (point r n) = 1)) := by
  rw [table, Nat.testBit_ofBits]
  by_cases h : n < 2 ^ r <;> simp [h]

theorem table_add : IsLinear (table (r := r)) := fun f g => Nat.eq_of_testBit_eq fun n => by
  simp only [Nat.testBit_xor, testBit_table, Pi.add_apply]
  exact (by decide : ∀ (b : Bool) (u v : F2), (b && decide (u + v = 1)) = (b && decide (u = 1) ^^ b && decide (v = 1))) _ _ _

theorem table_mul (f g : Word r) : table (f * g) = table f &&& table g := Nat.eq_of_testBit_eq fun n => by
  simp only [Nat.testBit_and, testBit_table, Pi.mul_apply]
  exact (by decide : ∀ (b : Bool) (u v : F2), (b && decide (u * v = 1)) = (b && decide (u = 1) && (b && decide (v = 1)))) _ _ _

theorem table_one : table (1 : Word r) = 1 <<< 2 ^ r - 1 :=
  Nat.eq_of_testBit_eq fun n => by simp [testBit_table, Nat.one_shiftLeft]

theorem table_coordinate (i : Fin r) : table (fun z => z i) = coordinateTable r i := Nat.eq_of_testBit_eq fun n => by
  rw [testBit_table]
  by_cases h : n < 2 ^ r
  · cases bit : (coordinateTable r i).testBit n <;> simp [h, point, bit]
  · have small : coordinateTable r i < 2 ^ n := by
      rw [coordinateTable, Nat.one_shiftLeft, Nat.one_shiftLeft]
      exact (Nat.div_lt_self (Nat.two_pow_pos _) (Nat.succ_lt_succ (Nat.two_pow_pos _))).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (by omega))
    simp [h, Nat.testBit_lt_two_pow small]

/-- The Möbius transform in the first `k` coordinates. For `k = r` it turns values into coefficients. -/
def mobius (r A k : ℕ) : ℕ := k.rec A fun k B => B.xor ((B.shiftRight (2 ^ k)).land (coordinateTable r k))

theorem mobius_succ (r A k : ℕ) : mobius r A (k + 1) = mobius r A k ^^^ (mobius r A k >>> 2 ^ k &&& coordinateTable r k) := rfl

/-- The coefficients that occur in the products of `A` with fewer than `d` of the first `k` coordinates. -/
def lowMask (r : ℕ) : (k d A : ℕ) → ℕ
  | 0, d, A => bif d.beq 0 then 0 else mobius r A r
  | k + 1, d, A => bif d.beq 0 then 0 else lowMask r k d A ||| lowMask r k (d - 1) (coordinateTable r k &&& A)

/-- The coefficients of degree `d` and more. -/
def leadingPart (r d A : ℕ) : ℕ := mobius r A r ^^^ (mobius r A r &&& lowMask r r d (1 <<< 2 ^ r - 1))

theorem isLinear_leadingPart (r d : ℕ) : IsLinear fun f : Word r => leadingPart r d (table f) := fun f g => by
  have linear (A B k : ℕ) : mobius r (A ^^^ B) k = mobius r A k ^^^ mobius r B k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [mobius_succ, ih, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]; ac_rfl
  simp only [leadingPart, table_add f g, linear, Nat.and_xor_distrib_right]
  ac_rfl

theorem testBit_lowMask {k d n : ℕ} {S : Finset (Fin r)} {f : Word r} (early : ∀ i ∈ S, (i : ℕ) < k) (small : #S < d)
    (occurs : (mobius r (table (monomial S * f)) r).testBit n = true) : (lowMask r k d (table f)).testBit n = true := by
  induction k generalizing d S f with
  | zero =>
    obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun i mem => Nat.not_lt_zero _ (early i mem)
    simpa [lowMask, cond_eq_ite, small.ne_bot, monomial_empty, show d ≠ 0 by omega] using occurs
  | succ k ih =>
    simp only [lowMask, cond_eq_ite, Nat.beq_eq, ite_eq_right (show d ≠ 0 by omega), Nat.testBit_or, Bool.or_eq_true]
    by_cases last : ∃ i ∈ S, (i : ℕ) = k
    · obtain ⟨i, mem, rfl⟩ := last
      have size := card_erase_add_one mem
      rw [← table_coordinate, ← table_mul]
      refine .inr (ih (S := S.erase i) (fun j hj => ?_) (by omega) ?_)
      · have := early j (mem_of_mem_erase hj)
        have := Fin.val_ne_of_ne (ne_of_mem_erase hj)
        omega
      · rwa [← mul_assoc, show (monomial (S.erase i) * fun z => z i) = monomial S from funext fun z => prod_erase_mul S z mem]
    · exact .inl (ih (fun i mem => lt_of_le_of_ne (Nat.le_of_lt_succ (early i mem)) fun h => last ⟨i, mem, h⟩) small occurs)

theorem below_le_kernel (r d : ℕ) : below r d ≤ (isLinear_leadingPart r d).kernel := below_le fun S small =>
  show leadingPart r d (table (monomial S)) = 0 from Nat.eq_of_testBit_eq fun n => by
    have := testBit_lowMask (f := 1) (n := n) (fun i _ => i.2) small
    rw [mul_one, table_one] at this
    cases bit : (mobius r (table (monomial S)) r).testBit n <;> simp [leadingPart, bit, this]

end ConcreteGap.Code
