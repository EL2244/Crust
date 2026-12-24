import Majority.Definitions.Functions
import Shared.Probability.Basic
import Shared.Probability.Fourier.Degree

/-!
# The cube

Counting and flipping bits, relevant variables, parities, and a single notation for AND and OR.
-/

namespace Majority
open Finset
export Cube (flipAt flipAt_self flipAt_of_ne flipAt_flipAt)

variable {ι : Type}

/-- The OR of two functions if `c` is 1, and their AND if `c` is 0. Either way, an input equal to `c` decides the
gate. -/
def gate (c : Bool) (f g : BoolFn ι) : BoolFn ι := fun x => if f x = c then c else g x

theorem gate_true (f g : BoolFn ι) : gate true f g = fun x => f x || g x := by
  funext x; unfold gate; cases f x <;> rfl

theorem gate_false (f g : BoolFn ι) : gate false f g = fun x => f x && g x := by
  funext x; unfold gate; cases f x <;> rfl

theorem gate_comm (c : Bool) (f g : BoolFn ι) : gate c f g = gate c g f := by
  funext x; unfold gate; cases c <;> cases f x <;> cases g x <;> rfl

/-- The function takes only one value. -/
def IsConstant (f : BoolFn ι) : Prop := ∀ x y, f x = f y

theorem IsConstant.exists_eq {f : BoolFn ι} (h : IsConstant f) : ∃ b, f = fun _ => b :=
  ⟨f fun _ => false, funext fun _ => h _ _⟩

variable [DecidableEq ι]

/-! ## Flipping bits -/

@[simp] theorem bitNot_eq_not (b : Bool) : BitType.not b = !b := rfl

attribute [scoped simp] flipAt_of_ne

theorem flipAt_apply (i : ι) (x : ι → Bool) (j : ι) : flipAt i x j = if j = i then !x j else x j := by
  split_ifs with h <;> simp [h]

theorem flipAt_comm (i j : ι) (x : ι → Bool) : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k; simp only [flipAt_apply]; split_ifs <;> rfl

theorem bijective_flipAt (i : ι) : Function.Bijective (flipAt i : (ι → Bool) → ι → Bool) :=
  Function.Involutive.bijective (flipAt_flipAt i)

/-! ## Parities

The first four lemmas are the rules for finite sums, with XOR written for +. -/

omit [DecidableEq ι] in
@[simp] theorem parity_empty (x : ι → Bool) : parity ∅ x = false := rfl

omit [DecidableEq ι] in
@[simp] theorem parity_singleton (i : ι) (x : ι → Bool) : parity {i} x = x i := sum_singleton ..

theorem parity_insert {i : ι} {S : Finset ι} (h : i ∉ S) (x : ι → Bool) : parity (insert i S) x = (x i ^^ parity S x) :=
  sum_insert h

theorem parity_union {S T : Finset ι} (h : Disjoint S T) (x : ι → Bool) : parity (S ∪ T) x = (parity S x ^^ parity T x) :=
  sum_union h

omit [DecidableEq ι] in
/-- The parity says whether the number of ones is odd. -/
theorem parity_eq_decide (S : Finset ι) (x : ι → Bool) : parity S x = decide (#{i ∈ S | x i} % 2 = 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih =>
    rw [parity_insert hi, ih, filter_insert]
    cases x i
    · simp
    · rw [ite_eq_left rfl, card_insert_of_notMem (by simp [hi])]; grind

theorem parity_flipAt (S : Finset ι) (i : ι) (x : ι → Bool) : parity S (flipAt i x) = (parity S x ^^ decide (i ∈ S)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [parity_insert hj, parity_insert hj, ih]
    by_cases h : j = i
    · subst h; simp [hj]
    · simp [h, Ne.symm h]

variable [Fintype ι]

theorem ex_flipAt (i : ι) (φ : (ι → Bool) → ℝ) : ((unif (ι → Bool)).ex fun x => φ (flipAt i x)) = (unif (ι → Bool)).ex φ :=
  ex_unif_comp (Cube.law_flipAt i) φ

theorem sum_flipAt (i : ι) (φ : (ι → Bool) → ℝ) : ∑ x, φ (flipAt i x) = ∑ x, φ x := (bijective_flipAt i).sum_comp φ

/-- We can walk from `x` to `y` by flipping the bits in which they differ. -/
theorem flip_induction {P : (ι → Bool) → Prop} {x y : ι → Bool} (start : P x)
    (step : ∀ z i, x i ≠ y i → P z → P (flipAt i z)) : P y := by
  suffices h : ∀ S : Finset ι, P fun i => if i ∈ S then y i else x i by simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using start
  | insert j S hj ih =>
    by_cases h : x j = y j
    · exact Eq.subst (funext fun i => by grind) ih
    · refine Eq.subst (funext fun i => ?_) (step _ j h ih)
      by_cases e : i = j
      · subst e; revert h; simp only [flipAt_self, hj, mem_insert_self]; cases x i <;> cases y i <;> simp
      · simp [e]

/-! ## The number of ones -/

omit [DecidableEq ι] in
theorem ones_eq_card (x : ι → Bool) : ones x = #{i | x i} := by simp [hammingNorm, Bool.zero_eq_false]

omit [DecidableEq ι] in
theorem strictMono_ones : StrictMono (ones : (ι → Bool) → ℕ) := fun x y h => by
  obtain ⟨le, i, lt⟩ := Pi.lt_def.1 h
  rw [ones_eq_card, ones_eq_card]
  refine card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun j _ => Bool.le_iff_imp.1 (le j))).2 ⟨i, ?_⟩)
  simp [Bool.lt_iff.1 lt]

/-! ## Relevant variables -/

/-- The variables that are sensitive somewhere. -/
def relevant (f : BoolFn ι) : Finset ι := {i | ∃ x, f (flipAt i x) ≠ f x}

theorem mem_relevant {f : BoolFn ι} {i : ι} : i ∈ relevant f ↔ ∃ x, f (flipAt i x) ≠ f x := by simp [relevant]

theorem flipAt_irrelevant {f : BoolFn ι} {i : ι} (h : i ∉ relevant f) (x : ι → Bool) : f (flipAt i x) = f x :=
  by_contra fun e => h (mem_relevant.2 ⟨x, e⟩)

theorem dependsOn_relevant (f : BoolFn ι) : DependsOn f (relevant f) := fun x _ h =>
  flip_induction (P := fun z => f x = f z) rfl fun z i hi e => e.trans (flipAt_irrelevant (mt (h i) hi) z).symm

theorem relevant_nonempty {f : BoolFn ι} (h : ¬IsConstant f) : (relevant f).Nonempty :=
  by_contra fun e => h fun _ _ => dependsOn_relevant f fun i hi => (e ⟨i, hi⟩).elim

theorem sensitivity_le_card_relevant (f : BoolFn ι) (x : ι → Bool) : sensitivity f x ≤ #(relevant f) :=
  card_le_card fun _ hi => mem_relevant.2 ⟨x, (mem_filter.1 hi).2⟩

/-! ## Sensitivity and influence -/

theorem sensitivity_eq_sum (f : BoolFn ι) (x : ι → Bool) :
    (sensitivity f x : ℝ) = ∑ i, if f (flipAt i x) ≠ f x then 1 else 0 := by
  rw [sensitivity, sum_boole]

@[simp] theorem sensitivity_const (b : Bool) (x : ι → Bool) : sensitivity (fun _ => b) x = 0 := by simp [sensitivity]

theorem totalInfluence_nonneg (f : BoolFn ι) : 0 ≤ totalInfluence f := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _

end Majority
