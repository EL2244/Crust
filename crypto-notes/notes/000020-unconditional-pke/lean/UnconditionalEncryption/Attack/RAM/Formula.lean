import UnconditionalEncryption.Statements.RandomAccess
import Shared.Complexity.WordRAM.Language

/-!
# Formulas with random access

The attack is written in a small language of formulas. A formula can read the input or an array at any address that it computes,
and its only loop is a sum. Its cost is the number of terms that it adds up. `Compile` shows that the word RAM evaluates a formula
within a constant factor of that cost.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Finset
open Function (update)
open WordRAM (NatOp)
open FinEnum (equiv)

variable {V ι κ : Type} [DecidableEq V] [FinEnum ι] [FinEnum κ]

/-- The number of `i` in the natural order. -/
def number (i : ι) : ℕ := equiv i

theorem number_injective : Function.Injective (number (ι := ι)) := Fin.val_injective.comp equiv.injective

theorem sum_number [Fintype ι] (f : ℕ → ℕ) : ∑ i : ι, f (number i) = ∑ i ∈ range (FinEnum.card ι), f i :=
  (equiv.sum_comp fun i : Fin (FinEnum.card ι) => f i).trans (Fin.sum_univ_eq_sum_range f _)

structure Memory : Type where
  input : ℕ → ℕ
  array : ℕ → ℕ → ℕ

deriving instance DecidableEq for WordRAM.NatOp

inductive Formula (V : Type) : Type
  | literal (c : ℕ)
  | var (v : V)
  | input (address : Formula V)
  | entry (array : ℕ) (address : Formula V)
  | operate (o : NatOp) (a b : Formula V)
  /-- The sum of `body` for `v = 0, …, n - 1`. -/
  | total (v : V) (n body : Formula V)
  /-- The value of `body` for `v = a`. -/
  | letIn (v : V) (a body : Formula V)
  deriving DecidableEq

namespace Formula

def eval (M : Memory) (ρ : V → ℕ) : Formula V → ℕ
  | literal c => c
  | var v => ρ v
  | input i => M.input (i.eval M ρ)
  | entry a i => M.array a (i.eval M ρ)
  | operate o a b => o.eval (a.eval M ρ) (b.eval M ρ)
  | total v n body => ∑ i ∈ range (n.eval M ρ), body.eval M (update ρ v i)
  | letIn v a body => body.eval M (update ρ v (a.eval M ρ))

def cost (M : Memory) (ρ : V → ℕ) : Formula V → ℕ
  | literal _ | var _ => 0
  | input i | entry _ i => i.cost M ρ
  | operate _ a b => a.cost M ρ + b.cost M ρ
  | total v n body => n.cost M ρ + ∑ i ∈ range (n.eval M ρ), (body.cost M (update ρ v i) + 1)
  | letIn v a body => a.cost M ρ + body.cost M (update ρ v (a.eval M ρ))

/-! ## Arithmetic, bits and tests -/

instance {c : ℕ} : OfNat (Formula V) c := ⟨literal c⟩
instance : Add (Formula V) := ⟨operate .add⟩
instance : Sub (Formula V) := ⟨operate .sub⟩
instance : Mul (Formula V) := ⟨operate .mul⟩
instance : Div (Formula V) := ⟨operate .div⟩

def modTwo (a : Formula V) : Formula V := operate .mod a 2
def parity (v : V) (n body : Formula V) : Formula V := modTwo (total v n body)

/-- A test is a formula that is not 0 when the answer is yes. So a product means "and", and a sum means "there is". -/
def negate (test : Formula V) : Formula V := 1 - test
def differ (a b : Formula V) : Formula V := a - b + (b - a)
def equal (a b : Formula V) : Formula V := negate (differ a b)
def thereIs (v : V) (n test : Formula V) : Formula V := total v n test
def forAll (v : V) (n test : Formula V) : Formula V := negate (thereIs v n (negate test))
def asBit (test : Formula V) : Formula V := operate .less 0 test

variable {M : Memory} {ρ : V → ℕ} {v : V} {a b n body : Formula V}

@[simp] theorem eval_ofNat (c : ℕ) : (no_index (OfNat.ofNat c) : Formula V).eval M ρ = OfNat.ofNat c := rfl
@[simp] theorem eval_add : (a + b).eval M ρ = a.eval M ρ + b.eval M ρ := rfl
@[simp] theorem eval_sub : (a - b).eval M ρ = a.eval M ρ - b.eval M ρ := rfl
@[simp] theorem eval_mul : (a * b).eval M ρ = a.eval M ρ * b.eval M ρ := rfl
@[simp] theorem eval_div : (a / b).eval M ρ = a.eval M ρ / b.eval M ρ := rfl
@[simp] theorem eval_var : (var v).eval M ρ = ρ v := rfl
@[simp] theorem cost_add : (a + b).cost M ρ = a.cost M ρ + b.cost M ρ := rfl

theorem eval_total [Fintype ι] {f : ι → ℕ} (count : n.eval M ρ = FinEnum.card ι)
    (terms : ∀ i, body.eval M (update ρ v (number i)) = f i) : (total v n body).eval M ρ = ∑ i, f i := by
  rw [eval, count, ← sum_number]
  exact sum_congr rfl fun i _ => terms i

/-- The formula computes the number of `x`. For a bit, this is the bit itself. -/
structure Is (a : Formula V) (M : Memory) (ρ : V → ℕ) (x : ι) : Prop where
  eq : a.eval M ρ = number x

/-- The formula tests whether `p` holds. -/
structure Tests (a : Formula V) (M : Memory) (ρ : V → ℕ) (p : Prop) : Prop where
  iff : a.eval M ρ ≠ 0 ↔ p

namespace Is

theorem pair {x : ι} {y : κ} (ha : a.Is M ρ x) (count : n.eval M ρ = FinEnum.card κ) (hb : b.Is M ρ y) :
    (a * n + b).Is M ρ (x, y) :=
  ⟨by rw [eval_add, eval_mul, ha.eq, hb.eq, count, add_comm, mul_comm]; rfl⟩

theorem letIn {c : ℕ} {x : ι} (value : a.eval M ρ = c) (h : body.Is M (update ρ v c) x) : (letIn v a body).Is M ρ x :=
  ⟨by rw [eval, value, h.eq]⟩

theorem cast {x : F2} (h : a.Is M ρ x) : (a.eval M ρ : F2) = x := h.eq ▸ ZMod.natCast_zmod_val x

theorem of_cast {x : F2} (h : (a.eval M ρ : F2) = x) : a.modTwo.Is M ρ x := h ▸ ⟨(ZMod.val_natCast 2 _).symm⟩

theorem add {x y : F2} (ha : a.Is M ρ x) (hb : b.Is M ρ y) : (a + b).modTwo.Is M ρ (x + y) :=
  of_cast (by rw [eval_add, Nat.cast_add, ha.cast, hb.cast])

theorem mul {x y : F2} (ha : a.Is M ρ x) (hb : b.Is M ρ y) : (a * b).Is M ρ (x * y) :=
  have bits : ∀ x y : F2, x.val * y.val = (x * y).val := by decide
  ⟨by rw [eval_mul, ha.eq, hb.eq]; exact bits x y⟩

theorem parity [Fintype ι] {f : ι → F2} (count : n.eval M ρ = FinEnum.card ι)
    (terms : ∀ i, body.Is M (update ρ v (number i)) (f i)) : (parity v n body).Is M ρ (∑ i, f i) :=
  of_cast <| by
    rw [eval_total count fun _ => rfl, Nat.cast_sum]
    exact sum_congr rfl fun i _ => (terms i).cast

end Is

namespace Tests
variable {p q : Prop}

theorem congr (h : a.Tests M ρ p) (same : q ↔ p) : a.Tests M ρ q := ⟨h.iff.trans same.symm⟩

theorem letIn {c : ℕ} (value : a.eval M ρ = c) (h : body.Tests M (update ρ v c) p) : (letIn v a body).Tests M ρ p :=
  ⟨by rw [eval, value, h.iff]⟩

theorem negate (h : a.Tests M ρ p) : a.negate.Tests M ρ ¬p :=
  ⟨by rw [← h.iff]; change 1 - a.eval M ρ ≠ 0 ↔ _; omega⟩

theorem and (ha : a.Tests M ρ p) (hb : b.Tests M ρ q) : (a * b).Tests M ρ (p ∧ q) :=
  ⟨mul_ne_zero_iff.trans (and_congr ha.iff hb.iff)⟩

theorem differ {x y : ι} (ha : a.Is M ρ x) (hb : b.Is M ρ y) : (differ a b).Tests M ρ (x ≠ y) :=
  ⟨by rw [← number_injective.ne_iff (x := x), Formula.differ, eval_add, eval_sub, eval_sub, ha.eq, hb.eq]; omega⟩

theorem equal {x y : ι} (ha : a.Is M ρ x) (hb : b.Is M ρ y) : (equal a b).Tests M ρ (x = y) :=
  (differ ha hb).negate.congr not_not.symm

theorem thereIs {p : ι → Prop} (count : n.eval M ρ = FinEnum.card ι) (tests : ∀ i, body.Tests M (update ρ v (number i)) (p i)) :
    (thereIs v n body).Tests M ρ (∃ i, p i) := by
  constructor
  simp [Formula.thereIs, eval_total count fun _ => rfl, ← (tests _).iff]

theorem forAll {p : ι → Prop} (count : n.eval M ρ = FinEnum.card ι) (tests : ∀ i, body.Tests M (update ρ v (number i)) (p i)) :
    (forAll v n body).Tests M ρ (∀ i, p i) :=
  (thereIs count fun i => (tests i).negate).negate.congr not_exists_not.symm

theorem asBit [Decidable p] (h : a.Tests M ρ p) : a.asBit.Is M ρ (flag p) :=
  ⟨(if_congr (Nat.pos_iff_ne_zero.trans h.iff) rfl rfl).trans (apply_ite number p (1 : F2) 0).symm⟩

end Tests

/-! ## The cost of nested sums -/

/-- How deeply the sums are nested. -/
def depth : Formula V → ℕ
  | literal _ | var _ => 0
  | input i | entry _ i => i.depth
  | operate _ a b | letIn _ a b => max a.depth b.depth
  | total _ n body => max n.depth (body.depth + 1)

/-- The lengths of all the sums. -/
def limits : Formula V → List (Formula V)
  | literal _ | var _ => []
  | input i | entry _ i => i.limits
  | operate _ a b | letIn _ a b => a.limits ++ b.limits
  | total _ n body => n :: (n.limits ++ body.limits)

/-- Sums of at most `X` terms, nested `d` deep, cost `O(Xᵈ)`. -/
theorem cost_le {X d : ℕ} (pos : 0 < X) (short : ∀ n ∈ a.limits, ∀ ρ, n.eval M ρ ≤ X) (nested : a.depth ≤ d) :
    a.cost M ρ ≤ a.limits.length * X ^ d := by
  induction a generalizing ρ d with
  | literal | var => exact Nat.zero_le _
  | input _ ih | entry _ _ ih => exact ih short nested
  | operate _ _ _ first second | letIn _ _ _ first second =>
    rw [limits, List.forall_mem_append] at short
    rw [limits, List.length_append, add_mul]
    exact Nat.add_le_add (first short.1 (le_of_max_le_left nested)) (second short.2 (le_of_max_le_right nested))
  | total v n body first second =>
    rw [limits, List.forall_mem_cons, List.forall_mem_append] at short
    rw [depth, max_le_iff] at nested
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    calc _ ≤ n.limits.length * X ^ (d + 1) + ∑ _i ∈ range (n.eval M ρ), (body.limits.length * X ^ d + X ^ d) :=
          Nat.add_le_add (first short.2.1 nested.1) <|
            sum_le_sum fun _ _ => Nat.add_le_add (second short.2.2 (by omega)) (Nat.pow_pos pos)
      _ ≤ n.limits.length * X ^ (d + 1) + X * (body.limits.length * X ^ d + X ^ d) := by
          rw [sum_const, card_range, smul_eq_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (short.1 ρ)) _
      _ = _ := by rw [limits, List.length_cons, List.length_append]; ring

theorem cost_eq_zero (noSums : a.depth = 0) : a.cost M ρ = 0 := by
  induction a generalizing ρ <;> simp_all [depth, cost]

end Formula
end UnconditionalEncryption.RAM
