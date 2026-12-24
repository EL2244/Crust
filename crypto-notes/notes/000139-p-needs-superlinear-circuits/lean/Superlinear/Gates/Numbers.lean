import Superlinear.Gates.Rules
import Shared.Complexity.Circuit.Numbers

/-! # Circuits for numbers (Lemma A.1)

`bin k n` is the number `n` modulo `2 ^ k`, written in `k` bits with the lowest first, and `num x` is the number that a
word stands for. Adding, comparing and subtracting take a linear number of gates, and so does counting the ones in a
string. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {α ι : Type} [Bits α] {s t u j k n : ℕ}

theorem two_pow_le {a b : ℕ} (h : a ≤ b := by omega) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem num_nil (x : Word 0) : num x = 0 := Fin.sum_univ_zero _

theorem num_eq_head_add (x : Word (k + 1)) : num x = (x 0).val + 2 * num fun i : Fin k => x i.succ := by
  rw [num, num, Fin.sum_univ_succ, mul_sum]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, Nat.pow_succ]; ring

theorem bin_head_add (b : F2) (n : ℕ) : bin (k + 1) (b.val + 2 * n) = Fin.cons b (bin k n) := by
  have := ZMod.val_lt b
  refine num_injective ?_
  rw [num_eq_head_add (Fin.cons _ _)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [num_bin_eq_mod, num_bin_eq_mod, Nat.pow_succ', Nat.mod_mul, show (b.val + 2 * n) / 2 = n by omega]
  omega

/-- A sum over all words is a sum over the numbers below `2 ^ k`. -/
theorem sum_num {M : Type} [AddCommMonoid M] (F : ℕ → M) {_ : Fintype (Word k)} :
    ∑ x : Word k, F (num x) = ∑ i ∈ range (2 ^ k), F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (binEquiv k) _ _ fun i => congrArg F (num_bin i.2).symm).symm

/-- Five gates turn three bits into their sum and a carry. -/
theorem full_adder : ∀ a b c : F2, a.val + b.val + c.val = (a + b + c).val + 2 * (a * b + (a + b) * c).val := by decide

namespace Circ
variable {M N : α → ℕ}

/-! ## Moving digits -/

@[gate_rule] theorem bin_num {f : α → Word j} (h : HasCirc f s) : HasCirc (fun x => bin k (num (f x))) s := by
  have pad : HasCirc (fun (y : Word j) (i : Fin k) => if h : i.val < j then y ⟨i, h⟩ else 0) 0 := by gates
  refine ((pad.comp h).mono (by omega)).congr fun x => funext fun i => ?_
  split_ifs with hi
  · exact congrFun (Complexity.bin_num (f x)) ⟨i, hi⟩
  · have := (num_lt (f x)).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
    simp [bin, binDigit, Nat.testBit_lt_two_pow this]

theorem bin_narrow (h : HasCirc (fun x => bin j (N x)) s) (hk : k ≤ j) : HasCirc (fun x => bin k (N x)) s :=
  reindex h fun i : Fin k => ⟨i.val, by omega⟩

@[gate_rule] theorem bin_val {f : α → F2} (h : HasCirc f s) : HasCirc (fun x => bin k (f x).val) s :=
  (bin_num (f := fun x (_ : Fin 1) => f x) (rewire h fun _ => ⟨(), fun _ => rfl⟩)).congr fun x => by
    rw [num_eq_head_add, num_nil]; rfl

@[gate_rule] theorem bin_div (h : HasCirc (fun x => bin (k + j) (N x)) s) : HasCirc (fun x => bin k (N x / 2 ^ j)) s :=
  (reindex h fun i : Fin k => ⟨i.val + j, by omega⟩).congr fun x => funext fun i => by
    simp only [bin, binDigit, Nat.testBit_div_two_pow]

@[gate_rule] theorem bin_mod (h : HasCirc (fun x => bin j (N x)) s) : HasCirc (fun x => bin k (N x % 2 ^ j)) s :=
  (bin_num h).congr fun x => by rw [num_bin_eq_mod]

@[gate_rule] theorem bin_shift (h : HasCirc (fun x => bin k (N x)) s) : HasCirc (fun x => bin k (N x * 2 ^ j)) s := by
  have shift : HasCirc (fun (y : Word k) (i : Fin k) =>
      if j ≤ i.val then y ⟨i - j, Nat.sub_lt_of_lt i.2⟩ else 0) 0 := by gates
  refine ((shift.comp h).mono (by omega)).congr fun x => funext fun i => ?_
  by_cases hi : j ≤ i.val <;> simp [bin, binDigit, Nat.testBit_mul_two_pow, hi]

/-! ## Adding -/

@[gate_rule] theorem bin_add (hM : HasCirc (fun x => bin k (M x)) s) (hN : HasCirc (fun x => bin k (N x)) t) :
    HasCirc (fun x => bin k (M x + N x)) (s + t + 5 * k) := by
  refine ((bin_narrow ((hasCirc_num_add k).comp (hM.prodMk hN)) k.le_succ).mono (by omega)).congr fun x => ?_
  refine num_injective ?_
  simp only [num_bin_eq_mod]
  exact Nat.add_mod ..

@[gate_rule] theorem bin_ite {P : α → Prop} {_ : ∀ x, Decidable (P x)} (hP : HasCirc P u)
    (hM : HasCirc (fun x => bin k (M x)) s) (hN : HasCirc (fun x => bin k (N x)) t) :
    HasCirc (fun x => bin k (if P x then M x else N x)) (u + s + t + 3 * k) :=
  ((Circ.ite hP hM hN).congr fun _ => apply_ite ..).mono (by rw [len_word])

theorem bin_sum {S : Finset ι} {N : α → ι → ℕ} (h : ∀ i ∈ S, HasCirc (fun x => bin k (N x i)) s) :
    HasCirc (fun x => bin k (∑ i ∈ S, N x i)) (S.card * (s + 5 * k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ((const (bin k 0)).congr fun x => by rw [sum_empty]).mono (Nat.zero_le _)
  | insert i S hi ih =>
    refine ((bin_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))).congr fun x => by rw [sum_insert hi]).mono ?_
    rw [card_insert_of_notMem hi, Nat.succ_mul S.card]
    omega

/-- Full adders turn `2m + 1` bits into one bit and `m` carries. -/
theorem carry_save (y : α → ℕ → F2) (hy : ∀ i, HasCirc (fun x => y x i) 0) : ∀ m, ∃ f : α → F2 × Word m,
    HasCirc f (5 * m) ∧ ∀ x, ∑ i ∈ range (2 * m + 1), (y x i).val = (f x).1.val + 2 * ∑ i, ((f x).2 i).val
  | 0 => ⟨fun x => (y x 0, 0), by gates, fun x => by simp⟩
  | m + 1 => by
    obtain ⟨f, circuit, total⟩ := carry_save y hy m
    refine ⟨fun x =>
      let z := f x
      let low := y x (2 * m + 1) + y x (2 * m + 2)
      (low + z.1, Fin.cons (y x (2 * m + 1) * y x (2 * m + 2) + low * z.1) z.2), by gates, fun x => ?_⟩
    have := full_adder (y x (2 * m + 1)) (y x (2 * m + 2)) (f x).1
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, total, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_assoc, Nat.reduceAdd] at this ⊢
    omega

/-- Counting the ones in a string. One round of full adders gives the lowest digit and leaves half as many carries to
count, so the costs form a geometric series. -/
theorem count_ones : ∀ k n, HasCirc (fun x : Word n => bin k (∑ i, (x i).val)) (5 * n)
  | 0, n => ((const 0).congr fun _ => funext fun i => i.elim0).mono (Nat.zero_le _)
  | k + 1, n => by
    obtain ⟨f, circuit, total⟩ :=
      carry_save (fun (x : Word n) i => if h : i < n then x ⟨i, h⟩ else 0) (fun i => by gates) (n / 2)
    have digits := (cons (fst Circ.id) ((count_ones k (n / 2)).comp (snd Circ.id))).comp circuit
    refine (digits.congr fun x => ?_).mono (by omega)
    refine Eq.trans (congrArg _ ?_) (bin_head_add _ _)
    rw [← total, ← sum_subset (s₁ := range n) (fun i hi => by simp at hi ⊢; omega)
      (fun i _ hi => by rw [dite_eq_right (by simpa using hi)]; rfl), ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [dite_eq_left i.2]

@[gate_rule] theorem bin_sum_val [Fintype ι] {f : α → ι → F2} (h : HasCirc f s) :
    HasCirc (fun x => bin k (∑ i, (f x i).val)) (5 * Fintype.card ι + s) :=
  ((count_ones k _).comp (reindex h (Fintype.equivFin ι).symm)).congr fun x =>
    congrArg _ (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (f x i).val).symm

@[gate_rule] theorem bin_card [Fintype ι] {P : α → ι → Prop} {_ : ∀ x, DecidablePred (P x)} (h : HasCirc P s) :
    HasCirc (fun x => bin k (univ.filter fun i => P x i).card) (5 * Fintype.card ι + s) := by
  classical
  have marks : HasCirc (fun (Q : ι → Prop) i => if Q i then (1 : F2) else 0) 0 := by gates
  refine ((bin_sum_val (marks.comp h)).mono (by omega)).congr fun x => congrArg _ ?_
  rw [card_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl

/-- Many short numbers are added with a constant number of gates for each bit. -/
@[gate_rule] theorem bin_sum_num [Fintype ι] {f : α → ι → Word j} (h : HasCirc f s) :
    HasCirc (fun x => bin k (∑ i, num (f x i))) (j * (5 * Fintype.card ι + 5 * k) + s) := by
  have byDigits : HasCirc (fun y : ι → Word j => bin k (∑ d : Fin j, (∑ i, (y i d).val) * 2 ^ d.val))
      (j * (5 * Fintype.card ι + 5 * k)) :=
    (bin_sum (s := 5 * Fintype.card ι) fun d _ => by gates).mono (by simp)
  refine (byDigits.comp h).congr fun x => congrArg _ ?_
  simp only [num, sum_mul]
  exact sum_comm

attribute [gate_rule] bin_sum

/-! ## Comparing -/

variable {f g : α → Word k}

@[gate_rule] theorem num_lt_num (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => num (f x) < num (g x)) (6 * k + (s + t)) :=
  (of_indicator (hasCirc_decide.1 ((hasCirc_num_lt k).comp (hf.prodMk hg)))).mono (by omega)

@[gate_rule] theorem num_le_num (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => num (f x) ≤ num (g x)) (6 * k + (t + s) + 1) :=
  of_iff (Circ.not (num_lt_num hg hf)) fun _ => by omega

@[gate_rule] theorem num_lt_const (hf : HasCirc f s) : HasCirc (fun x => num (f x) < n) (6 * k + s) := by
  by_cases h : n < 2 ^ k
  · exact of_iff (num_lt_num hf (const (bin k n))) fun x => by rw [num_bin h]
  · exact (of_iff (const True) fun x => iff_true_intro (by have := num_lt (f x); omega)).mono (Nat.zero_le _)

@[gate_rule] theorem num_le_const (hf : HasCirc f s) : HasCirc (fun x => num (f x) ≤ n) (6 * k + s) :=
  of_iff (num_lt_const (n := n + 1) hf) fun _ => by omega

/-- Comparing two numbers that fit into `k` bits. -/
theorem less (k : ℕ) (hM : HasCirc (fun x => bin k (M x)) s) (hN : HasCirc (fun x => bin k (N x)) t)
    (fitsM : ∀ x, M x < 2 ^ k) (fitsN : ∀ x, N x < 2 ^ k) : HasCirc (fun x => M x < N x) (6 * k + (s + t)) :=
  of_iff (num_lt_num hM hN) fun x => by rw [num_bin (fitsM x), num_bin (fitsN x)]

/-- Comparing a number that fits into `k` bits with any constant. -/
theorem at_most (k n : ℕ) (hN : HasCirc (fun x => bin k (N x)) s) (fits : ∀ x, N x < 2 ^ k) :
    HasCirc (fun x => N x ≤ n) (6 * k + s) := of_iff (num_le_const hN) fun x => by rw [num_bin (fits x)]

end Circ

/-! ## Subtracting -/

/-- Flipping all bits and adding 1 negates a number modulo `2 ^ k`. -/
theorem num_complement {k : ℕ} (x : Word k) : (num fun i => x i + 1) + num x + 1 = 2 ^ k := by
  induction k with
  | zero => simp [num_nil]
  | succ k ih =>
    have := ih fun i => x i.succ
    have := (by decide : ∀ b : F2, (b + 1).val + b.val = 1) (x 0)
    rw [num_eq_head_add, num_eq_head_add x, Nat.pow_succ]
    omega

/-- Subtraction, with the result 0 in place of a negative number. -/
theorem Circ.subtractor (k : ℕ) : HasCirc (fun p : Word k × Word k => bin k (num p.1 - num p.2)) (20 * k) := by
  have circuit : HasCirc (fun p : Word k × Word k =>
    bin k (if num p.1 < num p.2 then 0 else num p.1 + (num fun i => p.2 i + 1) + 1)) (20 * k) := by gates
  refine circuit.congr fun p => num_injective ?_
  have := num_complement p.2
  rw [num_bin_eq_mod, num_bin_eq_mod]
  split_ifs
  · congr 1; omega
  · rw [← Nat.add_mod_right]; congr 1; omega

end Superlinear
