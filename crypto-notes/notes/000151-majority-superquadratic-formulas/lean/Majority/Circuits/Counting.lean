import Majority.Definitions.Circuits
import Majority.Background.Cube
import Shared.Complexity.Boolean.Formula

/-!
# Counting the ones in linear size and logarithmic depth

Every symmetric function has a circuit of AND, OR and NOT gates with linear size and logarithmic depth, so majority and
parity meet the hypotheses of Theorem 17.3. Add up the bits in a balanced tree of adders. The digit j of a sum at the
level k of the tree is ready after k + j steps. The function is then looked up from the log n digits of the total.
-/

namespace Majority.Counting
open Complexity Finset

variable {ι : Type}

/-- A gate of two arguments, applied to two circuits. -/
private theorem apply_two {f g : BoolFn ι} {s t d : ℕ} {fn : (Fin 2 → Bool) → Bool} (gate : andOrNot ⟨2, fn⟩)
    (hf : InSizeDepth andOrNot f s d) (hg : InSizeDepth andOrNot g t d) :
    InSizeDepth andOrNot (fun x => fn ![f x, g x]) (s + t + 1) (d + 1) :=
  ((InSizeDepth.gate gate).comp ((MapInSizeDepth.sumElim hf hg).reindex fun i : Fin 2 =>
    if i = 0 then .inl () else .inr ())).congr fun _ => congrArg fn (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Any function of n bits, by cases on one bit after another. -/
theorem lookUp : ∀ {n : ℕ} (φ : BoolFn (Fin n)), InSizeDepth andOrNot φ (4 * (2 ^ n - 1)) (2 * n + 1)
  | 0, φ => (InSizeDepth.const (φ nofun)).congr fun _ => congrArg φ (funext nofun)
  | n + 1, φ => by
    have rest (b : Bool) := (lookUp fun y => φ (Fin.cons b y)).rename (Fin.succ (n := n))
    have one := apply_two (.inl (.inl rfl)) (InSizeDepth.input (s := 0) (0 : Fin (n + 1))) (rest true)
    have negated := ((InSizeDepth.gate (B := andOrNot) (.inr rfl)).rename fun _ => (0 : Fin (n + 1))).mono le_rfl
      (show 1 ≤ 2 * n + 1 by omega)
    have zero := apply_two (.inl (.inl rfl)) negated (rest false)
    refine ((apply_two (.inl (.inr rfl)) one zero).mono ?_ le_rfl).congr fun x => ?_
    · have := Nat.two_pow_pos n
      omega
    · refine (congrArg φ (Fin.cons_self_tail x).symm).trans ?_
      cases h : x 0 <;> simp [notGate, h, Fin.tail_def]

/-- The carry into the digit `j` of a sum. -/
def carry (a b j : ℕ) : Bool := 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j

theorem testBit_add (a b j : ℕ) : (a + b).testBit j = (a.testBit j ^^ b.testBit j ^^ carry a b j) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (Nat.two_pow_pos j), carry]
  grind

theorem carry_succ (a b j : ℕ) :
    carry a b (j + 1) = (a.testBit j && b.testBit j || carry a b j && (a.testBit j || b.testBit j)) := by
  have := Nat.mod_lt a (Nat.two_pow_pos j)
  have := Nat.mod_lt b (Nat.two_pow_pos j)
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ, carry]
  rw [pow_succ]
  rcases (a / 2 ^ j).mod_two_eq_zero_or_one with x | x <;> rcases (b / 2 ^ j).mod_two_eq_zero_or_one with y | y <;>
    simp [x, y] <;> omega

/-- The digits of the number of ones among 2^k bits, with gates of three arguments. -/
theorem exists_adders {k : ℕ} {l : List ι} (short : l.length ≤ 2 ^ k) : ∃ T : Finset (BoolFn ι),
    #T + 2 * k + 6 ≤ 6 * 2 ^ k ∧ ∀ j, InNetwork (·.arity ≤ 3) ↑T (k + j) fun x => (l.countP x).testBit j := by
  classical
  refine (balanced_induction (P := fun k l => l.length ≤ 2 ^ k ∧ ∃ T : Finset (BoolFn ι), #T + 2 * k + 6 ≤ 6 * 2 ^ k ∧
    ∀ j, InNetwork (·.arity ≤ 3) ↑T (k + j) fun x => (l.countP x).testBit j) ?_ (fun i => ?_) ?_ short).2
  · exact ⟨by simp, ∅, by simp, fun j => by simpa using .const _ false⟩
  · refine ⟨by simp, ∅, by simp, fun j => ?_⟩
    rcases j with _ | j
    · exact Eq.subst (funext fun x => by cases h : x i <;> simp [h]) (InNetwork.input _ i)
    · exact Eq.subst (funext fun x => by cases h : x i <;> simp [h, Nat.testBit_succ]) (InNetwork.const _ false)
  rintro k l l' ⟨short, A, sizeA, hA⟩ ⟨short', B, sizeB, hB⟩
  have length : (l ++ l').length ≤ 2 ^ (k + 1) := by rw [List.length_append]; omega
  let digit (j : ℕ) : BoolFn ι := fun x => ((l ++ l').countP x).testBit j
  let carried (j : ℕ) : BoolFn ι := fun x => carry (l.countP x) (l'.countP x) j
  let T := A ∪ B ∪ ((range (k + 2)).image digit ∪ (range (k + 2)).image carried)
  have adder {j : ℕ} (fn : Bool → Bool → Bool → Bool) {f : BoolFn ι} (mem : f ∈ T)
      (ready : InNetwork (·.arity ≤ 3) ↑T (k + j) (carried j))
      (eq : ∀ x, f x = fn ((l.countP x).testBit j) ((l'.countP x).testBit j) (carried j x)) :
      InNetwork (·.arity ≤ 3) ↑T (k + j + 1) f := by
    obtain rfl := funext eq
    refine .gate (g := ⟨3, fun y => fn (y 0) (y 1) (y 2)⟩)
      (h := ![fun x => (l.countP x).testBit j, fun x => (l'.countP x).testBit j, carried j]) le_rfl (fun a => ?_) mem
    fin_cases a
    exacts [(hA j).mono (fun _ h => mem_union_left _ (mem_union_left _ h)) le_rfl,
      (hB j).mono (fun _ h => mem_union_left _ (mem_union_right _ h)) le_rfl, ready]
  have carries (j : ℕ) (hj : j < k + 2) : InNetwork (·.arity ≤ 3) ↑T (k + j) (carried j) := by
    induction j with
    | zero => exact Eq.subst (funext fun x => by simp [carried, carry, Nat.mod_one]) (InNetwork.const _ false)
    | succ j ih =>
      exact adder (fun a b c => a && b || c && (a || b))
        (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 hj)))) (ih (by omega)) fun _ => carry_succ ..
  refine ⟨length, T, ?_, fun j => ?_⟩
  · have := card_union_le (A ∪ B) ((range (k + 2)).image digit ∪ (range (k + 2)).image carried)
    have := card_union_le A B
    have := card_union_le ((range (k + 2)).image digit) ((range (k + 2)).image carried)
    have := (card_image_le (f := digit)).trans (card_range (k + 2)).le
    have := (card_image_le (f := carried)).trans (card_range (k + 2)).le
    simp only [T]
    omega
  rcases lt_or_ge j (k + 2) with hj | hj
  · refine (adder (f := digit j) (fun a b c => a ^^ b ^^ c)
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_range.2 hj)))) (carries j hj) fun x => ?_).mono
      subset_rfl (by omega)
    simp only [digit, carried, List.countP_append, testBit_add]
  · exact Eq.subst (funext fun x => (Nat.testBit_eq_false_of_lt
      ((List.countP_le_length.trans length).trans_lt (Nat.pow_lt_pow_right one_lt_two hj))).symm) (InNetwork.const _ false)

/-- A symmetric function of 2^k bits. -/
theorem inSizeDepth_symmetric {n k : ℕ} (short : n ≤ 2 ^ k) (φ : ℕ → Bool) :
    InSizeDepth andOrNot (fun x : Fin n → Bool => φ (ones x)) (176 * 2 ^ k) (16 * k + 3) := by
  obtain ⟨T, size, digits⟩ := exists_adders (l := List.finRange n) (k := k) (by simpa using short)
  have count (x : Fin n → Bool) : (List.finRange n).countP x = ones x := by
    rw [ones_eq_card, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    exact congrArg card (Finset.ext (by simp))
  have total : MapInSizeDepth (·.arity ≤ 3) (fun (x : Fin n → Bool) (j : Fin (k + 1)) => (ones x).testBit j) (6 * 2 ^ k) (2 * k) :=
    mapInSizeDepth_iff_network.2 ⟨T, by omega, fun j => by simpa only [count] using (digits j).mono subset_rfl (by omega)⟩
  have gates (g : Gate) (small : g.arity ≤ 3) : InSizeDepth andOrNot g.fn 28 7 :=
    (lookUp g.fn).mono (by have := Nat.pow_le_pow_right two_pos small; omega) (by omega)
  refine (((lookUp fun y => φ (Nat.ofBits y)).comp (total.change_gates gates)).mono (by omega) (by omega)).congr fun x => ?_
  have : ones x ≤ n := hammingNorm_le_card_fintype.trans (Fintype.card_fin n).le
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt (by omega)]

end Majority.Counting
