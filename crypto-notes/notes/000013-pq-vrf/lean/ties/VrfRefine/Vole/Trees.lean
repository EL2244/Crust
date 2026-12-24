import Vrf.Symmetric.Proof.Bytes
import Vrf.Vole.Proof.Val
/-! # Trees and rows, with leaves named by numbers -/
noncomputable section
namespace VrfRefine.Vole
open Classical Common Vrf.Vole Vrf.Symmetric.Coded Finset
open Vrf.Math (bit)
open Size (leaf)

theorem two_bits : ∀ a : F2, a = 0 ∨ a = 1 := by decide
theorem add_self {M : Type} [AddCommGroup M] [Module F2 M] (x : M) : x + x = 0 := by
  rw [← two_smul F2, show (2 : F2) = 0 from rfl, zero_smul]
theorem bit_mod_of_lt {j n t : ℕ} (h : t < n) : bit (j % 2 ^ n) t = bit j t := by simp [bit, Nat.testBit_mod_two_pow, h]
theorem bit_above {j n : ℕ} (h : j < 2 ^ n) : bit j n = 0 := by simp [bit, Nat.testBit_lt_two_pow h]
theorem bit_top {j n : ℕ} (h : j < 2 ^ n) : bit (2 ^ n + j) n = 1 := by
  simp [bit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
theorem leaf_mod (n j : ℕ) : leaf n (j % 2 ^ (n + 1)) = leaf n j := funext fun t => bit_mod_of_lt t.2
theorem init_leaf (n j : ℕ) : Fin.init (leaf (n + 1) j) = leaf n j := rfl
theorem last_leaf (n j : ℕ) : leaf n j (Fin.last _) = bit j n := rfl
theorem leaf_eq {n j k : ℕ} : leaf n j = leaf n k ↔ j % 2 ^ (n + 1) = k % 2 ^ (n + 1) :=
  ⟨fun h => leaf_injective (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) (by rwa [leaf_mod, leaf_mod]),
    fun h => by rw [← leaf_mod, h, leaf_mod]⟩

section Trees
variable {Z H : Type} {V : Z → Type} (g : (z : Z) → V z) (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H))
/-- The child j of the node x. -/
def child (n j : ℕ) (x : Bits H) : Bits H := val g (T n (leaf n j) x) + bit j (n + 1) • x
theorem grow_zero (a δ : Bits H) (j) : val g (growTree T a δ 0) (leaf 0 j) = a + bit j 0 • δ := rfl
theorem grow_succ (a δ : Bits H) (n j) :
    val g (growTree T a δ (n + 1)) (leaf _ j) = child g T n j (val g (growTree T a δ n) (leaf n j)) := by
  simp [growTree, split, child, init_leaf, last_leaf]
theorem reveal_node (a δ : Bits H) (n j) : (val g (revealTree T a δ n (leaf n j))).2 = val g (growTree T a δ n) (leaf n j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow_succ, ← ih]; simp [revealTree, child, init_leaf, last_leaf]
theorem reveal_zero (a δ : Bits H) (j) : List.ofFn (val g (revealTree T a δ 0 (leaf 0 j))).1 = [a + (bit j 0 + 1) • δ] := rfl
theorem reveal_succ (a δ : Bits H) (n j) : List.ofFn (val g (revealTree T a δ (n + 1) (leaf _ j))).1 =
    List.ofFn (val g (revealTree T a δ n (leaf n j))).1 ++
      [child g T n j (val g (growTree T a δ n) (leaf n j)) + val g (growTree T a δ n) (leaf n j)] := by
  rw [List.ofFn_succ', ← reveal_node]
  simp [revealTree, child, init_leaf, last_leaf, add_smul, add_assoc]
theorem regrow_zero (h : ℕ) (o : ℕ → Bits H) {j} (c : j % 2 ≠ h % 2) : val g (regrowTree T 0 (leaf 0 h) fun t => o t) (leaf 0 j) = o 0 := by
  simp [regrowTree, leaf_eq, c]
theorem regrow_succ (n h : ℕ) (o : ℕ → Bits H) {j} (c : j % 2 ^ (n + 2) ≠ h % 2 ^ (n + 2)) :
    val g (regrowTree T (n + 1) (leaf _ h) fun t => o t) (leaf _ j) = if j % 2 ^ (n + 1) = h % 2 ^ (n + 1) then o (n + 1) else
      child g T n j (val g (regrowTree T n (leaf n h) fun t => o t) (leaf n j)) := by
  simp only [regrowTree, split, val_bind, val_pure, val_all, init_leaf, leaf_eq, if_neg c, last_leaf, Option.some.injEq]
  split
  · rfl
  · rfl
end Trees
theorem xor_top {n y : ℕ} (hy : y < 2 ^ n) : y ^^^ 2 ^ n = y + 2 ^ n := Nat.eq_of_testBit_eq fun t => by
  rw [Nat.add_comm, ← Nat.mul_one (2 ^ n), Nat.testBit_two_pow_mul_add _ hy, Nat.mul_one, Nat.testBit_xor, Nat.testBit_two_pow]
  split
  · simp [show n ≠ t by omega]
  · rw [Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by omega) (by omega))), ← Nat.pow_zero 2, Nat.testBit_two_pow]
    simp; omega
/-- The sibling of the path to h. -/
theorem sibling {n h j : ℕ} (l : j < 2 ^ (n + 1)) :
    j = (h % 2 ^ (n + 1)) ^^^ 2 ^ n ↔ j % 2 ^ n = h % 2 ^ n ∧ j ≠ h % 2 ^ (n + 1) := by
  have p : 0 < 2 ^ n := by positivity
  have k := Nat.mod_lt h (show 0 < 2 ^ (n + 1) by positivity)
  rw [← Nat.mod_mod_of_dvd h (pow_dvd_pow 2 (Nat.le_succ n))]
  generalize h % 2 ^ (n + 1) = x at *
  have e : x ^^^ 2 ^ n = if x < 2 ^ n then x + 2 ^ n else x - 2 ^ n := by
    split
    · exact xor_top ‹_›
    · have := xor_top (show x - 2 ^ n < 2 ^ n by omega)
      rw [show x - 2 ^ n + 2 ^ n = x by omega] at this
      conv_lhs => rw [← this, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have m : ∀ y < 2 ^ (n + 1), y % 2 ^ n = if y < 2 ^ n then y else y - 2 ^ n := fun y hy => by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e, m j l, m x k]; split_ifs <;> omega

/-! ## Sums by the bits of an index -/
variable {M : Type} [AddCommGroup M] [Module F2 M]
omit [Module F2 M] in
theorem sum_batches (f : ℕ → M) (B : ℕ) : ∑ j ∈ range (64 * B), f j = ∑ b ∈ range B, ∑ i ∈ range 64, f (64 * b + i) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ B]
theorem sum_by_place (f : ℕ → M) (B : ℕ) {t} (h : t < 6) :
    ∑ i ∈ range 64, bit i t • ∑ b ∈ range B, f (64 * b + i) = ∑ j ∈ range (64 * B), bit j t • f j := by
  rw [sum_batches, sum_comm]
  refine sum_congr rfl fun i hi => smul_sum.trans (sum_congr rfl fun b _ => ?_)
  rw [bit, bit, show 64 = 2 ^ 6 from rfl, Nat.testBit_two_pow_mul_add _ (mem_range.1 hi), if_pos h]
theorem sum_by_batch (f : ℕ → M) (B : ℕ) {t} (h : 6 ≤ t) :
    ∑ b ∈ range B, bit b (t - 6) • ∑ i ∈ range 64, f (64 * b + i) = ∑ j ∈ range (64 * B), bit j t • f j := by
  rw [sum_batches]
  refine sum_congr rfl fun b _ => smul_sum.trans (sum_congr rfl fun i hi => ?_)
  rw [bit, bit, show 64 = 2 ^ 6 from rfl, Nat.testBit_two_pow_mul_add _ (mem_range.1 hi), if_neg (show ¬ t < 6 by omega)]
/-- The hidden term cancels. -/
theorem row_but {n h : ℕ} (f : ℕ → M) (g : Idx n → M) (e : ∀ j < 2 ^ (n + 1), j ≠ h → f j = g (leaf n j)) (t : Fin (n + 1)) :
    ∑ j ∈ range (2 ^ (n + 1)), bit j t • f j + bit h t • ∑ j ∈ range (2 ^ (n + 1)), f j = ∑ x with x t ≠ leaf n h t, g x := by
  rw [sum_filter, sum_leaf, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  show _ = if bit j t ≠ bit h t then _ else _
  by_cases c : j = h
  · simp [c, add_self]
  · rw [e j (mem_range.1 hj) c]
    rcases two_bits (bit j t) with a | a <;> rcases two_bits (bit h t) with b | b <;> simp [a, b, add_self]
theorem row_all {n : ℕ} (f : ℕ → M) (g : Idx n → M) (e : ∀ j < 2 ^ (n + 1), f j = g (leaf n j)) (t : Fin (n + 1)) :
    ∑ j ∈ range (2 ^ (n + 1)), bit j t • f j = ∑ x with x t ≠ 0, g x := by
  simpa [leaf, bit] using row_but (h := 0) f g (fun j hj _ => e j hj) t
end VrfRefine.Vole
