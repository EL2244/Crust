import Mathlib

/-! # A trie of constant depth in arrays

The array `L j` gives the child of a node of depth `j` for each digit, or 0 if there is none. A node is named by the time at
which it was made. -/

namespace Complexity.WordRAM.Trie

variable (P τ d : ℕ) (L L' : ℕ → ℕ → ℕ) (a : ℕ)

/-- The node for the `j` lowest digits of `a` in base `P`. -/
def node : ℕ → ℕ
  | 0 => 1
  | j + 1 => L j (a / P ^ j % P + P * node j)

/-- That node after `a` has been inserted at the time `τ`. -/
def fresh (j : ℕ) : ℕ := if node P L a j = 0 then τ else node P L a j

structure Valid : Prop where
  pos : 0 < P
  two : 2 ≤ τ
  lt : ∀ j < d, ∀ k, L j k < τ
  inj : ∀ j < d, ∀ k k', L j k ≠ 0 → L j k = L j k' → k = k'
  row : ∀ j < d, ∀ k, L j k ≠ 0 → k / P ≠ 0 ∧ k / P < τ

/-- `L'` arises from `L` by inserting `a`. -/
def Inserted : Prop :=
  ∀ j < d, ∀ k, L' j k = if k = a / P ^ j % P + P * fresh P τ L a j then fresh P τ L a (j + 1) else L j k

variable {P τ d L L' a} {b j : ℕ}

theorem place_div (pos : 0 < P) (u n : ℕ) : (u % P + P * n) / P = n := by
  rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.zero_add]

theorem place_inj (pos : 0 < P) {u v m n : ℕ} : u % P + P * m = v % P + P * n ↔ u % P = v % P ∧ m = n := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain rfl : m = n := by rw [← place_div pos u m, h, place_div pos]
  omega

theorem prefix_succ (pos : 0 < P) : b % P ^ (j + 1) = a % P ^ (j + 1) ↔ b % P ^ j = a % P ^ j ∧ b / P ^ j % P = a / P ^ j % P := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, place_inj (Nat.pow_pos pos)]

theorem node_congr (pos : 0 < P) (eq : b % P ^ j = a % P ^ j) : node P L b j = node P L a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [prefix_succ pos] at eq; rw [node, node, ih eq.1, eq.2]

namespace Valid

variable (h : Valid P τ d L)
include h

theorem node_lt (le : j ≤ d) : node P L a j < τ := by
  cases j
  exacts [h.two, h.lt _ le _]

theorem fresh_le (le : j ≤ d) : fresh P τ L a j ≠ 0 ∧ fresh P τ L a j ≤ τ := by
  have := h.node_lt (a := a) le
  unfold fresh
  split_ifs <;> omega

theorem node_inj (le : j ≤ d) (ne : node P L b j ≠ 0) (eq : node P L b j = node P L a j) : b % P ^ j = a % P ^ j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have same := (place_inj h.pos).1 (h.inj j le _ _ ne eq)
    have parent := (h.row j le _ ne).1
    rw [place_div h.pos] at parent
    exact (prefix_succ h.pos).2 ⟨ih (by omega) parent same.2, same.1⟩

theorem node_ne_fresh (le : j ≤ d) (ne : b % P ^ j ≠ a % P ^ j) : node P L b j ≠ fresh P τ L a j := by
  unfold fresh
  split_ifs with zero
  · exact (h.node_lt le).ne
  · exact fun eq => ne (h.node_inj le (eq ▸ zero) eq)

theorem node_inserted (ins : Inserted P τ d L L' a) (le : j ≤ d) :
    node P L' b j = if b % P ^ j = a % P ^ j then fresh P τ L a j else node P L b j := by
  induction j with
  | zero => simp [node, fresh]
  | succ j ih =>
    rw [node, ins j le, ih (by omega)]
    simp only [prefix_succ h.pos, place_inj h.pos]
    by_cases same : b % P ^ j = a % P ^ j
    · simp only [same, ite_true, and_true, true_and]
      refine if_congr .rfl rfl ?_
      rw [node, node_congr h.pos same, fresh]
      split_ifs with zero
      · have new := h.row j le (b / P ^ j % P + P * τ)
        have old := h.row j le (b / P ^ j % P + P * node P L a j)
        rw [place_div h.pos] at new old
        omega
      · rfl
    · simp only [same, ite_false, false_and, h.node_ne_fresh (Nat.le_of_succ_le le) same, and_false, node]

theorem inserted (ins : Inserted P τ d L L' a) : Valid P (τ + 1) d L' := by
  have other {j k : ℕ} (lt : j < d) (eq : fresh P τ L a (j + 1) = L j k) : k = a / P ^ j % P + P * fresh P τ L a j := by
    rw [fresh] at eq
    split_ifs at eq with zero
    · exact absurd eq (h.lt j lt k).ne'
    · have parent := (h.row j lt _ zero).1
      rw [place_div h.pos] at parent
      rw [fresh, ite_eq_right parent, h.inj j lt _ _ zero eq]
  refine ⟨h.pos, h.two.trans τ.le_succ, fun j lt k => ?_, fun j lt k k' => ?_, fun j lt k => ?_⟩ <;> simp only [ins j lt]
  · have := h.lt j lt k
    have := h.fresh_le (a := a) (j := j + 1) lt
    split_ifs <;> omega
  · split_ifs with eq eq' eq'
    · exact fun _ _ => eq.trans eq'.symm
    · exact fun _ e => absurd (other lt e) eq'
    · exact fun _ e => absurd (other lt e.symm) eq
    · exact h.inj j lt k k'
  · split_ifs with eq
    · have := h.fresh_le (a := a) lt.le
      rw [eq, place_div h.pos]
      omega
    · exact fun ne => (h.row j lt k ne).imp_right Nat.lt_succ_of_lt

end Valid

end Complexity.WordRAM.Trie
