import Vrf.Math.GF
import Vrf.Vole.Statement.Trees
/-! # The seed tree of the C and Rust code

Node p has the children 2p and 2p + 1, and the halves hang from 2 and 3. Leaf j of group i stands at 22,528 + 11 j + i. -/
noncomputable section
namespace Vrf.Ring.Code
open Classical Vrf.Vole Vrf.Math

abbrev Leaf := Σ _ : Fin 11, Idx 10
/-- An index as a number, the first turn lowest, and back. -/
def num (j : Idx 10) : ℕ := Nat.ofBits fun t => decide (j t = 1)
def idx (n : ℕ) : Idx 10 := fun t => bit n t
def spotOf (x : Leaf) : ℕ := 22528 + 11 * num x.2 + x.1
def leafAt (p : ℕ) : Leaf := ⟨Fin.ofNat 11 p, idx (p / 11)⟩
def heap (p : ℕ) : Tr ℕ Leaf := if 0 < p ∧ p < 22528 then .node p (heap (2 * p)) (heap (2 * p + 1)) else .leaf (leafAt p)
termination_by 22528 - p
/-- The places of the seeds that open a tree, from left to right. -/
def spots (hid : Leaf → Prop) : Tr ℕ Leaf → List ℕ
  | .leaf x => if hid x then [] else [spotOf x]
  | .node p l r => if ∀ x ∈ (Tr.node p l r).leaves, ¬ hid x then [p] else spots hid l ++ spots hid r

theorem num_lt (j : Idx 10) : num j < 2048 := Nat.ofBits_lt_two_pow _
theorem idx_num (j : Idx 10) : idx (num j) = j := by
  funext t; simp only [idx, num, bit, Nat.testBit_ofBits_lt _ _ t.2]
  generalize j t = c; revert c; decide
theorem num_idx (n : ℕ) : num (idx n) = n % 2 ^ 11 := Nat.eq_of_testBit_eq fun i => by
  rw [num, Nat.testBit_ofBits, Nat.testBit_mod_two_pow]; split
  · rename_i h; by_cases e : n.testBit i <;> simp [idx, bit, e, h]
  · rename_i h; simp [h]
theorem idx_mod (n : ℕ) : idx (n % 2 ^ 11) = idx n := by rw [← num_idx, idx_num]
theorem leafAt_spotOf (x : Leaf) : leafAt (spotOf x) = x := by
  obtain ⟨i, j⟩ := x; have := i.2; have := num_lt j
  have a : Fin.ofNat 11 (spotOf ⟨i, j⟩) = i := Fin.ext (by simp only [Fin.val_ofNat, spotOf]; omega)
  have b : spotOf ⟨i, j⟩ / 11 % 2 ^ 11 = num j := by simp only [spotOf]; omega
  rw [leafAt, a, ← idx_mod, b, idx_num]
theorem spotOf_leafAt {p : ℕ} (h : 22528 ≤ p) (h' : p < 45056) : spotOf (leafAt p) = p := by
  simp only [leafAt, spotOf, Fin.val_ofNat, num_idx]; omega
/-- q lies below p, or is p. -/
def Under (p q : ℕ) : Prop := ∃ k, q / 2 ^ k = p
theorem Under.le {p q : ℕ} (h : Under p q) : p ≤ q := by obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self ..
theorem Under.split {p q : ℕ} (h : Under p q) : q = p ∨ Under (2 * p) q ∨ Under (2 * p + 1) q := by
  obtain ⟨_ | k, rfl⟩ := h
  · simp
  · right; rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ k) with e | e
    · exact .inl ⟨k, by omega⟩
    · exact .inr ⟨k, by omega⟩
theorem Under.up {p q c : ℕ} (h : Under c q) (e : c / 2 = p) : Under p q := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]⟩
theorem Under.apart {p q : ℕ} (hp : 0 < p) (a : Under (2 * p) q) (b : Under (2 * p + 1) q) : False := by
  obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b
  rcases Nat.lt_trichotomy k l with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, a] at b; have := Nat.div_le_self (2 * p) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, b, pow_succ', ← Nat.div_div_eq_div_mul] at a
    have := Nat.div_le_self ((2 * p + 1) / 2) (2 ^ d); omega
theorem mem_leaves {p : ℕ} (hp : 0 < p) (h : p < 45056) (x : Leaf) : x ∈ (heap p).leaves ↔ Under p (spotOf x) := by
  have hx : 22528 ≤ spotOf x ∧ spotOf x < 45056 := by have := num_lt x.2; have := x.1.2; unfold spotOf; omega
  fun_induction heap p with
  | case1 p c a b =>
    have a := a (by omega) (by omega); have b := b (by omega) (by omega)
    exact List.mem_append.trans ((or_congr a b).trans
      ⟨fun h => h.elim (·.up (by omega)) (·.up (by omega)), fun h => h.split.resolve_left (by omega)⟩)
  | case2 p c =>
    rw [Tr.leaves, List.mem_singleton]
    refine ⟨fun e => ⟨0, by rw [e, spotOf_leafAt (by omega) h]; simp⟩, fun u => ?_⟩
    rcases u.split with e | u | u
    · rw [← e, leafAt_spotOf]
    all_goals have := u.le; omega
theorem mem_nodes {p q : ℕ} (h : q ∈ (heap p).nodes) : Under p q := by
  fun_induction heap p with
  | case1 p c a b =>
    simp only [Tr.nodes, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    exacts [⟨0, by simp⟩, (a h).up (by omega), (b h).up (by omega)]
  | case2 => cases h
theorem nodup_heap {p : ℕ} (hp : 0 < p) (h : p < 45056) : (heap p).leaves.Nodup ∧ (heap p).nodes.Nodup := by
  fun_induction heap p with
  | case1 p c a b =>
    have a := a (by omega) (by omega); have b := b (by omega) (by omega)
    refine ⟨List.Nodup.append a.1 b.1 fun x u v => Under.apart hp ((mem_leaves (by omega) (by omega) x).1 u)
      ((mem_leaves (by omega) (by omega) x).1 v), List.nodup_cons.2 ⟨fun m => ?_, List.Nodup.append a.2 b.2 fun x u v =>
      Under.apart hp (mem_nodes u) (mem_nodes v)⟩⟩
    rcases List.mem_append.1 m with m | m <;> have := (mem_nodes m).le <;> omega
  | case2 => simp [Tr.leaves, Tr.nodes]
theorem under_one {q : ℕ} (h : q ≠ 0) : Under 1 q := ⟨q.log2,
  Nat.div_eq_of_lt_le (by simpa using Nat.log2_self_le h) (by simpa [pow_succ'] using Nat.lt_log2_self)⟩
theorem heap_node {p l r : ℕ} (h : 0 < p ∧ p < 22528) (hl : l = 2 * p) (hr : r = 2 * p + 1) :
    heap p = .node p (heap l) (heap r) := by rw [hl, hr, heap, if_pos h]
theorem spotOf_bounds (x : Leaf) : 22528 ≤ spotOf x ∧ spotOf x < 45056 := by
  have := num_lt x.2; have := x.1.2; unfold spotOf; omega
theorem formed_of {p : ℕ} {l r : Tr ℕ Leaf} (h : (Tr.node p l r).leaves.Nodup ∧ (Tr.node p l r).nodes.Nodup)
    (m : ∀ x, x ∈ (Tr.node p l r).leaves) : Tr.Formed (l, r) := ⟨h.1, m, (List.nodup_cons.1 h.2).2⟩
theorem heap_one : heap 1 = .node 1 (heap 2) (heap 3) := heap_node (by omega) rfl rfl
theorem formed : Tr.Formed (heap 2, heap 3) := formed_of (heap_one ▸ nodup_heap one_pos (by omega)) fun x =>
  heap_one ▸ (mem_leaves one_pos (by omega) x).2 (under_one (by have := spotOf_bounds x; omega))
end Vrf.Ring.Code
