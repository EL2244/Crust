import Vrf.Ring.Statement.Order
import Vrf.Ring.Proof.StuckTree
/-! # The number of seeds in an opening, by the ancestors of the hidden leaves -/
noncomputable section
namespace Vrf.Ring.Order
open Classical Vrf.Vole Finset Code
section Trees
variable {P ι : Type} (hid : ι → Prop)
/-- The inner nodes above a hidden leaf. -/
def busy : Tr P ι → List P
  | .leaf _ => [] | .node p l r => if ∀ x ∈ (Tr.node p l r).leaves, ¬ hid x then [] else p :: busy l ++ busy r
theorem count_busy (t : Tr P ι) : t.count hid + hiddenIn hid t = 1 + (busy hid t).length := by
  induction t with
  | leaf x => by_cases e : hid x <;> simp [Tr.count, hiddenIn, Tr.leaves, busy, e]
  | node p l r a b =>
    have k : hiddenIn hid (.node p l r) = hiddenIn hid l + hiddenIn hid r := by simp [hiddenIn, Tr.leaves]
    rw [Tr.count, busy]
    split
    · rename_i f
      have : hiddenIn hid (.node p l r) = 0 := by simpa [hiddenIn] using f
      simp [this]
    · simp only [List.cons_append, List.length_cons, List.length_append]; omega
theorem busy_sublist (t : Tr P ι) : (busy hid t).Sublist t.nodes := by
  induction t with
  | leaf x => exact .slnil
  | node p l r a b => rw [busy]; split; exacts [List.nil_sublist _, (a.append b).cons_cons p]
end Trees
variable {τ : ℕ} [NeZero τ] {n : Fin τ → ℕ}
theorem mem_busy (hid : Leaf n → Prop) {p q : ℕ} (hp : 0 < p) (h : p < 2 * size n) (m : q ∈ busy hid (heap n p)) :
    0 < q ∧ ∃ x k, hid x ∧ spot x / 2 ^ (k + 1) = q := by
  fun_induction heap n p with
  | case1 p c a b =>
    rw [busy] at m
    split at m
    · cases m
    rename_i f
    simp only [List.cons_append, List.mem_cons, List.mem_append] at m
    rcases m with rfl | m | m
    · push Not at f
      obtain ⟨x, l, e⟩ := f
      obtain ⟨_ | k, u⟩ := (mem_leaves hp h x).1 (by rwa [heap, if_pos c])
      · have := mem_Ico.1 (spot_mem x); simp at u; omega
      · exact ⟨hp, x, k, e, u⟩
    exacts [a (by omega) (by omega) m, b (by omega) (by omega) m]
  | case2 => cases m
variable (f : (i : Fin τ) → Idx (n i))
/-- The seeds, with one for each hidden leaf, are one more than the ancestors. -/
theorem count_le_levels (h : ∀ i, spot ⟨i, f i⟩ < 2 ^ 16) :
    (heap n 2).count (fun x => x.2 = f x.1) + (heap n 3).count (fun x => x.2 = f x.1) + τ ≤
      1 + ∑ k ∈ range 15, #((univ.image fun i => spot ⟨i, f i⟩ / 2 ^ (k + 1)).erase 0) := by
  have l := one_lt_size (n := n)
  have all (x : Leaf n) : x ∈ (heap n 1).leaves :=
    (mem_leaves one_pos (by omega) x).2 (under_one (by have := mem_Ico.1 (spot_mem x); omega))
  have c := count_busy (fun x : Leaf n => x.2 = f x.1) (heap n 1)
  have k : τ ≤ hiddenIn (fun x : Leaf n => x.2 = f x.1) (heap n 1) := by
    refine le_trans ?_ ((List.toFinset_card_le _).trans (List.length_map Sigma.fst).le)
    refine (Fintype.card_fin τ).ge.trans (card_le_card fun i _ => ?_)
    simpa using all _
  have b : (busy (fun x : Leaf n => x.2 = f x.1) (heap n 1)).length ≤
      ∑ k ∈ range 15, #((univ.image fun i => spot ⟨i, f i⟩ / 2 ^ (k + 1)).erase 0) := by
    rw [← List.toFinset_card_of_nodup ((busy_sublist _ _).nodup (nodup_heap one_pos (by omega)).2)]
    refine (card_le_card fun q m => ?_).trans card_biUnion_le
    obtain ⟨z, ⟨i, j⟩, k, e, rfl⟩ := mem_busy _ one_pos (by omega) (List.mem_toFinset.1 m)
    obtain rfl : j = f i := e
    refine mem_biUnion.2 ⟨k, mem_range.2 ?_, mem_erase.2 ⟨z.ne', mem_image_of_mem _ (mem_univ i)⟩⟩
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (((Nat.div_pos_iff.1 z).2).trans_lt (h i))
    omega
  have z := all ⟨0, f 0⟩
  rw [heap_one] at c k b z
  rw [Tr.count, if_neg fun u => u _ z rfl] at c
  omega
/-- A bound on the ancestors k + 1 levels up, if the leaves stand in at most a of the B windows of width 2^w from lo · 2^w on. -/
def level (τ w lo B a k : ℕ) : ℕ :=
  min (if k + 1 < w then τ else a) (((lo + B) * 2 ^ w - 1) / 2 ^ (k + 1) + 1 - max (lo * 2 ^ w / 2 ^ (k + 1)) 1)
omit [NeZero τ] in
theorem card_level {s : Fin τ → ℕ} {w lo B a : ℕ} (h : ∀ i, lo * 2 ^ w ≤ s i ∧ s i < (lo + B) * 2 ^ w)
    (few : #(univ.image fun i => s i / 2 ^ w) ≤ a) (k : ℕ) : #((univ.image fun i => s i / 2 ^ (k + 1)).erase 0) ≤ level τ w lo B a k := by
  refine le_min (card_erase_le.trans ?_) ((card_le_card fun q m => ?_).trans (Nat.card_Icc ..).le)
  · split
    · exact card_image_le.trans (by simp)
    · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (show w ≤ k + 1 by omega)
      refine le_trans (le_of_eq ?_) ((card_image_le (f := (· / 2 ^ d))).trans few)
      simp only [image_image, e, pow_add, ← Nat.div_div_eq_div_mul]; rfl
  · obtain ⟨z, m⟩ := mem_erase.1 m
    obtain ⟨i, -, rfl⟩ := mem_image.1 m
    exact mem_Icc.2 ⟨max_le (Nat.div_le_div_right (h i).1) (Nat.pos_of_ne_zero z), Nat.div_le_div_right (Nat.le_sub_one_of_lt (h i).2)⟩

/-- The number of ways to put m more things into B boxes, of which u are in use, and to use at most a boxes in all. -/
def ways (B a : ℕ) : ℕ → ℕ → ℕ
  | 0, u => if u ≤ a then 1 else 0
  | m + 1, u => u * ways B a m u + (B - u) * ways B a m (u + 1)
theorem card_ways {β : Type} [Fintype β] [DecidableEq β] (a m : ℕ) (s : Finset β) :
    #{g : Fin m → β | #(s ∪ univ.image g) ≤ a} = ways (Fintype.card β) a m #s := by
  induction m generalizing s with
  | zero => rw [ways]; split <;> simp [*]
  | succ m ih =>
    have e (x : β) (g : Fin m → β) : s ∪ univ.image (Fin.consEquiv (fun _ => β) (x, g)) = insert x s ∪ univ.image g := by
      ext y; simp [Fin.consEquiv, Fin.exists_fin_succ, eq_comm, or_left_comm]
    rw [card_filter, ← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
    simp only [e, ← card_filter, ih]
    rw [← sum_add_sum_compl s, sum_congr (s₁ := s) (g := fun _ => ways _ a m #s) rfl fun x h => by rw [insert_eq_of_mem h],
      sum_congr (s₁ := sᶜ) (g := fun _ => ways _ a m (#s + 1)) rfl fun x h => by rw [card_insert_of_notMem (mem_compl.1 h)]]
    simp [ways, card_compl]
end Vrf.Ring.Order
