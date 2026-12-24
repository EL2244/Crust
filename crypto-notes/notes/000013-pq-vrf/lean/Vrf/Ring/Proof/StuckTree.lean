import Vrf.Ring.Statement.Heap
/-! # Challenges whose hidden leaves all lie under node 3, or all under node 4 -/
noncomputable section
namespace Vrf.Ring.Code
open Classical Vrf.Vole Finset
section Trees
variable {P ι : Type} (hid : ι → Prop)
def height : Tr P ι → ℕ | .leaf _ => 0 | .node _ l r => max (height l) (height r) + 1
def hiddenIn (t : Tr P ι) : ℕ := (t.leaves.filter (decide <| hid ·)).length
theorem count_free {t : Tr P ι} (h : ∀ x ∈ t.leaves, ¬ hid x) : t.count hid = 1 := by
  cases t with
  | leaf x => exact if_neg (h x (.head _))
  | node p l r => exact if_pos h
/-- Level ℓ holds at most min(2^ℓ, k) ancestors of k hidden leaves. -/
theorem count_le (t : Tr P ι) (d : ℕ) (h : height t ≤ d) :
    t.count hid + hiddenIn hid t ≤ 1 + ∑ l ∈ range d, min (2 ^ l) (hiddenIn hid t) := by
  induction t generalizing d with
  | leaf x => by_cases e : hid x <;> simp [Tr.count, hiddenIn, Tr.leaves, e]
  | node p l r a b =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left ..).trans h)
    have k : hiddenIn hid (.node p l r) = hiddenIn hid l + hiddenIn hid r := by simp [hiddenIn, Tr.leaves]
    rw [Tr.count]
    split
    · rename_i f
      have : hiddenIn hid (.node p l r) = 0 := by simpa [hiddenIn] using f
      omega
    · rename_i f
      have : 0 < hiddenIn hid (.node p l r) := by
        push Not at f
        obtain ⟨x, m, e⟩ := f
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨m, decide_eq_true e⟩)
      have a := a d (by simp only [height] at h; omega)
      have b := b d (by simp only [height] at h; omega)
      have s : ∑ i ∈ range d, min (2 ^ i) (hiddenIn hid l) + ∑ i ∈ range d, min (2 ^ i) (hiddenIn hid r) ≤
          ∑ i ∈ range d, min (2 ^ (i + 1)) (hiddenIn hid (.node p l r)) := by
        rw [← sum_add_distrib]; exact sum_le_sum fun i _ => by rw [pow_succ]; omega
      rw [sum_range_succ']
      simp only [pow_zero]; omega
end Trees
theorem height_heap (d p : ℕ) (h : 22528 ≤ p * 2 ^ d) : height (heap p) ≤ d := by
  induction d generalizing p with
  | zero => rw [heap, if_neg (by omega)]; rfl
  | succ d ih =>
    rw [heap]; split
    · rw [pow_succ] at h
      exact Nat.succ_le_succ (max_le (ih _ (by nlinarith)) (ih _ (by nlinarith [Nat.two_pow_pos d])))
    · exact Nat.zero_le _
variable (f : Fin 11 → Idx 10)
theorem count_heap {p : ℕ} (h0 : 3 ≤ p) (h : p < 45056) : (heap p).count (fun x => x.2 = f x.1) ≤ 104 := by
  have c := count_le (fun x : Leaf => x.2 = f x.1) (heap p) 13 (height_heap _ _ (by omega))
  have k : hiddenIn (fun x : Leaf => x.2 = f x.1) (heap p) ≤ 11 := by
    have n : (((heap p).leaves.filter fun x : Leaf => decide (x.2 = f x.1)).map (·.1)).Nodup :=
      ((nodup_heap (by omega) h).1.filter _).map_on fun ⟨i, j⟩ x ⟨i', j'⟩ y e => by
        obtain rfl : i = i' := e
        have a : j = f i := by simpa using (List.mem_filter.1 x).2
        have b : j' = f i := by simpa using (List.mem_filter.1 y).2
        rw [a, b]
    have := n.length_le_card
    rw [List.length_map, Fintype.card_fin] at this
    unfold hiddenIn; convert this
  generalize hiddenIn _ (heap p) = k' at c k
  simp only [sum_range_succ, range_zero, sum_empty] at c
  omega
theorem at_f {x : Leaf} (e : x.2 = f x.1) : (⟨x.1, f x.1⟩ : Leaf) = x := e ▸ rfl
theorem short_three (h : ∀ i, Under 3 (spotOf ⟨i, f i⟩)) :
    (heap 2).count (fun x => x.2 = f x.1) + (heap 3).count (fun x => x.2 = f x.1) ≤ 106 := by
  have := count_heap f le_rfl (by omega)
  rw [count_free _ (t := heap 2) fun x m (e : x.2 = f x.1) => Under.apart one_pos ((mem_leaves (by omega) (by omega) _).1 m) (at_f f e ▸ h x.1)]
  omega
theorem short_four (h : ∀ i, Under 4 (spotOf ⟨i, f i⟩)) :
    (heap 2).count (fun x => x.2 = f x.1) + (heap 3).count (fun x => x.2 = f x.1) ≤ 106 := by
  have := count_heap f (p := 4) (by omega) (by omega)
  have a := count_free (fun x : Leaf => x.2 = f x.1) (t := heap 3) fun x m (e : x.2 = f x.1) =>
    Under.apart one_pos (at_f f e ▸ (h x.1).up rfl) ((mem_leaves (by omega) (by omega) _).1 m)
  have b := count_free (fun x : Leaf => x.2 = f x.1) (t := heap 5) fun x m (e : x.2 = f x.1) =>
    Under.apart two_pos (at_f f e ▸ h x.1) ((mem_leaves (by omega) (by omega) _).1 m)
  rw [heap_node (p := 2) (l := 4) (r := 5) (by omega) rfl rfl, Tr.count, a, b]
  split <;> omega
def pick (x : Bool × (Fin 11 → Fin 743)) (i : Fin 11) : ℕ := (if x.1 then 931 else 187) + x.2 i
theorem num_pick (x i) : num (idx (pick x i)) = pick x i := by
  have := (x.2 i).2
  rw [num_idx, pick]; split <;> omega
theorem pick_inj : Function.Injective fun x i => idx (pick x i) := fun ⟨a, x⟩ ⟨b, y⟩ e => by
  have k : ∀ i, pick (a, x) i = pick (b, y) i := fun i => by rw [← num_pick, ← num_pick (b, y)]; exact congrArg num (congrFun e i)
  obtain rfl : a = b := by
    have := k 0; have := (x 0).2; have := (y 0).2
    cases a <;> cases b <;> simp [pick] at * <;> omega
  exact congrArg _ (funext fun i => Fin.ext (Nat.add_left_cancel (k i)))
theorem pick_ne (x) : idx (pick x 0) ≠ 0 := fun e => by
  have := num_pick x 0
  rw [e, show (0 : Idx 10) = idx 0 from funext fun t => by simp [idx, Math.bit], num_idx, pick] at this
  split at this <;> omega
theorem pick_short (x) : (heap 2).count (fun y => y.2 = idx (pick x y.1)) + (heap 3).count (fun y => y.2 = idx (pick x y.1)) ≤ 106 := by
  rcases x with ⟨_ | _, x⟩
  · exact short_three (fun i => idx (pick (false, x) i)) fun i => ⟨13, by
      have := i.2; have := (x i).2; rw [spotOf, num_pick]; simp only [pick, Bool.false_eq_true, if_false]; omega⟩
  · exact short_four (fun i => idx (pick (true, x) i)) fun i => ⟨13, by
      have := i.2; have := (x i).2; rw [spotOf, num_pick]; simp only [pick, if_true]; omega⟩
end Vrf.Ring.Code
