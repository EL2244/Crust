import Reads
/- The rest of Theorem 11(b): the selected leaf's certificates are accepted, and writing the cells in order visits every leaf. -/
namespace SwitchTreeCores
theorem lo_g : ∀ t, Lo t (g t)
  | .leaf => .leaf
  | .node false l _ => .left (lo_g l)
  | .node true _ r => .right (lo_g r)
theorem up_g : ∀ t, Up t (g t)
  | .leaf => .leaf
  | .node false l _ => .left (up_g l)
  | .node true _ r => .right (up_g r)
/-- The cells in the order of writing: each root between its left and right subtrees. -/
def cells : Tr → List Bool | .leaf => [] | .node s l r => cells l ++ s :: cells r
theorem size_pos (t : Tr) : 0 < size t := Nat.lt_of_le_of_lt (Nat.zero_le _) (g_lt t)
theorem cells_length : ∀ t, (cells t).length + 1 = size t
  | .leaf => rfl
  | .node _ l r => by
    have := cells_length l; have := cells_length r
    simp only [cells, size, List.length_append, List.length_cons]; omega
/-- If exactly the first i cells are present, the table selects leaf i. -/
theorem order : ∀ (t : Tr) (i : Nat), i < size t → (∀ k (h : k < (cells t).length), (cells t)[k] = decide (k < i)) → g t = i
  | .leaf, i, hi, _ => by simp only [size] at hi; simp only [g]; omega
  | .node s l r, i, hi, h => by
    have el := cells_length l; have er := cells_length r
    have hs : s = decide ((cells l).length < i) := by
      have := h (cells l).length (by simp [cells])
      simpa [cells] using this
    have hl : ∀ k (hk : k < (cells l).length), (cells l)[k] = decide (k < i) := fun k hk => by
      have := h k (by simp only [cells, List.length_append]; omega)
      simpa [cells, List.getElem_append_left hk] using this
    have hr : ∀ k (hk : k < (cells r).length), (cells r)[k] = decide (k < i - size l) := fun k hk => by
      have := h ((cells l).length + 1 + k) (by simp only [cells, List.length_append, List.length_cons]; omega)
      simp only [cells] at this
      rw [List.getElem_append_right (by omega)] at this
      simp only [show (cells l).length + 1 + k - (cells l).length = k + 1 by omega, List.getElem_cons_succ] at this
      rw [this]; congr 1; apply propext; omega
    by_cases c : (cells l).length < i
    · have : s = true := by simpa [c] using hs
      subst this
      simp only [size] at hi
      have := order r (i - size l) (by omega) hr
      simp only [g]; omega
    · have : s = false := by simpa [c] using hs
      subst this
      exact order l i (by omega) hl
/-- The tree of shape (a, b) on the table of the first i cells. -/
def fill : Nat → Nat → Nat → Tr
  | 0, _, _ => .leaf
  | _+1, 0, _ => .leaf
  | a+1, b+1, i => .node (decide (ch (a+1+b) (a+1) ≤ i)) (fill (a+1) b i) (fill a (b+1) (i - ch (a+1+b) (a+1)))
theorem fill_sh : ∀ a b i, Sh a b (fill a b i)
  | 0, _, _ => by rw [fill]; exact .a0
  | _+1, 0, _ => by rw [fill]; exact .b0
  | a+1, b+1, i => by rw [fill]; exact .nd (fill_sh (a+1) b i) (fill_sh a (b+1) _)
theorem fill_cells : ∀ a b i k (h : k < (cells (fill a b i)).length), (cells (fill a b i))[k] = decide (k < i)
  | 0, _, _, k, h => by simp [fill, cells] at h
  | _+1, 0, _, k, h => by simp [fill, cells] at h
  | a+1, b+1, i, k, h => by
    have e := cells_length (fill (a+1) b i)
    rw [(pascal (fill_sh (a+1) b i)).1] at e
    simp only [fill, cells] at h ⊢
    by_cases c : k < (cells (fill (a+1) b i)).length
    · rw [List.getElem_append_left c]; exact fill_cells (a+1) b i k c
    · rw [List.getElem_append_right (by omega)]
      by_cases c2 : k = (cells (fill (a+1) b i)).length
      · simp only [c2, Nat.sub_self, List.getElem_cons_zero]; congr 1; apply propext; omega
      · obtain ⟨j, hj⟩ : ∃ j, k - (cells (fill (a+1) b i)).length = j + 1 := ⟨k - (cells (fill (a+1) b i)).length - 1, by omega⟩
        simp only [hj, List.getElem_cons_succ]
        rw [fill_cells a (b+1) _ j]; congr 1; apply propext; omega
/-- Each of the C(a+b,a) counts is certified from both sides on the table of its first cells. -/
theorem attained (a b i : Nat) (hi : i < ch (a+b) a) : Sh a b (fill a b i) ∧
    (∀ k (h : k < (cells (fill a b i)).length), (cells (fill a b i))[k] = decide (k < i)) ∧ Lo (fill a b i) i ∧ Up (fill a b i) i := by
  have e := order (fill a b i) i (by rw [(pascal (fill_sh a b i)).1]; exact hi) (fill_cells a b i)
  exact ⟨fill_sh a b i, fill_cells a b i, by have := lo_g (fill a b i); rwa [e] at this, by have := up_g (fill a b i); rwa [e] at this⟩
/-- The table on the page: two cells a side, six counts, and the search starts at cell 3. -/
theorem six : ch (2+2) 2 = 6 ∧ cells (fill 2 2 2) = [true, true, false, false, false] ∧ g (fill 2 2 2) = 2 ∧
    g (.node true (fill 2 1 0) (fill 1 2 0)) = 3 := by
  simp [fill, ch, cells, g, size]
/-- One false receipt more than are withheld creates value. -/
theorem trim_tight : nf [(5, true)] + nf [(5, true)] = [(5, true)].length + 1 ∧ tru [(5, true)] + tru [(5, true)] < tot [(5, true)] := by decide
/-- Steps of exactly D from the first cell on: excess is attained. -/
def climb (D : Nat) : Chan D := ⟨fun x => x * D, fun _ => True, 0, fun x _ => by simp [Nat.add_mul], fun _ _ => trivial⟩
theorem excess_tight (D j : Nat) : Win (climb D) 0 j ∧ (climb D).val j = (climb D).val (climb D).js + (j - (climb D).js) * D :=
  ⟨⟨Nat.le_refl _, fun _ _ _ => trivial⟩, by simp [climb]⟩
#print axioms attained
#print axioms order
#print axioms lo_g
#print axioms up_g
#print axioms six
#print axioms trim_tight
#print axioms excess_tight
end SwitchTreeCores
