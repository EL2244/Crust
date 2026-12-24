import ThreeXors.IndependentFactors.Shifts.Reduction.ColorsOfNodes

/-! # Juntas and the tails of edges

A junta is determined by the assignment to its support, and the tests of the decryption circuit single out one
assignment (`Sel.Cube.prod_eq`). The valid wires form a wire system, as in Lemma 26.27: each tail of an edge is a valid
wire one level lower, with a window at least as large (`IsWire.kid`, `IsWire.kid_level`, `kid_win`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

variable {T : Setting}

namespace Sel
variable {s : Sel T} {b : Fin T.t → F2} {c : T.Vec}

theorem cube_at (s : Sel T) (c : T.Vec) : s.Cube (s.at c) := fun i e => by simp [Sel.at, e]

theorem vec_of_places {i v} (e : places s.S T.t i = some v) : s.vec b v = b i :=
  sum_eq_single_of_mem i (by simpa using e) fun _ hj ne => (ne (places_inj (mem_filter.1 hj).2 e)).elim

/-- Reading off the assignment to the support and writing it back sets the other hidden bits to 0. -/
theorem vec_at (h : #s.S ≤ T.t) (c : T.Vec) : s.vec (s.at c) = BiasedNoise.Shift.restrictTo s.S c := by
  funext v
  by_cases hv : v ∈ s.S
  · obtain ⟨i, e⟩ := exists_places h hv
    simp [vec_of_places e, Sel.at, e, Obf.restrictTo, hv]
  · rw [Obf.restrictTo, ite_eq_right hv]
    exact sum_eq_zero fun _ hi => (hv (mem_of_places (mem_filter.1 hi).2)).elim

/-- The product of the tests of the decryption circuit is 1 if `b` agrees with the hidden bits, and 0 otherwise. -/
theorem Cube.prod_eq (hb : s.Cube b) (c : T.Vec) :
    (∏ i, (places s.S T.t i).elim 1 fun v => 1 + b i + c v) = if b = s.at c then 1 else 0 := by
  split_ifs with e
  · refine prod_eq_one fun i _ => ?_
    cases h : places s.S T.t i with
    | none => rfl
    | some v => simp [e, Sel.at, h, add_assoc, CharTwo.add_self_eq_zero]
  · obtain ⟨i, ne⟩ := Function.ne_iff.1 e
    refine prod_eq_zero (mem_univ i) ?_
    cases h : places s.S T.t i with
    | none => exact (ne (by simp [Sel.at, h, hb i h])).elim
    | some v =>
      simp only [Sel.at, h, Option.elim_some] at ne ⊢
      revert ne
      generalize b i = x, c v = y
      decide +revert

end Sel

/-- The type of edges, written as a sum type. -/
def Edge.equiv (T : Setting) :
    T.Cmp ⊕ T.Ty × T.Cmp × T.Cmp ⊕ (Fin T.t → F2) ⊕ Option T.DecWire × Option T.DecWire ≃ Edge T where
  toFun := Sum.elim .first (Sum.elim (fun x => .prod x.1 x.2.1 x.2.2) (Sum.elim .vec fun x => .pair x.1 x.2))
  invFun
    | .first w => .inl w
    | .prod ty w w' => .inr (.inl (ty, w, w'))
    | .vec b => .inr (.inr (.inl b))
    | .pair w w' => .inr (.inr (.inr (w, w')))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

/-- A sum over all edges, split by the kind of edge. -/
theorem Edge.sum_eq [Fintype (Edge T)] {M : Type} [AddCommMonoid M] (f : Edge T → M) : ∑ e, f e =
    ∑ w, f (.first w) + (∑ ty, ∑ w, ∑ w', f (.prod ty w w') + (∑ b, f (.vec b) + ∑ w, ∑ w', f (.pair w w'))) := by
  simp only [← (Edge.equiv T).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem Setting.d₀_pos (T : Setting) : 0 < T.d₀ := by
  have : 33 ≤ T.R := T.p.le_R
  exact Nat.sub_pos_of_lt (by omega)

theorem tree_treeWire (i : Item T) (β : T.Path) : (treeWire i β).tree = some (i, β) := by
  unfold treeWire
  split_ifs <;> rfl

theorem level_treeWire (i : Item T) {β : T.Path} (h : β.length ≤ T.d₀) : (treeWire i β).level = T.L₀ - β.length := by
  unfold treeWire
  split_ifs with lt
  · rfl
  · rw [h.antisymm (not_lt.1 lt)]
    exact (Nat.add_sub_cancel ..).symm

/-- The possible forms of the tail of an edge. -/
theorem Wire.kid_cases {g g' : Wire T} {e z} (h : g.kid e z = some g') :
    (∃ i β c, g = .node i β ∧ g' = treeWire i (β ++ [c])) ∨
    (∃ l b, g = .leaf l ∧ l.sel.Cube b ∧ g' = .slot l b T.E .stop) ∨
    ∃ l b n w w', g = .slot l b (n + 1) w ∧ g' = .slot l b n w' := by
  unfold Wire.kid at h
  split at h
  · cases z <;> cases h
    exact .inl ⟨_, _, _, rfl, rfl⟩
  · cases h
    exact .inl ⟨_, _, _, rfl, rfl⟩
  · split_ifs at h with c
    cases h
    exact .inr (.inl ⟨_, _, rfl, c.2, rfl⟩)
  · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr (.inr ⟨_, _, _, _, _, rfl, rfl⟩)
  · cases h

namespace Ledger
variable {S : Ledger} {i : Item S.toSetting} {β : S.Path} {l : Leaf S.toSetting} {g g' : Wire S.toSetting}

theorem IsSel.mono {s n n'} (h : S.IsSel s n) (le : n ≤ n') : S.IsSel s n' := ⟨h.1.trans le, h.2⟩

theorem isSel_bit (v : S.V) : S.IsSel (.bit v) 1 := ⟨(card_singleton v).le, fun c => by simp [Sel.bit, Obf.restrictTo]⟩

/-- The junta of a leaf fits on the places of the decryption circuit. -/
theorem IsLeaf.isSel (h : S.IsLeaf l) : S.IsSel l.sel S.t := by
  cases l with
  | tree i β => exact h.1.sel.mono (Nat.pow_le_pow_right two_pos (Nat.add_le_add h.1.name.plane.pass (by omega)))
  | fin => exact h.1
  | lane => exact (isSel_bit _).mono Nat.one_le_two_pow

/-- The value of a junta is determined by the assignment to its support. -/
theorem IsSel.f_vec_at {s} (h : S.IsSel s S.t) (c : S.Vec) : s.f (s.vec (s.at c)) = s.f c := by
  rw [Sel.vec_at h.1, ← h.2]

/-- Windows grow along a path. -/
theorem win_subset_append (r : Root S.toSetting) (β β' : S.Path) : S.win (r, β) ⊆ S.win (r, β ++ β') :=
  union_subset_union_right (QTree.ta_subset_append ..)

theorem wireWin_treeWire (i : Item S.toSetting) (β : S.Path) : S.wireWin (treeWire i β) = S.win (i.root 0, β) := by
  unfold treeWire
  split_ifs <;> rfl

theorem IsItem.isWire (hi : S.IsItem i) (h : β.length ≤ S.d₀) : S.IsWire (treeWire i β) := by
  unfold treeWire
  split_ifs with lt
  exacts [⟨hi, lt⟩, ⟨hi, h.antisymm (not_lt.1 lt)⟩]

theorem leafWin_subset_slot (l : Leaf S.toSetting) (b n w) : S.leafWin l ⊆ S.wireWin (.slot l b n w) := by
  simp only [wireWin]
  split_ifs
  exacts [subset_univ _, Subset.rfl]

/-- The tails of a valid wire are valid. -/
theorem IsWire.kid {e z} (h : S.IsWire g) (hk : g.kid e z = some g') : S.IsWire g' := by
  obtain ⟨i, β, c, rfl, rfl⟩ | ⟨l, b, rfl, cube, rfl⟩ | ⟨l, b, n, w, w', rfl, rfl⟩ := Wire.kid_cases hk
  exacts [h.1.isWire (by simpa using h.2), ⟨h, cube, le_rfl⟩, ⟨h.1, h.2.1, n.le_succ.trans h.2.2⟩]

/-- The tails of a wire lie one level lower. -/
theorem IsWire.kid_level {e z} (h : S.IsWire g) (hk : g.kid e z = some g') : g'.level + 1 = g.level := by
  obtain ⟨i, β, c, rfl, rfl⟩ | ⟨l, b, rfl, cube, rfl⟩ | ⟨l, b, n, w, w', rfl, rfl⟩ := Wire.kid_cases hk
  · have := h.2
    rw [level_treeWire _ (by simpa using this)]
    simp only [Wire.level, Setting.L₀, List.length_append, List.length_singleton]
    omega
  all_goals rfl

/-- The window of a wire lies in the windows of its tails. -/
theorem kid_win {e z} (hk : g.kid e z = some g') : S.wireWin g ⊆ S.wireWin g' := by
  obtain ⟨i, β, c, rfl, rfl⟩ | ⟨l, b, rfl, cube, rfl⟩ | ⟨l, b, n, w, w', rfl, rfl⟩ := Wire.kid_cases hk
  exacts [wireWin_treeWire .. ▸ win_subset_append .., leafWin_subset_slot .., leafWin_subset_slot ..]

end Ledger

end Pke.IndependentFactors.Shift
