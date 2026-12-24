import ThreeXors.IndependentFactors.Shifts.Reduction.ForestAndNormalForms

/-! # Tags and output grids (Lemmas 26.26, 26.28 and 26.29)

The spaces of the noise have windows with short descriptions. So a wire can be planted, or added to a table f_g, only if
a set inside its window has a short description, its tag. This file shows that the tags have the shapes that their
tracks require (`tagOf_unknownTag`) and lie in the windows of their wires (`wireTag_subset`). For a sink, the content
and the two tags merge into an output grid (`output_of_sink`). -/

open scoped Classical

noncomputable section

/-! ## Room in the term widths -/

namespace Pke.IndependentFactors.Shift.Setting.Graded

variable {T : Setting} (h : T.Graded)
include h

/-- A core has room for four terms of the generator family. -/
theorem four_size_le_nC : 4 * T.law.size ≤ T.p.nC := by
  have := h.core
  have : (1 + 2) * (T.law.size + 2) ≤ (T.s + 2) * (T.law.size + 2) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (h.one_le_sN T.R) 2)
  omega

/-- The terms of a header have room for a core, a term of the generator family and one more literal. -/
theorem nC_lt_wB (i : ℕ) : T.p.nC + T.law.size + 1 ≤ T.wB i := h.wB_zero.trans (h.wB_mono i.zero_le)

/-- The same bound holds for the terms in the carrier of an unknown term. -/
theorem nC_lt_wD (f : Fam T.R) (i : ℕ) : T.p.nC + T.law.size + 1 ≤ T.wD f i := (h.nC_lt_wB i).trans (h.wB_le f i)

/-- The carrier of a bin has room for the carriers of two unknown terms. -/
theorem two_wD_le_W (f : Fam T.R) {i : ℕ} (hi : i ≤ T.R + 1) : 2 * T.wD f i ≤ T.p.W f i :=
  (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h.one_le_sN _))).trans (h.W_ge f i hi)

/-- The common bound on term widths has room for the carriers of two unknown terms. -/
theorem two_wD_le_wt (f : Fam T.R) {i : ℕ} (hi : i ≤ T.R + 1) : 2 * T.wD f i ≤ T.p.wt :=
  (h.two_wD_le_W f hi).trans (T.p.W_le f i hi)

/-- The term width of the bins grows with the pass. -/
theorem W_le_W_succ (f : Fam T.R) {i : ℕ} (hi : i ≤ T.R) : T.p.W f i ≤ T.p.W f (i + 1) := by
  have := h.wD_succ f i hi
  have := h.wD_le_W f (Nat.add_le_add_right hi 1)
  omega

/-- The terms of the generator family are within the common bound on term widths. -/
theorem size_le_wt : T.law.size ≤ T.p.wt := by
  have := h.nC_lt_wD .inp 0
  have := h.two_wD_le_wt .inp (Nat.zero_le _)
  omega

end Pke.IndependentFactors.Shift.Setting.Graded

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

namespace Engine
variable (S : Engine) {i : Item S.toSetting} {β : S.Path} {h : Fam S.R} {e p : ℕ}

/-! ## The two trees of an item -/

/-- Both roots of a valid item are valid. -/
theorem isBase_item (hi : S.IsItem i) (z : F2) : S.IsBase (i.root z) :=
  ⟨⟨hi.name.plane, by rw [hi.chain.1, hi.chain.2]; rfl⟩, hi.name, hi.core, .inr hi.chain.1⟩

theorem cls_item (hi : i.y.plane.chain = .inp) (z : F2) : (i.root z).cls = .item i.y.plane.pass i.a := ite_eq_left hi

/-- Down to the leaves, a path adds the same set in both trees of an item, because their vertices have the same
names. -/
theorem ta_twin (hi : i.y.plane.chain = .inp) (hβ : β.length ≤ S.d₀) (z : F2) :
    S.ta (i.root z, β) = S.ta (i.root 0, β) := by
  obtain rfl | rfl := F2.eq_zero_or_one z
  · rfl
  induction β using List.reverseRecOn with
  | nil => rfl
  | append_singleton β c ih =>
    rw [List.length_append, List.length_singleton] at hβ
    have := ih (by omega)
    simp only [Ledger.ta, QTree.ta_append_singleton] at this ⊢
    rw [this]
    simp only [Forest.tree, Forest.cut, Ledger.rawForest, S.good.named.twin i β hi hβ]
    rfl

/-- The two trees of an item have the same windows down to the leaves (Lemma 26.26). -/
theorem win_twin (hi : i.y.plane.chain = .inp) (hβ : β.length ≤ S.d₀) (z : F2) :
    S.win (i.root z, β) = S.win (i.root 0, β) := congrArg (_ ∪ ·) (S.ta_twin hi hβ z)

/-! ## The tag of an item -/

/-- The set of the tag of an item lies in the window of its roots. -/
theorem itemTag_subset (i : Item S.toSetting) (z : F2) : (S.itemTag i).set S.σ ⊆ S.rootWin (i.root z) := by
  have half := Sys.meet_zeta_subset_untagged (N := S.A) (d := ⟨i.y, i.a, i.K, .empty⟩)
  unfold Ledger.itemTag
  split
  · rw [Grid.set_push_of_len_le_two (Nat.zero_le _)]
    exact inter_subset_left.trans half
  next x e =>
    refine Grid.set_push_subset.trans (union_subset ?_ (inter_subset_left.trans half))
    simp only [Item.root, Ledger.rootWin, Sys.untaggedWindow, e]
    exact subset_union_left

theorem itemTag_subset_win (i : Item S.toSetting) (z : F2) (β) : (S.itemTag i).set S.σ ⊆ S.win (i.root z, β) :=
  (S.itemTag_subset i z).trans subset_union_left

/-- The term that the tag of an item adds to its carrier is short, and is allowed in the list of the inputs at its
pass. -/
private theorem fresh_zeta (hi : S.IsItem i) : Fresh (S.L.Allowed S.me .inp (max i.y.plane.pass 1) 0) (S.p.nC + 1)
    (S.w.zeta S.me i.y.plane (S.A.enc₂ i.y) i.a i.K) :=
  (World.fresh_zeta hi.name.plane.pass hi.core.core).mono (fun _ e => .inl (hi.chain.1 ▸ e)) le_rfl

/-- The term width of the tag of an item. -/
theorem valid_itemTag (hi : S.IsItem i) :
    S.L.Valid S.me (S.p.W .inp i.y.plane.pass + S.p.nC + 1) (S.itemTag i) := by
  have fresh := S.fresh_zeta hi
  have cont := hi.name.cont
  unfold Ledger.itemTag
  split
  next Y e =>
    rw [e] at cont
    rw [max_eq_right cont.1] at fresh
    exact Palette.valid_empty.push (Nat.zero_le _) (fresh.mono le_rfl (by omega)) (.inl rfl)
  next x e =>
    rw [e] at cont
    have hx := hi.chain.1 ▸ cont.1
    rw [max_eq_left (by have := hx.two_le; omega), ← hx.contentLen.next] at fresh
    exact (hx.valid.mono (Nat.le_add_right _ (_ + 1))).push (hx.len ▸ hi.name.plane.pass)
      (fresh.mono le_rfl (by omega)) (.inl rfl)

/-- The tag of an item of pass i is a tag of stage i (Lemma 26.28(a)). -/
theorem tag_itemTag (hi : S.IsItem i) : S.L.Tag S.me i.y.plane.pass (S.itemTag i) := by
  have fresh := S.fresh_zeta hi
  have cont := hi.name.cont
  have le : _ ≤ S.R := hi.name.plane.pass
  have short (j) (hj : j ≤ S.R + 1) : S.p.nC + 1 ≤ S.p.W .inp j := by
    have := S.good.graded.nC_lt_wD .inp j
    have := S.good.graded.wD_le_W .inp hj
    omega
  unfold Ledger.itemTag
  split
  -- At the passes 0 and 1 the carrier is a state, and the tag holds only the new term.
  next Y e =>
    rw [e] at cont
    rw [max_eq_right cont.1] at fresh
    exact Palette.tag_push_empty cont.1 (fresh.mono le_rfl (short 2 (by have : 33 ≤ S.R := S.p.le_R; omega)))
  -- Later the new term is appended to the carrier.
  next x e =>
    rw [e] at cont
    have hx := hi.chain.1 ▸ cont.1
    have := hx.two_le
    rw [max_eq_left (by omega)] at fresh
    exact hx.tag_push le (S.good.graded.W_le_W_succ _ le) (fresh.mono le_rfl (short _ (by omega))) (by omega)

/-! ## The list of a path -/

/-- The set of the term of a step lies in what the path, with this step, adds to the window. -/
theorem meet_stepTerm_subset (ν : Node S.toSetting) (c) : S.σ.meet (S.stepTerm ν c) ⊆ S.ta (ν.1, ν.2 ++ [c]) := by
  simp only [Ledger.ta, QTree.ta_append_singleton]
  exact (S.law.term_subset ..).trans subset_union_right

/-- The set of the list of a path lies in what the path adds to the window. -/
theorem pathList_subset (hi : S.IsItem i) (hβ : β.length = S.d₀) (z : F2) :
    (S.pathList i β).set S.σ ⊆ S.ta (i.root z, β) := by
  rw [S.ta_twin hi.chain.1 hβ.le]
  intro a ha
  have : 33 ≤ S.R := S.p.le_R
  obtain ⟨q, serves, mem⟩ := (Grid.mem_set.1 ha .item).resolve_left (Nat.succ_ne_zero _)
  have two : 2 ≤ q.1 := by simp only [IsListIndex, Ledger.pathList, ite_true] at serves; omega
  have lt : q.1 - 2 < β.length := by have : _ < S.R + 1 := q.2; have : _ = S.R - 1 := hβ; omega
  simp only [Ledger.pathList, two, and_self, ite_true, List.getElem?_eq_getElem lt, Option.elim_some] at mem
  have sub := QTree.ta_subset_append ((S.rawForest fun _ => ∅).tree (i.root 0)) (β.take (q.1 - 2) ++ [β[q.1 - 2]])
    (β.drop (q.1 - 2 + 1))
  rw [List.take_concat_get', List.take_append_drop] at sub
  exact sub (List.take_concat_get' .. ▸ S.meet_stepTerm_subset _ _ mem)

theorem pathList_subset_win (hi : S.IsItem i) (hβ : β.length = S.d₀) (z : F2) :
    (S.pathList i β).set S.σ ⊆ S.win (i.root z, β) := (S.pathList_subset hi hβ z).trans subset_union_right

/-- The list of a path has the term width of the generator family. Its terms have the right colors because of the color
sequence of an item. -/
theorem valid_pathList (hi : S.IsItem i) (β) : S.L.Valid S.me S.law.size (S.pathList i β) := by
  have : 33 ≤ S.R := S.p.le_R
  -- The first three conditions concern only the shape of the grid.
  refine ⟨fun f => ?_, fun f => ?_, fun f q s => ?_, fun f q => ?_, fun _ => .inl rfl⟩ <;>
    simp only [Ledger.pathList] at *
  · split_ifs
    exacts [le_rfl, Nat.zero_le _]
  · split_ifs <;> omega
  · refine ite_eq_right fun e => s ?_
    rw [ite_eq_left e.1]
    exact .inr ⟨e.2, q.2⟩
  -- Term number q comes from the source of a class of depth q - 2 below the item, which has the color (item, q).
  split_ifs with e
  · obtain ⟨rfl, two⟩ := e
    cases hc : β[q.1 - 2]? with
    | none => exact .empty
    | some c =>
      have lt := (List.getElem?_eq_some_iff.1 hc).1
      refine (S.law.term_fresh ..).mono (fun l hl => .inl (S.good.painted.colour (.cls _) _ l ?_ (.inl hl))) le_rfl
      have : _ < S.R + 1 := q.2
      have valid : RC.Valid S.s S.ht (.item i.y.plane.pass i.a : RC S.R) := hi.name.plane.pass
      simp only [Owner.holderColor, Node.cl, S.cls_item hi.chain.1, valid, ite_true, classColor, RC.run, colorsFrom,
        List.length_map, List.length_take, min_eq_left lt.le]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range' (by omega)]
      simp [two]
  · exact .empty

/-- The list of a path is a filter of both tracks of gates at every pass (Lemma 26.28(b)). -/
theorem isFilter_pathList (hi : S.IsItem i) (β q j) : S.L.Cut S.me (.gate q) j S.law.size (S.pathList i β) :=
  ⟨S.valid_pathList hi β, fun f => by
    by_cases e : f = .item
    exacts [.inr ⟨ite_eq_left e, e ▸ trivial⟩, .inl (ite_eq_right e)]⟩

/-! ## The tags of an unknown -/

variable {π : Payee S.toSetting}

/-- At the gates, the tags of an unknown are filters of small term width. -/
theorem isFilter_unknownTag {q} (hπ : S.IsPay (.gate q) e p π) (a j) :
    S.L.Cut S.me (.gate q) j S.law.size (S.unknownTag π a) := by
  cases π with
  | sel => exact Palette.cut_empty
  | pair g =>
    obtain ⟨e | ⟨i, β, b, _ | n, w, e⟩, wire⟩ := hπ a <;> simp only [Ledger.unknownTag, e]
    exacts [Palette.cut_empty, Palette.cut_empty, S.isFilter_pathList (wire _ e).1.1.1 ..]

/-- The item, tag, window, depth and level of a valid tree wire. -/
theorem isItem_of_tree {g} (hg : S.IsWire g) (e : g.tree = some (i, β)) :
    S.IsItem i ∧ S.wireTag g = S.itemTag i ∧ S.wireWin g = S.win (i.root 0, β) ∧
      β.length ≤ S.d₀ ∧ g.level = S.L₀ - β.length := by
  rcases g with _ | (_ | _ | _) | _ <;> cases e
  · exact ⟨hg.1, rfl, rfl, hg.2.le, rfl⟩
  · exact ⟨hg.1, rfl, rfl, hg.2.le, by rw [hg.2]; exact (Nat.add_sub_cancel ..).symm⟩

/-- On the track of the trees of pass `j`, a tag of an unknown is empty or the tag of an item of that pass. -/
theorem unknownTag_tree {j q} (hπ : S.IsPay (.tree j q) e p π) (a) :
    S.unknownTag π a = .empty ∨ ∃ i, S.IsItem i ∧ i.y.plane.pass = j ∧ S.unknownTag π a = S.itemTag i := by
  cases π with
  | sel => exact .inl rfl
  | pair g =>
    obtain ⟨⟨-, e⟩ | ⟨g', i, β, c, e, tree, pass, -⟩, wire⟩ := hπ a <;> simp only [Ledger.unknownTag, e]
    · exact .inl rfl
    · have := S.isItem_of_tree (wire _ e).1 tree
      exact .inr ⟨i, this.1, pass, this.2.1⟩

/-- At the inputs the unknowns are juntas, so their tags are empty. -/
theorem unknownTag_inp (hπ : S.IsPay .inp e p π) (a) : S.unknownTag π a = .empty := by
  cases π with
  | sel => rfl
  | pair g => exact (hπ a).1.elim

/-- The tags of an unknown are tags of its track (Lemma 26.28(c)). -/
theorem tagOf_unknownTag (hπ : S.IsPay h e p π) (a) : S.L.TagOf S.me h (S.unknownTag π a) := by
  cases h with
  | inp => exact S.unknownTag_inp hπ a ▸ Palette.tagOf_empty
  | gate q => exact .inl ((S.isFilter_unknownTag hπ a 0).mono le_rfl S.good.graded.size_le_wt)
  | tree j q =>
    obtain e | ⟨i, hi, pass, e⟩ := S.unknownTag_tree hπ a <;> rw [e]
    exacts [Palette.tagOf_empty, .inr ⟨j, q, rfl, pass ▸ S.tag_itemTag hi⟩]
  | item =>
    cases π with
    | sel => exact Palette.tagOf_empty
    | pair g => exact (hπ a).1.elim

/-- If a wire can occur in an unknown, the set of its tag lies in its window. -/
theorem wireTag_subset {a g} (side : S.OnSide h a (some g)) (hg : S.IsWire g) :
    (S.wireTag g).set S.σ ⊆ S.wireWin g := by
  cases h with
  | gate q =>
    obtain ⟨⟨⟩⟩ | ⟨i, β, b, _ | n, w, ⟨⟩⟩ := side
    exacts [subset_univ _, S.pathList_subset_win hg.1.1 hg.1.2 0]
  | tree j q =>
    obtain ⟨-, ⟨⟩⟩ | ⟨_, i, β, c, ⟨⟩, tree, -⟩ := side
    obtain ⟨-, tag, win, -⟩ := S.isItem_of_tree hg tree
    exact tag ▸ win ▸ S.itemTag_subset_win i 0 _
  | _ => exact side.elim

theorem unknownTag_subset {g} (hπ : S.IsPay h e p (.pair g)) (a) :
    (S.unknownTag (.pair g) a).set S.σ ⊆ (g a).elim univ S.wireWin := by
  obtain ⟨side, wire⟩ := hπ a
  cases e : g a with
  | none => exact subset_univ _
  | some g' =>
    simp only [Ledger.unknownTag, e]
    exact S.wireTag_subset (e ▸ side) (wire _ e).1

/-- The sets of the two tags of an unknown intersect inside its window. -/
theorem unknownTag_inter_subset (hπ : S.IsPay h e p π) :
    (S.unknownTag π false).set S.σ ∩ (S.unknownTag π true).set S.σ ⊆ S.unknownWin π := by
  cases π with
  | sel => exact subset_univ _
  | pair g => exact inter_subset_inter (S.unknownTag_subset hπ false) (S.unknownTag_subset hπ true)

/-! ## Output grids -/

variable {φ : Final S.toSetting}

/-- The content of a sink and the tags of its unknown merge into an output grid (Lemma 26.29). -/
theorem output_of_sink (hφ : S.IsFinal φ) (ne : ∀ j q, φ.chain ≠ .tree j q) :
    S.L.Output S.me (φ.x.merge ((S.unknownTag φ.pay false).merge (S.unknownTag φ.pay true))) := by
  obtain ⟨h, e, π, g, x⟩ := φ
  cases h with
  | inp =>
    -- A junta has no tags.
    rw [S.unknownTag_inp hφ.pay, S.unknownTag_inp hφ.pay, Grid.merge_empty, Grid.merge_empty]
    exact hφ.content.1.output
  | gate q =>
    -- The three grids fit one label, and their term widths add up to at most the common bound.
    obtain ⟨id, dep, ⟨hid, fx⟩, tagged⟩ := hφ.fits
    have tags := (S.isFilter_unknownTag hφ.pay false 0).merge (S.isFilter_unknownTag hφ.pay true 0)
      (tagged false).1.2 (tagged true).1.2
    refine hφ.content.2.output_merge tags.valid hφ.content.1.output.full tags.full fx
      ((tagged false).1.2.merge (tagged true).1.2) (.inr (.inr tags.len_inp)) ?_
    have := S.good.graded.two_wD_le_wt (.gate q) le_rfl
    have := S.good.graded.nC_lt_wD (.gate q) (S.R + 1)
    have := S.good.graded.four_size_le_nC
    dsimp only
    omega
  | tree j q => exact (ne j q rfl).elim
  | item => exact hφ.stage.elim

/-- Merging the content of a terminal with the tags of its unknown gives a set inside both the content and the window of
the unknown. -/
theorem merged_terminal_subset (hφ : S.IsFinal φ) :
    (φ.x.merge ((S.unknownTag φ.pay false).merge (S.unknownTag φ.pay true))).set S.σ ⊆
      φ.x.set S.σ ∩ S.unknownWin φ.pay := by
  have tag := S.tagOf_unknownTag hφ.pay
  have joins := (tag false).joins (tag true)
  refine (Grid.set_merge_subset (Grid.Joins.symm (.merge ?_ ?_ joins))).trans (inter_subset_inter_left
    ((Grid.set_merge_subset joins).trans (S.unknownTag_inter_subset hφ.pay))) <;>
    exact (hφ.content.1.joins_tagOf (tag _)).symm

end Engine

end Pke.IndependentFactors.Shift
