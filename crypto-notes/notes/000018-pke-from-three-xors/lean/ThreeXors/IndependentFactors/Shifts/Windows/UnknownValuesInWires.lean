import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires
import ThreeXors.IndependentFactors.Shifts.Windows.CriteriaForCancelling

/-! # The unknowns in the value of a wire

Lemma 26.65. An induced term contains the value of a planted wire. By the gate of that wire, this value is a sum of
known coefficients times unknowns of the next lower track-level pair. These unknowns are allowed there, have windows at
least as large as the wire's, and fit one reference label together with the wire's filter (`feeds_of_spread`). The
coefficients are blind to the wire's window and to that filter (`spread_mem`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Finset Classical

/-- Lemma 24.11(d): for a full grid, pos(x) is consistent, because its parts in different terms have different
colors. -/
theorem Palette.Valid.noClash_pos {p : Consts} {Nd : Type} {C : Codes} {L : Palette p Nd C} {c m} {x : Grid p Nd C}
    (hx : L.Valid c m x) (full : x.Full) : NoClash (L.pos c x) := fun l hl l' hl' e => by
  have key {l} (hl : l ∈ L.pos c x) : ∃ f, ∃ q : p.Ix, l ∈ x.term f q ∧ L.litColor l = some (c, f, q.1) := by
    obtain ⟨f, q, mem, col⟩ := Palette.mem_pos.1 hl
    refine ⟨f, q, mem, col.resolve_left fun one => ?_⟩
    have := hx.isListIndex_of_mem mem
    have := full f
    have := p.le_R
    simp only [IsListIndex] at *
    omega
  obtain ⟨f, q, mem, col⟩ := key hl
  obtain ⟨f', q', mem', col'⟩ := key hl'
  obtain ⟨rfl, eq⟩ : f = f' ∧ q.1 = q'.1 := by simpa [col, col'] using Palette.litColor_eq_of_clash (L := L) e
  exact (hx.fresh f q).noClash l mem l' (Fin.ext eq ▸ mem') e

namespace Shift

variable {T : Setting}

/-- Lemma 26.4: induced terms go to a track-level pair. -/
theorem IsStage.below {h : Fam T.R} {e : ℕ} (s : IsStage h e) (i : ℕ) : IsStage (below h e i).1 (below h e i).2 := by
  have : 33 ≤ T.R := T.p.le_R
  cases h with
  | inp => exact ⟨by simp only [Shift.below, Setting.L₀, Setting.d₀]; omega, le_rfl, rfl⟩
  | gate p | tree _ p =>
    obtain ⟨lo, hi, rfl⟩ := s
    obtain _ | e := e
    · omega
    simp only [Shift.below]
    split_ifs <;> simp [IsStage] <;> omega
  | item => exact s.elim

/-- Except at the inputs, the track that they come from is above the track that they go to. -/
theorem IsStage.above_below {h : Fam T.R} {e : ℕ} (s : IsStage h e) (ne : h ≠ .inp) (i : ℕ) :
    h.Above (Shift.below h e i).1 := by
  cases h <;> simp only [Shift.below, IsStage] at s ⊢ <;> (try split_ifs) <;> simp_all [Fam.Above]

/-- The induced terms of this wire belong on the track `h`: on a track of trees for an inner vertex of a tree, on a
track of gates for its leaves and the gates that decrypt them, and at the inputs for a wire of level 0. -/
def Wire.InducedOn (h : Fam T.R) : Wire T → Prop
  | .node i _ => ∃ j p, h = .tree j p ∧ i.y.plane.pass = j
  | .leaf (.tree ..) | .slot (.tree ..) _ (_ + 1) _ => ∃ p, h = .gate p
  | .slot _ _ 0 _ => h = .inp
  | _ => False

namespace Ledger
variable (S : Ledger)

/-- The filter for the induced terms of a wire: its tag if it is a tree gate above level 0, and otherwise the empty
grid. -/
noncomputable def wireFilter : Wire S.toSetting → S.GridOf
  | .slot (.tree i β) _ (_ + 1) _ => S.pathList i β
  | _ => .empty

/-- The conclusion of Lemma 26.65(b) for an unknown `π` in the value of the wire `g`: it is an unknown of the track `h`,
its window contains that of the wire, and the wire's filter is compatible with it. -/
structure Feeds (h : Fam S.R) (g : Wire S.toSetting) (π : Payee S.toSetting) : Prop where
  pay : ∀ i, S.IsPay h g.level i π
  win : S.wireWin g ⊆ S.unknownWin π
  fits : ∃ id dep, S.Fits id (S.wireFilter g) ∧ S.Tagged id dep π ∧ ∀ q, dep q ≤ S.R

end Ledger

namespace Engine
variable {S : Engine} {i : Item S.toSetting} {g : Wire S.toSetting} {h : Fam S.R} {π : Payee S.toSetting}

/-- There is at least one reference label. -/
theorem exists_fits_empty : ∃ id, S.Fits id .empty :=
  Ledger.exists_fits_of_noClash S.good.graded Palette.valid_empty (by simp)

/-- Lemma 26.28(a): the tag of an item fits a reference label. -/
theorem exists_fits_itemTag (hi : S.IsItem i) : ∃ id, S.Fits id (S.itemTag i) := by
  refine Ledger.exists_fits_of_noClash S.good.graded (S.tag_itemTag hi).valid ?_
  -- The tag pushes the term ζ onto the empty grid, or onto the item's content. In both cases Lemma 24.13(e) applies.
  have fresh : Fresh (S.L.Allowed S.me .inp (max i.y.plane.pass 1) 0) _ _ :=
    (World.fresh_zeta (z := S.A.enc₂ i.y) (a := i.a) hi.name.plane.pass hi.core.core).mono
      (fun _ e => .inl (hi.chain.1 ▸ e)) le_rfl
  have cont := hi.name.cont
  unfold Ledger.itemTag
  split
  next Y e =>
    rw [e] at cont
    rw [max_eq_right cont.1] at fresh
    exact (Palette.cut_empty (i := 0) (m := 0)).noClash_pos_push
      (Palette.fits_empty (ω := S.L.ids ⟨_, hi.name.plane.id⟩)) fresh
  next x e =>
    rw [e] at cont
    have hx := hi.chain.1 ▸ cont.1
    rw [max_eq_left (by have := hx.two_le; omega)] at fresh
    exact hx.valid.noClash_pos_push hx.contentLen (cont.2 hi.name.plane.id) fresh

/-- Lemma 26.28(b): so does the list of a path in the tree of an item. -/
theorem exists_fits_pathList (hi : S.IsItem i) (β) : ∃ id, S.Fits id (S.pathList i β) :=
  have cut := S.isFilter_pathList hi β false 0
  Ledger.exists_fits_of_noClash S.good.graded (cut.valid.mono S.good.graded.size_le_wt) (cut.valid.noClash_pos cut.full)

/-- If a filter and both tags of an unknown are each empty or equal to one grid that fits a reference label, then they
are compatible. -/
private theorem exists_tagged {m ϑ ka} (valid : S.L.Valid S.me m ϑ) (fits : ∃ id, S.Fits id ϑ)
    (tag : ∀ a, S.unknownTag π a = .empty ∨ S.unknownTag π a = ϑ) (cut : ka = .empty ∨ ka = ϑ) :
    ∃ id dep, S.Fits id ka ∧ S.Tagged id dep π ∧ ∀ q, dep q ≤ S.R := by
  obtain ⟨id, fits⟩ := fits
  refine ⟨id, ϑ.dep, cut.elim (· ▸ Ledger.fits_empty fits.lt) (· ▸ fits), fun a => ?_,
    fun q => (valid.dep_lt q).elim (·.trans_le (Nat.zero_le _)) fun h => h.2.le.trans q.is_le⟩
  rcases tag a with e | e <;> rw [e]
  exacts [⟨Ledger.fits_empty fits.lt, .inl rfl⟩, ⟨fits, .inr rfl⟩]

theorem wireTag_treeWire (i : Item S.toSetting) (β) : S.wireTag (treeWire i β) = S.itemTag i := by
  unfold treeWire
  split_ifs <;> rfl

variable (Γ : S.Circ) {δ : S.Data}

/-- The two tails of an edge lie one level down and have windows that are at least as large, so only their form and
their tags remain to be checked. -/
private theorem feeds_tails (hg : S.IsWire g) {e} (side : ∀ a, S.OnSide h a (g.kid e a))
    (fits : ∃ id dep, S.Fits id (S.wireFilter g) ∧ S.Tagged id dep (.pair (g.kid e)) ∧ ∀ q, dep q ≤ S.R) :
    S.Feeds h g (.pair (g.kid e)) := by
  have win (a) : S.wireWin g ⊆ (g.kid e a).elim univ S.wireWin := by
    cases eq : g.kid e a
    exacts [subset_univ _, Ledger.kid_win eq]
  exact ⟨fun _ a => ⟨side a, fun g' eq => ⟨hg.kid eq, hg.kid_level eq⟩⟩,
    subset_inter (win false) (win true), fits⟩

/-- At an inner vertex of a tree, the tails are vertices of the same tree and have the tag of its item. -/
private theorem feeds_node {β} (hg : S.IsWire (.node i β)) (owed : (Wire.node i β).InducedOn h) {e}
    (ne : S.coef Γ δ (.node i β) e ≠ 0) : S.Feeds h (.node i β) (.pair ((Wire.node i β).kid e)) := by
  obtain ⟨j, p, rfl, pass⟩ := owed
  refine feeds_tails hg (fun a => ?_) (exists_tagged (S.valid_itemTag hg.1) (exists_fits_itemTag hg.1) (fun a => ?_)
    (.inl rfl)) <;> cases e <;> (try exact (ne rfl).elim) <;> cases a
  exacts [.inr ⟨_, _, _, _, rfl, tree_treeWire .., pass, .inl ⟨rfl, rfl⟩⟩, .inl ⟨rfl, rfl⟩,
    .inr ⟨_, _, _, _, rfl, tree_treeWire .., pass, .inr ⟨_, rfl⟩⟩,
    .inr ⟨_, _, _, _, rfl, tree_treeWire .., pass, .inr ⟨_, rfl⟩⟩,
    .inr (wireTag_treeWire ..), .inl rfl, .inr (wireTag_treeWire ..), .inr (wireTag_treeWire ..)]

/-- At a leaf or a tree gate, the tails are tree gates of the same leaf. Their tags are empty or the list of its
path. -/
private theorem feeds_gate {β p} (hi : S.IsItem i) (hg : S.IsWire g) (e)
    (kid : ∀ a g', g.kid e a = some g' → ∃ b n w, g' = .slot (.tree i β) b n w)
    (cut : S.wireFilter g = .empty ∨ S.wireFilter g = S.pathList i β) : S.Feeds (.gate p) g (.pair (g.kid e)) := by
  refine feeds_tails hg (fun a => ?_) (exists_tagged (S.valid_pathList hi β) (exists_fits_pathList hi β) (fun a => ?_)
    cut) <;> [skip; rw [Ledger.unknownTag]] <;> rcases eq : g.kid e a with _ | g'
  · exact .inl rfl
  · obtain ⟨b, n, w, rfl⟩ := kid a g' eq
    exact .inr ⟨i, β, b, n, w, rfl⟩
  · exact .inl rfl
  · obtain ⟨b, _ | n, w, rfl⟩ := kid a g' eq
    exacts [.inl rfl, .inr rfl]

/-- **Lemma 26.65(b).** Every unknown that occurs in the value of a wire is suitable for the track of the wire's induced
terms. -/
theorem feeds_of_spread (hg : S.IsWire g) (owed : g.InducedOn h) (ne : S.spread Γ δ g π ≠ 0) : S.Feeds h g π := by
  -- Above level 0, the unknown is the pair of tails of some edge.
  have edge (ne : ∑ e with π = .pair (g.kid e), S.coef Γ δ g e ≠ 0) : ∃ e, π = .pair (g.kid e) ∧ S.coef Γ δ g e ≠ 0 :=
    (exists_ne_zero_of_sum_ne_zero ne).imp fun _ h => ⟨by simpa using h.1, h.2⟩
  rcases g with ⟨i, β⟩ | (⟨i, β⟩ | _ | _) | ⟨l, b, _ | n, w⟩
  -- An inner vertex of a tree.
  · obtain ⟨e, rfl, ne'⟩ := edge ne
    exact feeds_node Γ hg owed ne'
  -- A leaf of a tree. Other leaves have no induced terms.
  · obtain ⟨e, rfl, -⟩ := edge ne
    obtain ⟨p, rfl⟩ := owed
    refine feeds_gate (β := β) hg.1 hg e (fun a g' eq => ?_) (.inl rfl)
    obtain ⟨_, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -, rfl⟩ | ⟨_, _, _, _, _, ⟨⟩, -⟩ := Wire.kid_cases eq
    exact ⟨_, _, _, rfl⟩
  · exact owed.elim
  · exact owed.elim
  -- On level 0 the unknown is a hidden bit, and its tags are empty.
  · obtain rfl : h = .inp := by cases l <;> exact owed
    obtain rfl : π = .sel (.bit ((S.circ Γ l b).inp w)) := by_contra fun e => ne (ite_eq_right e)
    obtain ⟨id, fits⟩ := exists_fits_empty (S := S)
    exact ⟨fun _ => ⟨rfl, (Ledger.isSel_bit _).mono Nat.one_le_two_pow⟩, subset_univ _, id, 0,
      by cases l <;> exact fits, fun _ => ⟨fits, .inl rfl⟩, fun _ => Nat.zero_le _⟩
  -- A tree gate above level 0.
  · obtain ⟨e, rfl, -⟩ := edge ne
    obtain ⟨i, β⟩ | _ | _ := l <;> try exact owed.elim
    obtain ⟨p, rfl⟩ := owed
    refine feeds_gate (β := β) hg.1.1 hg e (fun a g' eq => ?_) (.inr rfl)
    obtain ⟨_, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, ⟨⟩, rfl⟩ := Wire.kid_cases eq
    exact ⟨_, _, _, rfl⟩

/-- Lemma 26.65(a): the filter of a wire is a filter of the track of its induced terms, at every pass. -/
theorem cut_wireFilter (hg : S.IsWire g) (owed : g.InducedOn h) (i) : S.L.Cut S.me h i S.law.size (S.wireFilter g) := by
  unfold Ledger.wireFilter
  split
  · obtain ⟨p, rfl⟩ := owed
    exact S.isFilter_pathList hg.1.1 ..
  · exact Palette.cut_empty

/-- **Lemma 26.65(c).** If the public tables are blind to their windows, then the coefficients in the value of a wire
are blind to the wire's window and to its filter. -/
theorem spread_mem (hδ : ∀ q j, δ q j ∈ Bl (S.leafWin q.1.1)) (hg : S.IsWire g) (owed : g.InducedOn h) {Z}
    (hZ : Z ⊆ S.wireWin g) (π) : S.spread Γ δ g π ∈ Bl (Z ∪ (S.wireFilter g).set S.σ) := by
  have bit {W : Finset S.X} (P : Prop) : (if P then 1 else 0 : S.Tb) ∈ Bl W := by
    split_ifs
    exacts [one_mem_Bl, zero_mem _]
  -- All coefficients are constants, except those of the gates of a decryption circuit.
  unfold spread
  split
  · exact bit _
  refine sum_mem fun e _ => ?_
  unfold coef
  split
  case h_1 | h_2 => exact one_mem_Bl
  case h_3 => exact bit _
  case h_5 => exact zero_mem _
  case h_4 l b n w w' w'' _ _ =>
    -- These may be public tables, which are blind to the window of the leaf. That window contains the filter.
    obtain ⟨i, β⟩ | _ | _ := l <;> try exact owed.elim
    refine Bl.mono ?_ (union_subset hZ (S.pathList_subset_win hg.1.1 hg.1.2 0))
    rw [BiasedNoise.Layered.coefVal]
    rcases (S.circ Γ (.tree i β) b).coef n w w' w'' with q | c
    · rw [Sum.elim_inl, pub, dite_eq_left ⟨hg.1, hg.2.1⟩]
      exact hδ ⟨(.tree i β, b), hg.1, hg.2.1⟩ q
    · exact fun _ _ _ => rfl

/-- Lemma 26.65(a): the wire of a planting belongs to the track and the level below those of its batch. -/
theorem Pl.wire_inducedOn (x : S.Pl) (h : x.wire = some g) :
    g.InducedOn (below x.1.1.chain x.1.1.level x.1.1.pass).1 ∧
      g.level = (below x.1.1.chain x.1.1.level x.1.1.pass).2 := by
  obtain ⟨⟨⟨f, e, i, σ, id, k⟩, hu⟩, ty, ⟨⟨Y, g' | s⟩, hy⟩, a, K⟩ := x
  -- Away from the inputs, the wire is an entry of the bin's unknown, so it lies one level down.
  · obtain ⟨side, wire⟩ := hy.pay a
    obtain ⟨hg, rfl⟩ := wire g h
    replace h : g' a = some g := h
    rw [h] at side
    cases f with
    | gate =>
      obtain ⟨⟨⟩⟩ | ⟨i, β, b, _ | n, w, ⟨⟩⟩ := side
      exacts [⟨rfl, rfl⟩, ⟨⟨_, rfl⟩, rfl⟩]
    | tree j p =>
      -- An inner vertex stays on a track of trees, and a leaf goes to a track of gates.
      obtain ⟨-, ⟨⟩⟩ | ⟨_, i, β, c, ⟨⟩, tree, pass, -⟩ := side
      rcases g with _ | (_ | _ | _) | _ <;> cases tree
      · have ne : (Wire.node i (β ++ [c])).level + 1 ≠ S.E + 2 := by
          have := hg.2
          simp only [Wire.level, Setting.L₀]
          omega
        simp only [below, ne, ite_false]
        exact ⟨⟨j, _, rfl, pass⟩, rfl⟩
      · simp only [below, Wire.level, ite_true]
        exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => exact side.elim
  -- At the inputs, the wire is the top of the item's tree.
  · obtain rfl : f = .inp := hy.pay.1
    cases h
    rw [treeWire, ite_eq_left (by exact S.d₀_pos)]
    exact ⟨⟨_, _, rfl, (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hu.pass)).symm⟩, rfl⟩

end Engine

end Shift

end Pke.IndependentFactors
