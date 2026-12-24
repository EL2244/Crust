import ThreeXors.IndependentFactors.Share.StagesAlongLevels

/-! # The windows of one stage

Inclusions among the windows of Construction 20.22, from Lemmas 20.20, 20.23 and 20.28. Apart from the base, the own
windows of a row scheme lie inside its support, and the common windows contain the rest of `low (b + 1)`. The two
supports are disjoint, so the nesting conditions hold (`Fall.good`). The progress of a stage is in `maskNodes_subset`
and `maskNodes_inter_low`: outside `low b`, the window of a mask contains an intersection of sets of nodes. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Fall

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)
  (b : ℕ) (P : Pairs X) (nm : F.Name b P → C.Area → C.Chunk)

/-- The windows W₀ and W₁ of the two factors of a share. -/
noncomputable def win : F.Keyed b P ⊕ F.Opened b P → Fin 2 → Finset X
  | .inl x => ![((F.arrays b P nm).G x.1 x.2.1).own (.inl x.2.2), ((F.arrays b P nm).G x.1 x.2.1).common (.inl x.2.2)]
  | .inr x => ![((F.arrays b P nm).G x.1 x.2.1).own (.inr x.2.2.1) ∩ (F.arrays b P nm).opened x 0,
      (F.arrays b P nm).opened x 1]

/-- The left component ξ over which a share lies. -/
def comp : F.Keyed b P ⊕ F.Opened b P → F.Comp P := Sum.elim (fun x => x.1.1) fun x => x.1.1

/-- The part of a right window of `P` that the stage can use: what lies in the left window or in `low (b + 1)`. The new
left windows will be large in this set. -/
noncomputable def core (c : F.Comp P) : Finset X := P.β c.1.2 ∩ (P.α c.1.1.1 ∪ F.Λ.low (b + 1))

/-- The side `s` of the cut of a product of the reset, within the set of its node. -/
noncomputable def leg (x : F.Pad P) (s : Bool) : Finset X := σ.la x.2.1 ∩ F.named b P nm s 0 (.inl x)

/-- The intersection of the sets of the one or two nodes that index a mask. -/
noncomputable def maskNodes (m : F.Mask b) : Finset X := σ.la m.1.1 ∩ m.2.elim univ fun i => σ.la i.2.1

variable {F b P nm} {x : X}

omit [Fintype Nd] in
/-- The two halves of the bipartition are complements. -/
theorem mem_sign_false : x ∈ F.sign b false ↔ x ∉ F.sign b true := by
  rw [← mem_compl, sign, sign, System.compl_real_plain]; rfl

/-- The two sides of the set of a name are complements. -/
theorem mem_named_false {r y} : x ∈ F.named b P nm false r y ↔ x ∉ F.named b P nm true r y := by
  rw [← mem_compl, named, named, System.compl_coded]; rfl

/-- The set of every inner node of the truncated tree contains `low (b + 1)`. -/
theorem low_subset_lam (ν : (F.cut b).Node) : F.Λ.low (b + 1) ⊆ (F.cut b).lam ν := F.Λ.low_subset_la ν.1.2

/-- At a leaf of the whole tree, the window of the mask contains the entire set of the node. -/
theorem la_subset_leaf (f : F.full.Leaf) : σ.la f.1 ⊆ F.full.leaf f := (σ.la_last f.2).subset

/-- A left window after the reset, in terms of the old windows and the cut of the pad. -/
theorem left_eq (c : F.Comp P) : F.left b P nm c = (P.α c.1.1.1 ∪ F.leg b P nm c.1.1 false) ∩ P.β c.1.2 := rfl

/-- A right window after the reset, in terms of the old left window and the cut of the pad. -/
theorem right_eq (y : F.Pad P) : F.right b P nm y = P.α y.1 ∪ F.leg b P nm y true := by
  ext x
  change x ∈ P.α y.1 ∪ σ.la y.2.1 \ F.named b P nm false 0 (.inl y) ↔ _
  simp [leg, mem_named_false]

/-- Both supports lie in `low (b + 1)`. -/
theorem room_subset_low (c : F.Comp P) (e : Bool) : F.room b P nm c e ⊆ F.Λ.low (b + 1) := by
  cases e <;> exact inter_subset_right

/-- The supports are disjoint from the base. -/
theorem disjoint_base_room (c : F.Comp P) (e : Bool) : Disjoint (F.base b P nm c) (F.room b P nm c e) := by
  cases e <;> simp only [disjoint_left, base, room] <;> grind

/-- The two supports are disjoint. -/
theorem disjoint_room (c : F.Comp P) (e : Bool) : Disjoint (F.room b P nm c (!e)) (F.room b P nm c e) := by
  cases e <;> simp only [disjoint_left, room, Bool.not_true, Bool.not_false] <;> grind

/-- **Lemma 20.28.** Within the core, each side of the pad's cut is covered by the base and the support with the same
sign. -/
theorem core_inter_leg_subset (c : F.Comp P) (e : Bool) :
    F.core b P c ∩ F.leg b P nm c.1.1 e ⊆ F.base b P nm c ∪ F.room b P nm c e := by
  cases e <;> simp only [base, room, left_eq, right_eq, core] <;> grind

/-- Within the core, shrinking a left window keeps its side of the pad's cut (Lemma 20.28). -/
theorem core_inter_leg_subset_shrunk (c : F.Comp P) :
    F.core b P c ∩ F.leg b P nm c.1.1 false ⊆ (F.shrunk b P nm).α c :=
  (core_inter_leg_subset c false).trans (union_subset_union_right (inter_subset_inter_right sdiff_subset))

section Rows
variable (g : F.Comp P × F2) (e : Bool)

/-- The own window of a uniform common factor is the base and the positive half of the support. -/
theorem own_col (w : F.Col b) :
    ((F.arrays b P nm).G g e).own (.inr w) = F.base b P nm g.1 ∪ F.room b P nm g.1 e ∩ F.sign b true := rfl

/-- The own window of a keyed common factor is the base and its cut, as in Lemma 20.20(c). -/
theorem own_row (y : F.Row b) : ((F.arrays b P nm).G g e).own (.inl y) = F.base b P nm g.1 ∪
    F.room b P nm g.1 e ∩ F.sign b false ∩ F.named b P nm true (F.rowKind b y).succ (.inr (.inl (g, e, y))) := by
  have := room_subset_low (nm := nm) g.1 e
  rcases y with i | y
  · have := low_subset_lam i.2
    ext x
    simp only [arrays, rows, mem_union, mem_inter, mem_sdiff, mem_sign_false]
    grind
  · have := low_subset_lam y.2
    ext x
    simp only [arrays, rows, mem_union, mem_inter, mem_sdiff, mem_sign_false]
    grind

/-- Every own window contains the base. -/
theorem base_subset_own (y) : F.base b P nm g.1 ⊆ ((F.arrays b P nm).G g e).own y := by
  rcases y with (_ | _) | _ <;> exact subset_union_left

/-- Apart from the base, every own window lies in the support. -/
theorem own_subset (y) : ((F.arrays b P nm).G g e).own y ⊆ F.base b P nm g.1 ∪ F.room b P nm g.1 e := by
  rcases y with y | w
  · rw [own_row]; grind
  · rw [own_col]; grind

/-- Every common window contains the base and all of `low (b + 1)` outside the support. -/
theorem subset_common (y) :
    F.base b P nm g.1 ∪ F.Λ.low (b + 1) \ F.room b P nm g.1 e ⊆ ((F.arrays b P nm).G g e).common y := by
  have := disjoint_left.1 (disjoint_base_room (nm := nm) g.1 e)
  rcases y with (i | y) | _ | y
  · have := low_subset_lam i.2
    simp only [arrays, rows]; grind
  · have := low_subset_lam y.2
    have := low_subset_lam y.1.1.2
    simp only [arrays, rows]; grind
  · simp only [arrays, rows]; grind [mem_compl]
  · have := low_subset_lam y.1.2
    simp only [arrays, rows]; grind

/-- The common window of a share of type 0 contains an intersection of three sets, from a node, the bipartition and a
name. -/
theorem subset_common_input (i) : σ.la i.2.1 ∩ F.sign b false ∩
    F.named b P nm false 1 (.inr (.inl (g, e, .inl i))) ⊆ ((F.arrays b P nm).G g e).common (.inl (.inl i)) := by
  intro x
  simp only [arrays, rows, mem_union, mem_inter, mem_sdiff, mem_sign_false, mem_named_false]
  exact fun ⟨⟨h₁, h₂⟩, h₃⟩ => .inr ⟨⟨h₁, fun h => h₃ h.2⟩, fun h => h₂ h.2⟩

/-- The common window of a share of type 1 contains an intersection of five sets, from two nodes, the bipartition and
two names. -/
theorem subset_common_gate (y) : σ.la y.1.1.2.1 ∩ σ.la y.2.1 ∩ F.sign b false ∩
    F.named b P nm false 1 (.inr (.inl (g, e, .inl y.1.1))) ∩ F.named b P nm false 2 (.inr (.inl (g, e, .inr y))) ⊆
      ((F.arrays b P nm).G g e).common (.inl (.inr y)) := by
  intro x
  simp only [arrays, rows, mem_union, mem_inter, mem_sdiff, mem_sign_false, mem_named_false]
  exact fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ => .inr ⟨⟨⟨h₁, fun h => h₄ h.2⟩, h₂, fun h => h₅ h.2⟩, fun h => h₃ h.2⟩

/-- Outside `low (b + 1)`, the window of a uniform common factor contains the set of some node. -/
theorem exists_node_subset_common (w) :
    ∃ ν, σ.la ν ⊆ ((F.arrays b P nm).G g e).common (.inr w) ∪ F.Λ.low (b + 1) := by
  have := room_subset_low (nm := nm) g.1 e
  rcases w with _ | y
  · exact ⟨σ.root, by simp only [arrays, rows]; grind [mem_compl]⟩
  · refine ⟨y.1.2.1, ?_⟩
    change (F.cut b).lam y.1.2 ⊆ _
    simp only [arrays, rows]; grind

/-- Within `low (b + 1)`, the set of the nodes of a mask lies in the next smaller set of the filtration (Lemma
20.20(d)). -/
theorem maskNodes_inter_low (m : F.Mask b) : F.maskNodes b m ∩ F.Λ.low (b + 1) ⊆ F.Λ.low b :=
  (inter_subset_inter_right inter_subset_left).trans (F.Λ.la_inter_low_subset m.1.2)

/-- Outside `low (b + 1)`, the window of a mask contains the set of its nodes (Lemma 20.20(d)). -/
theorem maskNodes_subset (m) : F.maskNodes b m ⊆ ((F.arrays b P nm).G g e).mask m ∪ F.Λ.low (b + 1) := by
  have := room_subset_low (nm := nm) g.1 e
  have : σ.la m.1.1 ⊆ (F.cut b).leaf m.1 ∪ _ := F.Λ.la_subset m.1.2
  obtain ⟨f, _ | i⟩ := m
  · simp only [arrays, rows, maskNodes, Option.elim] at *; grind
  · have : σ.la i.2.1 = (F.cut b).lam i.2 := rfl
    simp only [arrays, rows, maskNodes, Option.elim] at *; grind

end Rows

/-- In the pad of a uniform common factor, a left factor is blind to the negative side of the name of its share, within
the set of its node. -/
theorem opened_zero (y : F.Opened b P) : (F.arrays b P nm).opened y 0 =
    ((F.arrays b P nm).G y.1 y.2.1).common (.inr y.2.2.1) ∪
      σ.la y.2.2.2.1 ∩ F.named b P nm false 3 (.inr (.inr y)) := by
  ext x
  change x ∈ _ ∪ σ.la y.2.2.2.1 \ F.named b P nm true 3 (.inr (.inr y)) ↔ _
  simp [mem_named_false]

/-- In the pad of a uniform common factor, a right factor is blind to the positive side of the name of its share, within
the set of its node. -/
theorem opened_one (y : F.Opened b P) : (F.arrays b P nm).opened y 1 =
    ((F.arrays b P nm).G y.1 y.2.1).common (.inr y.2.2.1) ∪
      σ.la y.2.2.2.1 ∩ F.named b P nm true 3 (.inr (.inr y)) := rfl

/-- **Lemma 20.23.** The row schemes of a stage satisfy the nesting conditions. -/
theorem good : (F.arrays b P nm).Good where
  base_left _ := subset_union_left
  left_common g y := .trans (union_subset_union_right (by simp only [room]; grind)) (subset_common g true y)
  base_own g e y := base_subset_own g (!e) y
  own_common g e y y' := (own_subset g (!e) y).trans (.trans (union_subset_union_right
    (subset_sdiff.2 ⟨room_subset_low .., disjoint_room ..⟩)) (subset_common g e y'))
  own_right g y j hj := by
    obtain rfl : j = g.1.1.1 := hj
    exact (own_subset g true y).trans (union_subset inter_subset_right (inter_subset_left.trans sdiff_subset))

/-- Both windows of a share contain the base, as in (20.8). -/
theorem base_subset_win (z a) : F.base b P nm (F.comp b P z) ⊆ F.win b P nm z a := by
  have common (g e y) := subset_union_left.trans (subset_common (nm := nm) g e y)
  rcases z with z | z <;> fin_cases a
  exacts [base_subset_own .., common .., subset_inter (base_subset_own ..) ((common ..).trans subset_union_left),
    (common ..).trans subset_union_left]

/-- A mask of the row F keeps the window of the component that is posted under it, as in (20.9). -/
theorem shrunk_subset_next (g m) : (F.shrunk b P nm).α g.1 ⊆ (F.next b P nm).α (.inl g, m) := subset_union_right

/-- The product left over from a share keeps the left window of the share, as in (20.9). -/
theorem win_subset_next (z m) : F.win b P nm z 0 ⊆ (F.next b P nm).α (.inr z, m) := by
  rcases z with z | z
  exacts [subset_union_right, inter_subset_inter_right subset_union_right]

/-- The product left over from a share has the right window of the share, as in (20.9). -/
theorem next_β (z) : (F.next b P nm).β (.inr z) = F.win b P nm z 1 := by rcases z with z | z <;> rfl

variable {τ : Share (F.next b P nm)} {Cl : Type} [Fintype Cl] {cls : P.O → Cl}

/-- The new shares of a stage have the windows `win`. -/
theorem share_win_inl (z) : (F.share b P nm τ cls).win (.inl z) = F.win b P nm z := by rcases z with z | z <;> rfl

end Pke.IndependentFactors.Fall
