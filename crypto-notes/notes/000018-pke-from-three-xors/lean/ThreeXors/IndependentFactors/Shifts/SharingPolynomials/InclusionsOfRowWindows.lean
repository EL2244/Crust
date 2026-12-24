import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MasksAlongLevels

/-! # Inclusions between the windows of the row schemes

The inclusions of Lemmas 20.20, 23.28(a) and 23.30(a), for the schemes `Stair.law`. They give what the abstract
constructions assume of the two schemes of a step (`good_twin`) and of the schemes that hide the left factors
(`good_top`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Stair

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} {F : Stair σ}
  {x : X}

omit [Fintype Nd] in
/-- The two signs of a name give complementary sets. -/
theorem mem_coded_false {c y} : x ∈ σ.coded false c y ↔ x ∉ σ.coded true c y := by
  rw [← mem_compl, System.compl_coded]; rfl

section Law
variable {b : ℕ} {T : PadTree X} {D R : Finset X}
  {nm : RowName T F.V F.Jx ⊕ RowCol T F.V F.Jx × F.full.Node → C.Area → C.Chunk}

/-- The intersection of the sets of the nodes, at most two, in the index of a common factor. -/
def commonNodes {V Jx : Type} : RowName T V Jx ⊕ RowCol T V Jx → Finset X
  | .inl (.inl i) => T.lam i.2
  | .inl (.inr g) => T.lam g.1.1.2 ∩ T.lam g.2
  | .inr (.inl _) => univ
  | .inr (.inr g) => T.lam g.1.2

/-- The set of the node that limits the own window of an input or a gate. -/
def ownNode {V Jx : Type} : RowName T V Jx → Finset X := Sum.elim (fun i => T.lam i.2) fun g => T.lam g.2

omit [Fintype Nd] in
/-- A set that lies in all nodes lies in these intersections. -/
theorem subset_commonNodes {V Jx : Type} {U : Finset X} (h : ∀ ν, U ⊆ T.lam ν) (y : RowName T V Jx ⊕ RowCol T V Jx) :
    U ⊆ commonNodes y := by
  rcases y with (_ | _) | _ | _
  exacts [h _, subset_inter (h _) (h _), subset_univ _, h _]

/-- The own window of a column (Lemma 23.28(a)). -/
theorem own_col (w) : (F.law b T D R nm).own (.inr w) = D ∪ R ∩ F.sign b true := union_sdiff_self_eq_union

/-- The own window of an input or a gate (Lemma 20.20(a)). -/
theorem own_row (y) : (F.law b T D R nm).own (.inl y) = D ∪ ownNode y ∩ (R ∩ F.sign b false ∩
    σ.coded true (F.code b (kind (Y := Empty) (.inl y)).succ) (nm (.inl y))) := by
  rcases y with i | y <;> ext x <;>
    simp only [law, rows, ownNode, Sum.elim_inl, Sum.elim_inr, mem_union, mem_inter, mem_sdiff,
      Fall.mem_sign_false] <;> grind

theorem base_subset_own (y) : D ⊆ (F.law b T D R nm).own y := by
  rcases y with (_ | _) | _ <;> exact subset_union_left

/-- Beyond the base, an own window stays inside the support `R`. -/
theorem own_subset (y) : (F.law b T D R nm).own y ⊆ D ∪ R := by
  rcases y with y | w
  · rw [own_row]; grind
  · rw [own_col]; grind

theorem base_subset_common (y) : D ⊆ (F.law b T D R nm).common y := by
  rcases y with (_ | _) | _ | _
  exacts [subset_union_left, subset_union_left, subset_compl_iff_disjoint_right.2 disjoint_sdiff, subset_union_left]

/-- Outside the support `R`, a common window contains the set of its nodes (Lemma 20.20(b)). -/
theorem commonNodes_sdiff_subset (y) : commonNodes y \ R ⊆ (F.law b T D R nm).common y := by
  rcases y with (_ | _) | _ | _ <;> simp only [law, rows, commonNodes] <;> grind [mem_compl]

/-- Outside the support `R`, a mask window contains the intersection of the sets of its leaf and its node. -/
theorem sdiff_subset_mask (m) :
    (T.leaf m.1 ∩ m.2.elim univ fun i => T.lam i.2) \ R ⊆ (F.law b T D R nm).mask m := by
  obtain ⟨f, _ | i⟩ := m <;> simp only [law, rows, Option.elim] <;> grind

/-- A set in the common window of an input that does not depend on the support. This and the next three inclusions give
Lemma 23.28(c). -/
theorem subset_common_input (i) : T.lam i.2 ∩ F.sign b false ∩ σ.coded false (F.code b 1) (nm (.inl (.inl i))) ⊆
    (F.law b T D R nm).common (.inl (.inl i)) := by
  intro x
  simp only [law, rows, mem_union, mem_inter, mem_sdiff, Fall.mem_sign_false, mem_coded_false]
  exact fun ⟨⟨h₁, h₂⟩, h₃⟩ => .inr ⟨⟨h₁, fun h => h₃ h.2⟩, fun h => h₂ h.1.2⟩

/-- The same for a gate. -/
theorem subset_common_gate (g) : T.lam g.1.1.2 ∩ T.lam g.2 ∩ F.sign b false ∩
    σ.coded false (F.code b 1) (nm (.inl (.inl g.1.1))) ∩ σ.coded false (F.code b 2) (nm (.inl (.inr g))) ⊆
      (F.law b T D R nm).common (.inl (.inr g)) := by
  intro x
  simp only [law, rows, mem_union, mem_inter, mem_sdiff, Fall.mem_sign_false, mem_coded_false]
  exact fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ => .inr ⟨⟨⟨h₁, fun h => h₄ h.2⟩, h₂, fun h => h₅ h.2⟩, fun h => h₃ h.1.2⟩

/-- The same for the column of a wire. -/
theorem subset_common_wire (v) : F.sign b false ⊆ (F.law b T D R nm).common (.inr (.inl v)) := by
  intro x
  simp only [law, rows, mem_compl, mem_inter, mem_sdiff, Fall.mem_sign_false]
  exact fun h₁ h => h₁ h.1.2

/-- The same for the column of a gate. -/
theorem subset_common_gateCol (g) : T.lam g.1.2 ∩ F.sign b false ∩
    σ.coded false (F.code b 1) (nm (.inl (.inl g.1))) ⊆ (F.law b T D R nm).common (.inr (.inr g)) :=
  subset_common_input g.1

end Law

section Twin
variable {b : ℕ} {w be : Finset X} {nm : F.Prod b → C.Area → C.Chunk}

omit [Fintype Nd] in
theorem room_subset_low (e : Bool) : F.room b w be e ⊆ F.Λ.low (b + 1) := by simp only [room]; grind

omit [Fintype Nd] in
theorem room_subset_staircase (e : Bool) : F.room b w be e ⊆ F.staircase := by simp only [room]; grind

omit [Fintype Nd] in
theorem room_true_subset : F.room b w be true ⊆ be \ w := by simp only [room]; grind

omit [Fintype Nd] in
/-- The supports of the two schemes are disjoint. -/
theorem disjoint_room (e : Bool) : Disjoint (F.room b w be (!e)) (F.room b w be e) :=
  (disjoint_compl_left (a := F.split b e)).mono
    (inter_subset_right.trans (System.compl_coded ..).ge) inter_subset_right

/-- The two schemes of a step, unfolded. -/
theorem twin_G (e) : (F.twin b w be nm).G e = F.law b (F.cut b) (w ∩ be) (F.room b w be e) fun x => nm (e, x) := rfl

theorem rowWin_some (e y) : (F.twin b w be nm).rowWin (some (e, y)) =
    (F.law b (F.cut b) (w ∩ be) (F.room b w be e) fun x => nm (e, x)).own y := rfl

theorem rowCof_some (e y) : (F.twin b w be nm).rowCof (some (e, y)) =
    (F.law b (F.cut b) (w ∩ be) (F.room b w be e) fun x => nm (e, x)).common y := rfl

/-- Every common window contains the base and all of `low (b + 1)` outside the support (Lemma 20.20(c)). -/
theorem subset_twin_common (e y) :
    w ∩ be ∪ F.Λ.low (b + 1) \ F.room b w be e ⊆ ((F.twin b w be nm).G e).common y := by
  rw [twin_G]
  exact union_subset (base_subset_common y) <|
    (sdiff_subset_sdiff_left _ (subset_commonNodes Fall.low_subset_lam y)).trans (commonNodes_sdiff_subset y)

/-- The window of every row contains `w ∩ be`. -/
theorem base_subset_rowWin (r) : w ∩ be ⊆ (F.twin b w be nm).rowWin r := by
  rcases r with _ | ⟨e, y⟩
  · exact subset_union_left
  · rw [rowWin_some]; exact base_subset_own y

/-- The cofactor window of every row contains `w ∩ be`. -/
theorem base_subset_rowCof (r) : w ∩ be ⊆ (F.twin b w be nm).rowCof r := by
  rcases r with _ | ⟨e, y⟩
  · exact inter_subset_right
  · rw [rowCof_some]; exact base_subset_common y

/-- Outside `low (b + 1)`, a mask window contains the set of its nodes (Lemma 20.20(d)). -/
theorem maskNodes_sdiff_subset (e m) : F.maskNodes b m \ F.Λ.low (b + 1) ⊆ ((F.twin b w be nm).G e).mask m := by
  rw [twin_G]
  refine .trans ?_ (sdiff_subset_mask m)
  have := room_subset_low (F := F) (b := b) (w := w) (be := be) e
  have : σ.la m.1.1 \ _ ⊆ (F.cut b).leaf m.1 := F.Λ.la_sdiff_low_subset m.1.2
  change (σ.la m.1.1 ∩ m.2.elim univ fun i => (F.cut b).lam i.2) \ _ ⊆ _
  grind

variable (F b w be nm) in
/-- Lemma 23.30(a): the two schemes of a step have the required inclusions, because their supports are disjoint parts of
`low (b + 1)`. -/
theorem good_twin : (F.twin b w be nm).Good where
  base_left := subset_union_left
  left_common y := .trans (union_subset_union_right (by
    have := room_true_subset (F := F) (b := b) (w := w) (be := be); grind)) (subset_twin_common true y)
  base_own e y := base_subset_rowWin (nm := nm) (some (!e, y))
  own_common e y y' := by
    refine .trans ?_ (subset_twin_common e y')
    rw [twin_G]
    exact (own_subset y).trans (union_subset_union_right (subset_sdiff.2 ⟨room_subset_low _, disjoint_room _⟩))
  own_cof y := by
    rw [twin_G]
    exact (own_subset y).trans (union_subset inter_subset_right (room_true_subset.trans sdiff_subset))

end Twin

section Top
variable {n : ℕ} {O I I' : Type} {α : O → I → Finset X} {β : O → I' → Finset X}
  {nt : O × F.TopProd I → C.Area → C.Chunk}

/-- The scheme of a left component, unfolded. -/
theorem top_G (o i) : (F.top n α β nt).G o i = F.law n F.full (α o i) F.staircase fun x => nt (o, i, x) := rfl

variable (F n α β nt) in
/-- The schemes of the left components have the required inclusions. -/
theorem good_top : (F.top n α β nt).Good where
  base_own o i := by rw [top_G]; exact base_subset_own
  base_common o i := by rw [top_G]; exact base_subset_common

end Top

end Pke.IndependentFactors.Stair
