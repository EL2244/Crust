import ThreeXors.IndependentFactors.CopyAndOpen.MergingCopiedProducts
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows

/-! # The windows of a copy are large

Definition 21.15 and Lemmas 21.16 and 21.17. The remainder of a copy lies on intersections of an old window with another
old window or with a large set (`Plan.rest_le`). The cross terms between merged copies lie on large windows
(`Plan.cross_le`). The proofs count the literals of a term whose set lies in the window. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X Ta Nm : Type} [DecidableEq X]

/-- Equation (21.1). A product of tables on two families of windows lies on the intersections of these windows. -/
theorem span_mul_le {p q r : Finset X → Prop} (h : ∀ W W', p W → q W' → r (W ∩ W')) : span p * span q ≤ span r := by
  simp only [span, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun W' hW' W hW => Bl_mul_le.trans (Bl_le_span (h W W' hW hW'))

/-- Multiplying by a table blind to `T` intersects every window with `T`. -/
theorem Bl_mul_le_span {p q : Finset X → Prop} {T : Finset X} {V : Keys.Sub X} (hV : V ≤ span q)
    (h : ∀ W, q W → p (T ∩ W)) : Bl T * V ≤ span p :=
  (mul_le_mul' (Bl_le_span (p := (T = ·)) rfl) hV).trans (span_mul_le (by rintro _ W rfl; exact h W))

omit [DecidableEq X] in
/-- A left factor lies on the windows of its components. -/
theorem Pairs.leftSpace_le (P : Pairs X) {o : P.O} {p : Finset X → Prop} (h : ∀ i, P.orgA i = o → p (P.α i)) :
    P.leftSpace o ≤ span p := iSup₂_le fun i hi => Bl_le_span (h i hi)

omit [DecidableEq X] in
/-- A right factor lies on the windows of its components. -/
theorem Pairs.rightSpace_le (P : Pairs X) {o : P.O} {p : Finset X → Prop} (h : ∀ j, P.orgB j = o → p (P.β j)) :
    P.rightSpace o ≤ span p := iSup₂_le fun j hj => Bl_le_span (h j hj)

variable [Fintype X] (σ : System Nd C X) {own own' : Lit Nd C → Prop} {c c' : ℕ} {T : PadTree X} {Z : Finset X}

/-- The literals of the pool `own` that the label `ω` satisfies. Two such pools for the same label never conflict. -/
abbrev Held (own : Lit Nd C → Prop) (ω : C.Label) : Lit Nd C → Prop := own ⊓ fun l => l.Holds ω

/-- The mask system is node-based, as in **Definition 21.15.** The set of each of its products contains the set of a
node, and so does the set of each of its masks within `Z`. -/
structure NodeBased (T : PadTree X) (Z : Finset X := univ) : Prop where
  lam : ∀ y, ∃ ν, σ.la ν ⊆ T.lam y
  leaf : ∀ f, ∃ ν, Z ∩ σ.la ν ⊆ T.leaf f

/-- The whole tree is node-based (Lemma 21.16(a)). -/
theorem nodeBased_padTree [Fintype Nd] (J : Type) [Fintype J] (lam : ℕ) : NodeBased σ (σ.padTree J σ.last lam) :=
  ⟨fun y => ⟨y.1, subset_rfl⟩, fun f => ⟨f.1, inter_subset_right.trans (σ.la_last f.2).subset⟩⟩

/-- The tree truncated at the middle depth is node-based in the upper zone (Lemma 21.16(a)). -/
theorem nodeBased_padTree_mid [Fintype Nd] (J : Type) [Fintype J] (lam : ℕ) :
    NodeBased σ (σ.padTree J σ.mid lam) (σ.zone .high) :=
  ⟨fun y => ⟨y.1, subset_rfl⟩, fun f => ⟨f.1, ((inter_comm ..).trans (σ.la_inter_high f.2)).subset⟩⟩

/-- **Definition 21.15:** the target is large in `Z` for the pool `own`. Each of its sets E₀, E₁, E₂ takes one literal,
and the difference of the sets of two auxiliary names takes three. -/
structure Target.Short (τ : Target X Ta Nm) (σ : System Nd C X) (own : Lit Nd C → Prop) (Z : Finset X := univ) :
    Prop where
  cell : ∀ a, Inside σ own 1 Z (τ.E a)
  pair : ∀ a n n', n ≠ n' → Inside σ own 3 Z ((τ.E a \ τ.g a n) ∩ τ.g a n')

/-- **Definition 21.15:** the target is signed. Besides being large, it has primary sets that take two literals, which
are satisfied by the label `ω a` of their side. Opposite primary sets of different names take three literals
together. -/
structure Target.Signed (τ : Target X Ta Nm) (σ : System Nd C X) (own : Lit Nd C → Prop) (ω : Fin 2 → C.Label) :
    Prop extends τ.Short σ own where
  side : ∀ x a, Inside σ (Held own (ω a)) 2 univ (τ.side x a)
  cross : ∀ x x', x ≠ x' → Inside σ own 3 univ (τ.side x 0 ∩ τ.side x' 1)

namespace Code
variable (κ : Code C)

/-- The label fits the code with the sign `s` (Definition 21.15). It lies in the primary part, and has the sign `s` at
every chunk of its own region in the primary region code. -/
def Fits (ω : C.Label) (s : Bool) : Prop :=
  ω.cell κ.part = some (κ.cell none) ∧ ∀ a, ω.half (κ.region none) (ω.area (κ.region none)) a = s

/-- The label with the region `j` in every region code, the sign `s` everywhere, and the parts `cell`. -/
def label (j : C.Area) (cell : C.Part → Option C.Cell) (s : Bool) : C.Label :=
  ⟨fun _ => j, fun _ _ _ => s, fun _ => s, cell⟩

/-- This label fits every code whose primary part it lies in. -/
theorem fits_label (j : C.Area) {cell : C.Part → Option C.Cell} (h : cell κ.part = some (κ.cell none)) (s : Bool) :
    κ.Fits (label j cell s) s := ⟨h, fun _ => rfl⟩

/-- A label that fits the code satisfies a term of two literals in every primary set with its sign (Lemma 21.16(b)). -/
theorem inside_named {ω : C.Label} {s : Bool} (h : κ.Fits ω s) (y : C.Area → C.Chunk) :
    Inside σ (Held κ.Own ω) 2 univ (κ.named σ s none y) := by
  refine ⟨_, (Fresh.singleton (l := κ.halfLit s none (ω.area (κ.region none)) (y (ω.area (κ.region none))))
    ⟨κ.own_halfLit .., rfl, h.2 _⟩).insert (l := κ.cellLit none)
    ⟨κ.own_cellLit _, by simpa [cellLit, Lit.Holds] using h.1⟩ (by simp [cellLit, halfLit, Lit.Clash]), ?_⟩
  rw [univ_inter, System.meet_insert]
  exact inter_subset_inter_left (meet_reg_subset_coded ..)

/-- The target of a code is large for the pool of the code (Lemma 21.16(b)). -/
theorem short_target : (κ.target σ).Short σ κ.Own where
  cell a := by simpa [Inside, target] using κ.exists_subset_cell σ (some a)
  pair a n n' h := by
    simpa [Inside, target, sdiff_named] using κ.exists_subset_named_inter σ false true (some a) h

/-- The target of a code is signed for any two labels that fit it with the signs − and + (Lemma 21.16(b)). -/
theorem signed_target {ω : Fin 2 → C.Label} (h₀ : κ.Fits (ω 0) false) (h₁ : κ.Fits (ω 1) true) :
    (κ.target σ).Signed σ κ.Own ω where
  toShort := κ.short_target σ
  side x a := by
    fin_cases a
    exacts [κ.inside_named σ h₀ x, κ.inside_named σ h₁ x]
  cross x x' h := by simpa [Inside, target, Target.side] using κ.exists_subset_named_inter σ false true none h

end Code

variable {σ}

namespace Inside
variable {B B' W W' : Finset X}

/-- In a node-based mask system, intersecting with the set of a product of a pad costs one literal. -/
theorem lam (h : Inside σ own c B W) (tree : NodeBased σ T Z) (y : T.Node) :
    Inside σ own (c + 1) B (W ∩ T.lam y) :=
  let ⟨ν, hν⟩ := tree.lam y
  (h.node ν).mono le_rfl le_rfl subset_rfl (inter_subset_inter_left hν)

/-- A window that is large outright meets one that is large in `B` in a set that is large in `B`, if their pools do not
conflict. -/
theorem univ_inter (h : Inside σ own c univ W) (h' : Inside σ own' c' B W') (apart : Apart own own') :
    Inside σ (own' ⊔ own) (c' + c) B (W ∩ W') := by
  rw [inter_comm]
  exact h'.inter (h.mono le_rfl le_rfl (subset_univ B) subset_rfl) apart.symm

/-- If a window is large outright, then its part in `B` is large in `B`. -/
theorem inter_left (h : Inside σ own c univ W) (B : Finset X) : Inside σ own c B (B ∩ W) :=
  let ⟨L, hL, sub⟩ := h
  ⟨L, hL, inter_subset_inter_left ((Finset.univ_inter _).ge.trans sub)⟩

/-- The window of a new factor takes two more literals than its side of the cut. -/
theorem pairWin {D : Finset X} {S : Fin 2 → Finset X} {a : Fin 2} (h : Inside σ own c B (S a)) (tree : NodeBased σ T Z)
    (y : T.Node × T.Node) : Inside σ own (c + 2) B (pairWin T D S y a) :=
  ((h.lam tree y.1).lam tree y.2).mono le_rfl le_rfl subset_rfl (by unfold IndependentFactors.pairWin; grind)

/-- The intersection of the windows of two new factors takes four more literals than the intersection of their sides. -/
theorem pairWin_inter {D D' : Finset X} {S S' : Fin 2 → Finset X} {a a' : Fin 2} (h : Inside σ own c B (S a ∩ S' a'))
    (tree : NodeBased σ T Z) (y y' : T.Node × T.Node) :
    Inside σ own (c + 4) B (IndependentFactors.pairWin T D S y a ∩ IndependentFactors.pairWin T D' S' y' a') :=
  ((((h.lam tree y.1).lam tree y.2).lam tree y'.1).lam tree y'.2).mono le_rfl le_rfl subset_rfl
    (by unfold IndependentFactors.pairWin; grind)

end Inside

/-- **Lemma 21.17(a).** The remainder of merged pads lies on windows that are large with five literals, even after they
are intersected with `E`. -/
theorem Merge.free_le {I : Type} (m : Merge T I) (tree : NodeBased σ T Z) (cell : Inside σ own 1 Z m.E)
    (pair : ∀ x x' : I × T.Node, x ≠ x' → Inside σ own 3 Z ((m.E \ m.G x.1 x.2) ∩ m.G x'.1 x'.2)) :
    m.free ≤ span fun W => Inside σ own 5 Z (m.E ∩ W) := by
  refine sup_le (iSup_le fun f => Bl_le_span ?_) (iSup₂_le fun x x' => iSup_le fun h => Bl_le_span ?_)
  · obtain ⟨ν, hν⟩ := tree.leaf f
    obtain ⟨L, hL, sub⟩ := cell.node ν
    exact ⟨L, hL.mono le_rfl (by omega), by grind⟩
  · exact (((pair x x' h).lam tree x.2).lam tree x'.2).mono le_rfl le_rfl subset_rfl (by grind)

namespace Plan
variable {P : Pairs X} {Cl : Type} [Fintype Cl] (π : Plan P T Cl Ta Nm) {p : Finset X → Prop} {o : P.O}

/-- Different products in the left pads of an origin have different names, and likewise in its right pads. -/
structure Named : Prop where
  left : ∀ i i' y y', P.orgA i = P.orgA i' → π.nameA i y = π.nameA i' y' → i = i' ∧ y = y'
  right : ∀ j j' y y', P.orgB j = P.orgB j' → π.nameB j y = π.nameB j' y' → j = j' ∧ y = y'

/-- **Lemma 21.17(b).** The remainder of a copy lies on windows of two sorts: a window of the origin meets an opposite
window of another origin in its class, or it meets a set that is large with at most six literals. -/
theorem rest_le (tree : NodeBased σ T Z) (named : π.Named) (short : (π.target o).Short σ own Z)
    (crossA : ∀ i j, P.orgA i ≠ o → π.cls (P.orgA i) = π.cls o → P.orgB j = o → p (P.α i ∩ P.β j))
    (crossB : ∀ i j, P.orgB j ≠ o → π.cls (P.orgB j) = π.cls o → P.orgA i = o → p (P.α i ∩ P.β j))
    (ownA : ∀ i W, P.orgA i = o → Inside σ own 6 Z W → p (W ∩ P.α i))
    (ownB : ∀ j W, P.orgB j = o → Inside σ own 5 Z W → p (W ∩ P.β j)) : π.copy.rest o ≤ span p := by
  -- The remainders r₁ and r₂ of the merged pads lie on large windows (Lemma 21.17(a)).
  have left := (π.left o).free_le tree (short.cell 1) fun x x' h => short.pair 1 _ _ fun e =>
    have := named.left _ _ _ _ (x.1.2.trans x'.1.2.symm) e
    h (Prod.ext (Subtype.ext this.1) this.2)
  have right := (π.right o).free_le tree (short.cell 2) fun x x' h => short.pair 2 _ _ fun e =>
    have := named.right _ _ _ _ (x.1.2.trans x'.1.2.symm) e
    h (Prod.ext (Subtype.ext this.1) this.2)
  -- The factor p₁ is blind to E₂ within the set of a node, so p₁r₂ takes one more literal than r₂.
  have first : π.first o ≤ span fun W => ∃ y, T.lam y ∩ (π.target o).E 2 ⊆ W :=
    iSup_le fun y => Bl_le_span ⟨y, subset_union_right⟩
  have fourth : π.first o * (π.right o).free ≤ span (Inside σ own 6 Z) :=
    (mul_le_mul' first right).trans (span_mul_le fun W W' ⟨y, hy⟩ h =>
      (h.lam tree y).mono le_rfl le_rfl subset_rfl (by simp only [Plan.right]; grind))
  -- The foreign parts lie on windows of other origins in the class.
  have foreignA : π.board.foreignSpace o (.inl (π.cls o)) ≤
      span fun W => ∃ i, P.orgA i ≠ o ∧ π.cls (P.orgA i) = π.cls o ∧ P.α i = W :=
    iSup₂_le fun o' h => iSup₂_le fun
      | .inl i, e => Bl_le_span ⟨i, i.2.symm ▸ h, i.2.symm ▸ Sum.inl.inj e, rfl⟩
      | .inr _, e => nomatch e
  have foreignB : π.board.foreignSpace o (.inr (π.cls o)) ≤
      span fun W => ∃ j, P.orgB j ≠ o ∧ π.cls (P.orgB j) = π.cls o ∧ P.β j = W :=
    iSup₂_le fun o' h => iSup₂_le fun
      | .inl _, e => nomatch e
      | .inr j, e => Bl_le_span ⟨j, j.2.symm ▸ h, j.2.symm ▸ Sum.inr.inj e, rfl⟩
  -- Each of these four is multiplied by a table on the origin's own windows.
  have spaceA := P.leftSpace_le (o := o) (p := fun W => ∃ i, P.orgA i = o ∧ P.α i = W) fun i hi => ⟨i, hi, rfl⟩
  have spaceB := P.rightSpace_le (o := o) (p := fun W => ∃ j, P.orgB j = o ∧ P.β j = W) fun j hj => ⟨j, hj, rfl⟩
  simp only [Submodule.sup_mul, sup_le_iff]
  refine ⟨⟨(mul_le_mul' foreignA spaceB).trans (span_mul_le ?_),
    (mul_le_mul' left spaceB).trans (span_mul_le ?_)⟩,
    (mul_le_mul' foreignB spaceA).trans (span_mul_le ?_),
    (mul_le_mul' fourth spaceA).trans (span_mul_le ?_)⟩
  · rintro _ _ ⟨i, h, h', rfl⟩ ⟨j, hj, rfl⟩
    exact crossA i j h h' hj
  · rintro W _ h ⟨j, hj, rfl⟩
    exact ownB j W hj (h.mono le_rfl le_rfl subset_rfl inter_subset_right)
  · rintro _ _ ⟨j, h, h', rfl⟩ ⟨i, hi, rfl⟩
    exact inter_comm (P.α i) _ ▸ crossB i j h h' hi
  · rintro W _ h ⟨i, hi, rfl⟩
    exact ownA i W hi h

omit [Fintype X] [DecidableEq X] in
/-- The left aggregate of a class lies on the left windows of that class. -/
theorem space_inl (c : Cl) : π.board.space (.inl c) = P.classSpace π.cls c :=
  le_antisymm (iSup₂_le fun _ i => iSup_le fun e => match i, e with
      | .inl i, e => le_iSup₂_of_le i.1 (i.2.symm ▸ Sum.inl.inj e) le_rfl)
    (iSup₂_le fun i e => le_iSup₂_of_le _ (.inl ⟨i, rfl⟩) (le_iSup_of_le (congrArg _ e) le_rfl))

omit [Fintype X] [DecidableEq X] in
/-- The right aggregate of a class lies on the right windows of that class. -/
theorem space_inr (c : Cl) : π.board.space (.inr c) = P.flip.classSpace π.cls c :=
  le_antisymm (iSup₂_le fun _ j => iSup_le fun e => match j, e with
      | .inr j, e => le_iSup₂_of_le j.1 ((congrArg π.cls j.2).trans (Sum.inr.inj e)) le_rfl)
    (iSup₂_le fun j e => le_iSup₂_of_le _ (.inr ⟨j, rfl⟩) (le_iSup_of_le (congrArg _ e) le_rfl))

omit [Fintype X] in
/-- The cofactor of a left aggregate lies on the right windows of the origin, and is zero for other classes. -/
theorem cof_inl_le (c : Cl) (h : ∀ j, P.orgB j = o → π.cls o = c → p (P.β j)) : π.copy.cof o (.inl c) ≤ span p := by
  simp only [Sum.elim_inl]
  split_ifs with e
  exacts [P.rightSpace_le fun j hj => h j hj e.symm, bot_le]

omit [Fintype X] in
/-- The cofactor of a right aggregate lies on the left windows of the origin, and is zero for other classes. -/
theorem cof_inr_le (c : Cl) (h : ∀ i, P.orgA i = o → π.cls o = c → p (P.α i)) : π.copy.cof o (.inr c) ≤ span p := by
  simp only [Sum.elim_inr]
  split_ifs with e
  exacts [P.leftSpace_le fun i hi => h i hi e.symm, bot_le]

omit [Fintype X] in
/-- The new factors respect the primary cut, whatever the origin name is. So these windows survive merging. -/
theorem pairWin_subset_out {Y : Finset X} (h : Y ⊆ π.D o) (y a) :
    pairWin T Y ((π.target o).side (π.ta o)) y a ⊆ π.copy.out o y a :=
  pairWin_mono h (Target.side_subset_marked _ _ _) y a

/-- If two origins have the same target and different origin names, then the new left windows of one meet the new right
windows of the other in large sets. -/
theorem inside_out_inter (tree : NodeBased σ T Z) {o' : P.O} (short : (π.target o).Short σ own Z)
    (same : π.target o' = π.target o) (ne : π.org o ≠ π.org o') (y y') :
    Inside σ own 7 Z (π.copy.out o y 0 ∩ π.copy.out o' y' 1) :=
  Inside.pairWin_inter (c := 3) ((short.pair 0 _ _ ne).mono le_rfl le_rfl subset_rfl
    (same ▸ inter_subset_inter subset_union_right subset_union_right)) tree y y'

/-- **Lemma 21.17(c).** If the origins of a group have one target and different origin names, then the cross terms of
their merged product lie on windows that are large with seven literals. -/
theorem cross_le {M : Type} (tgt : P.O → M) (t : M) {τ : Target X Ta Nm} (tree : NodeBased σ T Z)
    (short : τ.Short σ own Z) (same : ∀ o, tgt o = t → π.target o = τ) (inj : Set.InjOn π.org {o | tgt o = t}) :
    π.copy.cross tgt t ≤ span (Inside σ own 7 Z) :=
  iSup₂_le fun o ho => iSup₂_le fun o' ho' => iSup₂_le fun ne y => iSup_le fun y' => Bl_le_span
    (π.inside_out_inter tree (same o ho ▸ short) ((same o' ho').trans (same o ho).symm)
      (fun e => ne (inj ho ho' e)) y y')

end Plan

end Pke.IndependentFactors
