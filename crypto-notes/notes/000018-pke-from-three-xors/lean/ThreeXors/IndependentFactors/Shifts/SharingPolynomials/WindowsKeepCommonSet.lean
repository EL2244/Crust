import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.InclusionsOfRowWindows

/-! # The sharing keeps the carrier

If all components of a shared product are blind to a set, its carrier, then so are its symbols, shares and posts
(`carried`). These are the inclusions for Y(o) in Theorem 23.35. For a split mask they are Lemma 23.30(b), proved by
induction on the height. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

section Carried
variable {X Cl Sy J Cp : Type} [Fintype X] [DecidableEq X] {Y : Finset X}

/-- The set `Y` lies in the windows of the symbols, pieces, shares and remainder of a split mask. -/
private structure Draw.Carried (D : Draw X Cl Sy J Cp) (Y : Finset X) : Prop where
  sym : ∀ ν, Y ⊆ D.sym.win ν
  mask : ∀ c, Y ⊆ D.maskF c
  fst : ∀ j c, Y ⊆ D.fstF j c
  snd : ∀ j, Y ⊆ D.snd j
  rest : ∀ F G, D.rest F G → Y ⊆ F

variable {T : PadTree X} {Name Col Mask : Type}

/-- A set that lies in all common windows lies in the window of P_ξ. -/
private theorem Rows.subset_firstWin {G : Rows X Name Col Mask} (h : ∀ y, Y ⊆ G.common y) (S x) :
    Y ⊆ G.firstWin T S x := by
  rcases x with y | x
  exacts [subset_univ _, (h _).trans subset_union_left]

omit [Fintype X] in
/-- The same for Q_ξ. -/
private theorem Rows.subset_second {G : Rows X Name Col Mask} (h : ∀ y, Y ⊆ G.common y) (S x) : Y ⊆ G.second T S x := by
  rcases x with y | x
  exacts [h _, (h _).trans subset_union_left]

/-- A step keeps any set that its rows, their cofactors and its submasks keep. -/
private theorem Draw.Carried.step [Inhabited Cp] {a : Twin T Name Col Mask} {κ : DrawRole → Cl} {A : Set Cl}
    {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} (win : ∀ r, Y ⊆ a.rowWin r) (cof : ∀ r, Y ⊆ a.rowCof r)
    (h : ∀ c, (D c).Carried Y) : (Draw.step a κ A D).Carried Y := by
  have row (r c) : Y ⊆ a.pieceWin D r c := by
    rcases c with _ | ⟨_ | m, c⟩
    exacts [win r, win r, (h _).mask c]
  have common (e y) : Y ⊆ (a.G e).common y := cof (some (e, y))
  refine ⟨?_, row none, ?_, ?_, ?_⟩
  · rintro ((⟨i, y⟩ | ⟨e, w, f⟩) | x)
    exacts [(win _).trans subset_union_right, (common ..).trans subset_union_left, (h _).sym _]
  · rintro (⟨e, x⟩ | x) c
    exacts [subset_inter (row ..) (Rows.subset_firstWin (common e) ..), (h _).fst ..]
  · rintro (⟨e, x⟩ | x)
    exacts [Rows.subset_second (common e) .., (h _).snd _]
  · rintro _ _ (⟨e, w, f, c, rfl, -⟩ | ⟨c, hc⟩)
    exacts [subset_inter (row ..) ((common ..).trans subset_union_left), (h c).rest _ _ hc]

/-- The sharing keeps the carriers if its split masks do. -/
private theorem Top.carried {O I I' Kd : Type} {a : Top T O I I' Name Col Mask} {κ : DrawRole → Cl} {A : Set Cl}
    {kind : Name ⊕ Col × T.Node → Kd} {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} {Y : O → Finset X}
    (good : a.Good) (hα : ∀ o i, Y o ⊆ (a.G o i).base) (hβ : ∀ o j, Y o ⊆ a.β o j)
    (h : ∀ o c, Y o ⊆ a.first o c.1 → Y o ⊆ a.second o c.1 → (D o c).Carried (Y o)) :
    (a.share D κ A kind).Carried Y := by
  have own (o i y) := (hα o i).trans (good.base_own o i y)
  have common (o i y) := (hα o i).trans (good.base_common o i y)
  have first (o x) : Y o ⊆ a.first o x := subset_inter (own ..) (Rows.subset_firstWin (common o _) ..)
  have second (o x) : Y o ⊆ a.second o x := Rows.subset_second (common o _) ..
  replace h (o c) := h o c (first ..) (second ..)
  refine ⟨?_, fun o j => (h o _).fst _, fun o j => (h o _).snd _, fun o c => (h o _).mask _, ?_, ?_⟩
  · rintro o (⟨i, m | y | x⟩ | x)
    exacts [(hα o i).trans subset_union_right, own .., (common ..).trans subset_union_left, (h o _).sym _]
  · rintro o o' j _ _ (⟨rfl, -, i, ⟨m, rfl⟩ | ⟨w, f, rfl⟩⟩ | ⟨x', x, -, -, rfl, -⟩)
    · exact inter_subset_left.trans (subset_inter ((hα _ i).trans subset_union_right) (hβ ..))
    · exact inter_subset_left.trans
        (subset_inter (subset_inter (own ..) ((common ..).trans subset_union_left)) (hβ ..))
    · rw [inter_comm]
      exact inter_subset_inter (subset_inter (first ..) (hβ ..)) (second ..)
  · rintro o o' _ _ (⟨rfl, c, hc⟩ | ⟨c, i, x, -, -, rfl, -⟩)
    · exact inter_subset_left.trans ((h _ c).rest _ _ hc)
    · rw [inter_comm]
      exact inter_subset_inter ((h ..).mask i) (second ..)

end Carried

namespace Stair

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Stair σ)
  {Cl : Type} (κ : ℕ × DrawRole → Cl)

/-- Lemma 23.30(b): a split mask keeps the intersection of its mask window and its cofactor window. -/
private theorem carried_draw {b : ℕ} {w be Y : Finset X} {nm : F.Pr b → C.Area → C.Chunk} (hw : Y ⊆ w)
    (hbe : Y ⊆ be) : (F.draw κ b w be nm).Carried Y := by
  induction b generalizing w be with
  | zero => exact ⟨fun _ => hw, fun _ => hw, nofun, nofun, fun _ _ h => h.1 ▸ subset_inter hw hbe⟩
  | succ b ih =>
    have win (r) := (subset_inter hw hbe).trans (base_subset_rowWin (nm := fun x => nm (.inl x)) r)
    have cof (r) := (subset_inter hw hbe).trans (base_subset_rowCof (nm := fun x => nm (.inl x)) r)
    exact Draw.Carried.step (κ := fun r => κ (b + 1, r)) (A := κ '' {i | i.1 ≤ b}) win cof fun c =>
      ih (w := _ ∪ F.maskNodes b c.2 \ F.Λ.low (b + 1)) (nm := fun j => nm (.inr (c, j)))
        ((win c.1).trans subset_union_left) (cof c.1)

/-- A set that lies in all windows of the data of an origin is a carrier of that origin. -/
theorem carried (n : ℕ) {O I I' : Type} (α : O → I → Finset X) (β : O → I' → Finset X)
    (nt : O × F.TopProd I → C.Area → C.Chunk) (nm : O × F.Out n I I' → C.Area → C.Chunk) {Y : O → Finset X}
    (hα : ∀ o i, Y o ⊆ α o i) (hβ : ∀ o j, Y o ⊆ β o j) : (F.share κ n α β nt nm).Carried Y := by
  unfold share
  refine Top.carried (F.good_top n α β nt) hα hβ fun _ _ first second => ?_
  exact F.carried_draw κ (subset_inter first (hβ ..)) second

end Stair

end Pke.IndependentFactors
