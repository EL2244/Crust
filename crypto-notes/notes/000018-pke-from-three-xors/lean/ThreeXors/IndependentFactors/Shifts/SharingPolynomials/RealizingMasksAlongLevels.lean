import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.InclusionsOfRowWindows
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RealizingOneMask

/-! # Realizing the split masks

Proposition 23.31. The submasks of `Stair.draw` have the classes, cofactor windows and spaces that their rows need
(`fit_twin`). So by induction on the height, pads and secure row schemes realize every split mask (`holds_draw`). Each
step multiplies the advantage by a bound on its index sets. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Stair

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Stair σ)
  {Cl : Type} (κ : ℕ × DrawRole → Cl)

section Classes
variable (b : ℕ)

/-- The classes of the heights up to `b` and the new classes are among those of the heights up to `b + 1`. -/
theorem union_range_subset : κ '' {i | i.1 ≤ b} ∪ .range (fun r => κ (b + 1, r)) ⊆ κ '' {i | i.1 ≤ b + 1} :=
  Set.union_subset (Set.image_mono fun _ h => Nat.le_succ_of_le h)
    (Set.range_subset_iff.2 fun _ => ⟨_, Nat.le_refl _, rfl⟩)

variable {κ b} (hκ : Set.InjOn κ {i | i.1 ≤ b + 1})
include hκ

/-- The five classes of one height are different. -/
theorem injective_level : Function.Injective fun r => κ (b + 1, r) := fun _ _ e =>
  congrArg Prod.snd (hκ (Nat.le_refl _) (Nat.le_refl _) e)

/-- The classes of one height differ from those of the smaller heights. -/
theorem disjoint_level : Disjoint (κ '' {i | i.1 ≤ b}) (.range fun r => κ (b + 1, r)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, hi, rfl⟩ ⟨r, e⟩
  obtain rfl := hκ (Nat.le_refl _) (Nat.le_succ_of_le hi) e
  exact Nat.not_succ_le_self b hi

end Classes

section Draw
variable (b : ℕ) (w be : Finset X) (nm : F.Pr b → C.Area → C.Chunk)

/-- A mask of height `b` uses only classes of the heights up to `b`. -/
theorem draw_cls : (F.draw κ b w be nm).cls ⊆ κ '' {i | i.1 ≤ b} := by
  cases b
  exacts [Set.singleton_subset_iff.2 ⟨_, Nat.le_refl _, rfl⟩, union_range_subset κ _]

theorem draw_cof : (F.draw κ b w be nm).cof = be := by cases b <;> rfl

/-- The piece ∗ has its window inside `w`, so the space of the mask contains all tables blind to `w` (Lemma
23.30(b)). -/
theorem draw_maskF_default : (F.draw κ b w be nm).maskF default ⊆ w := by
  cases b
  exacts [subset_rfl, union_subset inter_subset_left inter_subset_left]

/-- The class of a symbol does not depend on the windows or the names (Lemma 23.30(c)). -/
theorem draw_cl (ν : F.MaskSymbol b) : (F.draw κ b w be nm).sym.cl ν = κ (F.symbolRole b ν) := by
  induction b generalizing w be with
  | zero => rfl
  | succ b ih =>
    rcases ν with (⟨_ | _, _⟩ | _) | ν
    exacts [rfl, rfl, rfl, ih ..]

/-- Neither does the side of a share. -/
theorem draw_side : (F.draw κ b w be nm).side = F.side b := by
  induction b generalizing w be with
  | zero => exact funext nofun
  | succ b ih =>
    funext j
    rcases j with j | j
    exacts [rfl, congrArg (· + _) (congrFun (ih ..) j.2)]

/-- The windows F(ψ) of the pieces of a split mask, by a recursion that involves neither classes nor names. -/
noncomputable def maskWin : (b : ℕ) → (w be : Finset X) → F.Cp b → Finset X
  | 0, w, _, _ => w
  | b + 1, w, be, .inr (some m, c) =>
    maskWin b (w ∩ be ∪ w ∩ F.Λ.low (b + 1) ∪ F.maskNodes b m \ F.Λ.low (b + 1)) be c
  | b + 1, w, be, _ => w ∩ be ∪ w ∩ F.Λ.low (b + 1)

/-- The windows of the pieces, and so the space of a split mask, do not depend on the names (Lemma 23.30(b)). -/
theorem draw_maskF : (F.draw κ b w be nm).maskF = F.maskWin b w be := by
  induction b generalizing w be with
  | zero => rfl
  | succ b ih =>
    funext c
    rcases c with _ | ⟨_ | m, c⟩
    exacts [rfl, rfl, congrFun (ih ..) c]

/-- The submasks of Construction 23.29 suit their rows. -/
theorem fit_twin (nm : F.Prod b → C.Area → C.Chunk) (nm' : F.Child b → F.Pr b → C.Area → C.Chunk) :
    (F.twin b w be nm).Fit (fun c => F.draw κ b ((F.twin b w be nm).rowWin c.1 ∪ F.maskNodes b c.2 \ F.Λ.low (b + 1))
      ((F.twin b w be nm).rowCof c.1) (nm' c)) (κ '' {i | i.1 ≤ b}) where
  cls _ := F.draw_cls ..
  cof _ := (F.draw_cof ..).subset
  win c := ⟨default, (F.draw_maskF_default ..).trans <| union_subset subset_union_right <|
    (maskNodes_sdiff_subset _ c.2).trans subset_union_left⟩

/-- **Proposition 23.31.** Given pads and secure row schemes, a split mask of height `b` has a realization with the
advantage `M ^ b * (η + ε)`, where `M` bounds the submasks and columns of a step. -/
theorem holds_draw (hκ : Set.InjOn κ {i | i.1 ≤ b}) {idx idx' size s M : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (pad : F.full.Holds idx' size s ε)
    (law : ∀ b' < b, ∀ D Sg S, Disjoint D Sg → (rows (F.cut b') F.V F.Jx D Sg S).Holds idx s η)
    (few : ∀ b' < b, Fintype.card (F.Row b') + Fintype.card (F.Col b') + 1 ≤ 2 ^ idx)
    (child : ∀ b' < b, Fintype.card (F.Child b') + Fintype.card (F.Col b') + 1 ≤ M) :
    (F.draw κ b w be nm).Holds s (M ^ b * (η + ε)) := by
  induction b generalizing w be with
  | zero => exact (Draw.holds_base ..).mono le_rfl (by positivity)
  | succ b ih =>
    have lt {b'} (h : b' < b) := h.trans b.lt_succ_self
    -- both schemes are secure and the submasks are realized, so the step is
    have rows (e) : ((F.twin b w be fun x => nm (.inl x)).G e).Holds idx s η := by
      rw [twin_G]
      exact law b b.lt_succ_self _ _ _ disjoint_sdiff
    have step := Draw.Holds.step (F.good_twin b w be fun x => nm (.inl x))
      (F.fit_twin κ b w be _ fun c j => nm (.inr (c, j))) (injective_level hκ) (disjoint_level hκ) rows
      (few b b.lt_succ_self) pad fun c => ih _ _ _ (hκ.mono fun _ h => Nat.le_succ_of_le h) (fun _ h => law _ (lt h))
        (fun _ h => few _ (lt h)) fun _ h => child _ (lt h)
    refine step.mono le_rfl ?_
    -- each of its at most `M` losses is at most `M ^ b * (η + ε)`
    have hM : (Fintype.card (F.Child b) + Fintype.card (F.Col b) + 1 : ℝ) ≤ M := by
      exact_mod_cast child b b.lt_succ_self
    have one : (1 : ℝ) ≤ M ^ b := one_le_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) hM)
    calc _ ≤ (Fintype.card (F.Col b) + 1) * (1 * (η + ε)) + Fintype.card (F.Child b) * (M ^ b * (η + ε)) := by
          have : (0 : ℝ) ≤ Fintype.card (F.Col b) * η := by positivity
          linarith
      _ ≤ (Fintype.card (F.Col b) + 1) * (M ^ b * (η + ε)) + Fintype.card (F.Child b) * (M ^ b * (η + ε)) := by gcongr
      _ = (Fintype.card (F.Child b) + Fintype.card (F.Col b) + 1) * (M ^ b * (η + ε)) := by ring
      _ ≤ M * (M ^ b * (η + ε)) := by gcongr
      _ = _ := by ring

end Draw

/-- The split masks of Construction 23.33 suit their tasks. -/
theorem fit_top (n : ℕ) {O I I' : Type} (α : O → I → Finset X) (β : O → I' → Finset X)
    (nt : O × F.TopProd I → C.Area → C.Chunk) (nm : O → F.Task I I' → F.Pr n → C.Area → C.Chunk) :
    (F.top n α β nt).Fit (fun o c => F.draw κ n ((F.top n α β nt).first o c.1 ∩ β o c.2.1)
      ((F.top n α β nt).second o c.1) (nm o c)) (κ '' {i | i.1 ≤ n}) where
  cls _ _ := F.draw_cls ..
  cof _ _ := (F.draw_cof ..).subset
  win _ _ := ⟨default, F.draw_maskF_default ..⟩
  space _ _ _ _ := by rw [draw_maskF, draw_maskF]

end Pke.IndependentFactors.Stair
