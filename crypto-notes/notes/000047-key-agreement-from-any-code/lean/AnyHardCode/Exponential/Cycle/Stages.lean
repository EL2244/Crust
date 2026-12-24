import AnyHardCode.Exponential.Cycle.Orbits

/-! # Deriving a 3-cycle (Theorem 13.1)

Suppose that symmetries can make all the even permutations of the anchors and of one option from each cell, and that one
3-cycle can be made while any one point stays fixed. Then it can be made while all the points stay fixed. Each stage fixes
one point more.

Call a name *lost* if it is interchangeable with the others over the points `B`, but no longer once a point `s` is fixed as
well, and otherwise *kept*. As in Section 13.1, a stage shows in three steps that no name is lost. Each step uses that `s`
has fewer than `h²` images.

1. At most one name is lost (`Batches`, `TwoCycles`).
2. If a name is lost, then `s` has `h` images under symmetries that fix that name (`Pivot`, `Orbits`).
3. A lost name could be moved to `h` places, with `h` images for each, which is too many (`pivotKept`, in `Orbits`).

These files use the notions of `Setting`, `Claims`, `Conjugation` and `Generating`, which are best read in that order, and the
two ways of counting in `Images`. `Cosets` and `PartialMaps` supply the rules beneath them. Afterwards, `Sizes` bounds the cost
and `Ends` looks at the first and the last line. -/

noncomputable section
namespace AnyHardCode.Setting
open Complexity Equiv Equiv.Perm Finset

variable {c : ℕ} (S : Setting c) (B : Finset S.P) (p : S.P)

/-- The good names are good over `B`, and the pivot is good when any further point is fixed as well. -/
@[efficient] abbrev stage : Line F2 := S.goods B ⋏ ⋀ s, S.good (S.anchor .pivot) (insert s B)

/-- What holds for the pivot holds for every good name. -/
@[efficient] def likePivot (w : S.W) (real : w ∈ S.real) : S.stage B ⋏ S.good w B ⊢ ⋀ s, S.good w (insert s B) :=
  have apart := mem_real.1 real
  if same : S.anchor .pivot = w then (left ≫ right).cast rfl (by rw [same])
  else derive (anchors & _) & pivot & good =>
    have exchange := S.swapPair (by simp_all) ⟮S.goodAnchor .pivot ⟮anchors⟯, good⟯
    .all fun s => (S.extend s ⟮exchange⟯).lookUp pivot fun _ exchange pivot =>
      have reversed : S.cycle w (S.anchor (.parity false)) (S.anchor (.parity true)) (insert s B) :=
        S.pullBack (by simp [swap_apply_of_ne_of_ne, apart, apart.1.symm, apart.2.symm]) ⟮exchange, pivot⟯
      (S.inverse ⟮reversed⟯).cast (by rw [threeCycle_inv, ← threeCycle_rotate apart.1 apart.2 (by simp)])

/-! ## From kept to good -/

/-- At every point, either `(a b d)` holds, or `a` has a 3-cycle with the second pair of anchors `z`. -/
@[efficient] abbrev orSecondPair (a b d : Anchor) : Line F2 :=
  ⋀ s, S.cycle (S.anchor a) (S.anchor b) (S.anchor d) (insert s B) ⋎
    S.cycle (S.anchor a) (S.anchor (.z false true)) (S.anchor (.z false false)) (insert s B)

/-- Pulling this back along a symmetry that fixes that pair. -/
@[efficient] def rename {g : Perm S.W} {a' b' d' : Anchor} (a b d : Anchor)
    (names : (g (S.anchor a) = S.anchor a' ∧ g (S.anchor b) = S.anchor b' ∧ g (S.anchor d) = S.anchor d') ∧
      ∀ γ, g (S.anchor (.z false γ)) = S.anchor (.z false γ) := by simp [threeCycle, swap_apply_of_ne_of_ne]) :
    S.permutes g B ⋏ S.orSecondPair B a' b' d' ⊢ S.orSecondPair B a b d :=
  derive symmetry & known => .all fun s => (S.extend s ⟮symmetry⟯).lookUp known fun _ symmetry known => known.elim
    (fun cycle => .inl (S.pullBack (by simp [names]) ⟮symmetry, cycle⟯))
    (fun cycle => .inr (S.pullBack (by simp [names]) ⟮symmetry, cycle⟯))

/-- If the pivot is kept at every point, it is good there. For by symmetry, the only other possibility is that it and both
parity anchors have 3-cycles with one pair, and these generate the 3-cycle that we want. -/
@[efficient] def goodOfKept :
    S.anchors B ⋏ (⋀ s, S.kept none (S.anchor .pivot) (insert s B)) ⊢ ⋀ s, S.good (S.anchor .pivot) (insert s B) :=
  derive anchors & kept =>
    have kept : S.orSecondPair B .pivot (.z true true) (.z true false) :=
      kept.map fun _ kept => kept.map fun β cycle => cycle.cast (by cases β <;> rfl)
    have toFirstPair := S.times rfl ⟮S.goodAnchor (.z true false) ⟮anchors⟯, S.goodAnchor (.z true true) ⟮anchors⟯⟯
    have rotation := S.goodAnchor .pivot ⟮anchors⟯
    have first := S.rename B .pivot (.parity true) (.parity false) ⟮toFirstPair, kept⟯
    have second := S.rename B (.parity true) (.parity false) .pivot ⟮S.inverse ⟮rotation⟯, first⟯
    have third := S.rename B (.parity false) .pivot (.parity true) ⟮rotation, first⟯
    ((first.zip second).zip third).map fun _ => assume first & second & third =>
      first.elim id fun first =>
      second.elim (·.cast (by rw [cycle, ← threeCycle_rotate] <;> simp)) fun second =>
      third.elim (·.cast (by rw [cycle, threeCycle_rotate] <;> simp)) fun third =>
        S.times (swaps_mul_swaps (by simp)) ⟮S.swapPair ⟮second, third⟯, S.swapPair ⟮first, second⟯⟯

/-! ## The stages -/

/-- The first part of a stage: at most one name is lost, and each outer option can be exchanged with the pivot. -/
@[efficient] def beginStage : S.stage B ⊢ S.background (insert p B) ⋏ S.allCounted B p ∅ :=
  derive stage =>
    have anchors : S.anchors (insert p B) :=
      stage.left.left.map fun a good => (S.likePivot B _ (by simp [a.2]) ⟮stage, good⟯).at p
    have cells : ⋀ C, ⋁ o : S.Opt C, ⋀ s, S.good o.1 (insert s B) :=
      stage.left.right.map fun _ cell => cell.map fun o good => S.likePivot B o.1 (by simp) ⟮stage, good⟯
    have goods : S.goods (insert p B) := anchors & cells.map fun _ cell => cell.map fun _ good => good.at p
    have background : S.background (insert p B) := goods & .all fun κ => S.oneOfTwo κ (insert p B) ⟮goods⟯
    background & S.exchanges B p ⟮background, stage.right, .all fun m => cells.at ((false, m), .inr (true, true))⟯

/-- The last part, after the counts: no name is lost. -/
@[efficient] def endStage : S.background (insert p B) ⋏ S.allCounted B p univ ⊢ S.stage (insert p B) :=
  derive background & counted =>
    have goods := background.left
    goods & S.goodOfKept (insert p B) ⟮goods.left, .all fun s => S.pivotKept B p s ⟮background, counted⟯⟯

/-- **Proposition 13.4.** One stage. -/
@[efficient] def nextStage : S.stage B ⊢ S.stage (insert p B) := S.beginStage B p ≫ S.orbits B p ≫ S.endStage B p

/-- **Theorem 13.1.** -/
@[efficient] def deriveCycle : S.stage ∅ ⊢ S.good (S.anchor .pivot) univ :=
  (.induct S.stage univ fun B p _ => S.nextStage B p.1) ≫ left ≫ left ≫ S.goodAnchor .pivot

end AnyHardCode.Setting
