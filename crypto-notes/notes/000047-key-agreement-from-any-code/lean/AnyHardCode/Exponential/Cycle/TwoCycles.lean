import AnyHardCode.Exponential.Cycle.Batches

/-! # At most one name is lost (Lemmas 13.7 and 13.8)

Two given triples of anchors can be moved onto the 3-cycles of `h` batches each. Two of these `h²` moves send `s` to the same
point, so one of the two triples has a 3-cycle that fixes `s`. It follows that of any two good names, one is *kept* when `s`
is fixed. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- Three ways to choose two disjoint pairs of anchors: the pairs `z`, the rows of `u`, and the columns of `u`. -/
def Anchor.pair : Option Bool → Bool → Bool → Anchor
  | none, β, γ => .z β γ
  | some true, β, γ => .u β γ
  | some false, β, γ => .u γ β

namespace Anchor
@[simp] theorem pair_inj : ∀ {κ β γ β' γ'}, pair κ β γ = pair κ β' γ' ↔ β = β' ∧ γ = γ' := by decide
@[simp] theorem pair_ne_parity : ∀ κ β γ δ, pair κ β γ ≠ parity δ := by decide
@[simp] theorem pair_ne_test : ∀ κ β γ δ, pair κ β γ ≠ test δ := by decide
@[simp] theorem test_ne_pair : ∀ κ β γ δ, test δ ≠ pair κ β γ := by decide
@[simp] theorem pair_ne_pivot : ∀ κ β γ, pair κ β γ ≠ pivot := by decide

@[ptime] theorem ptime_pair {α : Type} {e : α → Tree} {κ : α → Option Bool} {β γ : α → Bool} (hκ : PTime e κ) (hβ : PTime e β)
    (hγ : PTime e γ) : PTime e fun a => pair (κ a) (β a) (γ a) :=
  (PTime.of_finite fun x : Option Bool × Bool × Bool => pair x.1 x.2.1 x.2.2).subst (f := fun _ x => pair x.1 x.2.1 x.2.2)
    (hκ.pair (hβ.pair hγ))
end Anchor

open Equiv Equiv.Perm Finset
namespace Setting
variable {c : ℕ} (S : Setting c) (κ : Option Bool) (B : Finset S.P)

/-- The batch of a name, unless it is an anchor. -/
@[efficient] def batchOf (w : S.W) : Option (Bool × Fin S.h) := (S.role w).elim (fun _ => none) fun C => some C.1

@[simp] theorem batchOf_anchor (a : Anchor) : S.batchOf (S.anchor a) = none := by simp [batchOf]
@[simp] theorem batchOf_option {C : Cell S.h S.logH} (o : S.Opt C) : S.batchOf o.1 = some C.1 := by simp [batchOf]

/-- The 3-cycle of a test anchor with one of the two pairs. -/
@[efficient] abbrev testCycle (β : Bool) : Line F2 :=
  S.cycle (S.anchor (.test β)) (S.anchor (.pair κ β true)) (S.anchor (.pair κ β false)) B

/-- The permutation that moves these three anchors onto three options of a batch. -/
@[efficient] def onto (β : Bool) (m : Fin S.h) (x : Σ i, S.RowChoice (β, m) i) : Perm S.W :=
  swap (S.anchor (.test β)) x.2.first * swap (S.anchor (.pair κ β true)) x.2.second * swap (S.anchor (.pair κ β false)) x.2.last

/-- The 3-cycle of these three options. -/
@[efficient] abbrev movedCycle (β : Bool) (m : Fin S.h) (x : Σ i, S.RowChoice (β, m) i) : Line F2 :=
  S.cycle (S.onto κ β m x (S.anchor (.test β))) (S.onto κ β m x (S.anchor (.pair κ β true)))
    (S.onto κ β m x (S.anchor (.pair κ β false))) B

/-- Each batch of one side has a 3-cycle that fixes `s`, and the three anchors can be moved onto it. -/
@[efficient] abbrev reachable (β : Bool) (s : S.P) : Line F2 :=
  ⋀ m, ⋁ x, S.movedCycle κ (insert s B) β m x ⋏ S.claim (S.onto κ β m x) S.real B.diag

/-- This follows from Lemma 13.6, since the three options are good. -/
@[efficient] def reach (β : Bool) : S.goods B ⊢ ⋀ s, S.reachable κ B β s :=
  derive goods =>
    have anchors := goods.left
    have batches := Known.all fun m => S.batch (β, m) B ⟮goods⟯
    .all fun s => batches.map fun _ batch => (batch.at s).map fun _ => assume first & second & third & cycle =>
      have first := S.swapAnchor (.test β) ⟮anchors, first⟯
      have second := S.swapAnchor (.pair κ β true) ⟮anchors, second⟯
      have third := S.swapAnchor (.pair κ β false) ⟮anchors, third⟯
      cycle.cast (by simp [movedCycle, onto, swap_apply_of_ne_of_ne]) & S.afterSwap ⟮third, S.afterSwap ⟮second, first⟯⟯

/-- The anchors and options that belong to the side `true`. -/
@[efficient] def trueSide : Finset S.W := univ.filter fun w =>
  w = S.anchor (.test true) ∨ (∃ γ, w = S.anchor (.pair κ true γ)) ∨ ∃ m, S.batchOf w = some (true, m)

/-- The moves of the other side fix them. -/
theorem onto_false (m : Fin S.h) (x) (w) (hw : w ∈ S.trueSide κ) : w ∈ S.real ∧ S.onto κ false m x w = w := by
  rcases (mem_filter.1 hw).2 with rfl | ⟨γ, rfl⟩ | ⟨m', batch⟩
  · simp [onto, swap_apply_of_ne_of_ne]
  · simp [onto, swap_apply_of_ne_of_ne]
  · have notAnchor (a) : w ≠ S.anchor a := by rintro rfl; simp at batch
    have otherSide (slot) (o : S.Opt ((false, m), slot)) : w ≠ o.1 := by rintro rfl; simp at batch
    simp [onto, swap_apply_of_ne_of_ne, notAnchor, otherSide]

/-- The moves of their own side permute them. -/
theorem onto_true (m : Fin S.h) (x) (w) (hw : w ∈ S.trueSide κ) :
    w ∈ S.real ∧ S.onto κ true m x w ∈ S.trueSide κ := by
  refine ⟨mem_real.2 ?_, swap_mem ?_ ?_ (swap_mem ?_ ?_ (swap_mem ?_ ?_ hw))⟩
  · constructor <;> rintro rfl <;> simp [trueSide, eq_comm (a := Anchor.parity _)] at hw
  all_goals simp [trueSide]

/-- The batches of the side `false` give each point `h` images, unless their triple of anchors has its 3-cycle. -/
@[efficient] def firstCount (s : S.P) :
    S.reachable κ B false s ⊢ S.images S.h 1 (S.trueSide κ) s B (S.testCycle κ (insert s B) false) :=
  (inGate _ fun _ => inGate _ fun _ => inAnd (.refl _) (S.oneImage s _)) ≫
  S.count (S.onto κ false) (fun _ _ => S.anchor (.test false)) (fun _ _ => S.anchor (.pair κ false true))
    (fun _ _ => S.anchor (.pair κ false false)) (fun _ => S.real) ⟨one_pos, one_mul _⟩
    (fun m x => by simp +contextual [onto, swap_apply_of_ne_of_ne, eq_comm (a := m), -Subtype.forall])
    (S.onto_false κ) ⟨subset_rfl, subset_rfl⟩ fun _ _ => .refl _

/-- Each batch of the side `true` then gives `h` images of its own, which makes too many. -/
@[efficient] def secondCount (s : S.P) :
    (⋀ t, S.images S.h 1 (S.trueSide κ) t B (S.testCycle κ (insert t B) false)) ⋏ S.reachable κ B true s ⊢
      ⋁ β, S.testCycle κ (insert s B) β :=
  let Ψ := ⋁ β, S.testCycle κ (insert s B) β
  derive counts & batches =>
    have families : ⋀ m, ⋁ x, S.movedCycle κ (insert s B) true m x ⋏ S.images S.h (S.onto κ true m x) (S.trueSide κ) s B Ψ :=
      batches.map fun m batch => batch.map fun x => assume cycle & move => cycle &
        S.shift (fun w hw => ⟨(S.onto_true κ m x w hw).1, (S.onto_true κ m x w hw).2, rfl⟩)
          (fun _ => S.pullBack (by simp [onto, swap_apply_of_ne_of_ne]) ≫
            disjunct (S.testCycle κ (insert s B)) false) ⟮move, counts⟯
    have all : S.images (S.h * S.h) 1 ∅ s B Ψ :=
      S.count (S.onto κ true) (fun _ _ => S.anchor (.test true)) (fun _ _ => S.anchor (.pair κ true true))
        (fun _ _ => S.anchor (.pair κ true false)) (fun _ => S.trueSide κ) ⟨S.h_pos, rfl⟩
        (fun m x => by simp +contextual [onto, trueSide, swap_apply_of_ne_of_ne, eq_comm (a := m), -Subtype.forall])
        (by simp) ⟨subset_rfl, subset_rfl⟩ (fun _ _ => disjunct (S.testCycle κ (insert s B)) true) ⟮families⟯
    S.tooMany rfl ⟮all⟯

/-- **Lemma 13.7.** One of two given 3-cycles survives when a point is fixed. -/
@[efficient] def oneOfTwo : S.goods B ⊢ ⋀ s, ⋁ β, S.testCycle κ (insert s B) β :=
  derive goods =>
    have counts := (S.reach κ B false ⟮goods⟯).map fun t batches => S.firstCount κ B t ⟮batches⟯
    (S.reach κ B true ⟮goods⟯).map fun s batches => S.secondCount κ B s ⟮counts, batches⟯

/-! ## Kept names -/

/-- What the rest of a stage knows at all times. -/
@[efficient] abbrev background : Line F2 := S.goods B ⋏ ⋀ κ, ⋀ s, ⋁ β, S.testCycle κ (insert s B) β

/-- The name `w` is kept over `B`: it has a 3-cycle with one of the two pairs. -/
@[efficient] abbrev kept (w : S.W) (B : Finset S.P) : Line F2 :=
  ⋁ β, S.cycle w (S.anchor (.pair κ β true)) (S.anchor (.pair κ β false)) B

/-- `w` is the pivot or an option. -/
def Movable (w : S.W) : Prop := ∀ a, a ≠ Anchor.pivot → w ≠ S.anchor a ∧ S.anchor a ≠ w

@[simp] theorem movable_pivot : S.Movable (S.anchor .pivot) := fun _ h => by simp [h, h.symm]
@[simp] theorem movable_option {C : Cell S.h S.logH} (o : S.Opt C) : S.Movable o.1 := fun _ _ => by simp

/-- **Lemma 13.8.** Fixing one more point loses at most one of two good names. We move the two test anchors onto them. -/
@[efficient] def eitherKept (v w : S.W) (distinct : S.Movable v ∧ S.Movable w ∧ v ≠ w := by simp) :
    S.background B ⋏ S.good v B ⋏ S.good w B ⊢ ⋀ s, S.kept κ v (insert s B) ⋎ S.kept κ w (insert s B) :=
  have hv : ∀ a, a ≠ Anchor.pivot → v ≠ S.anchor a ∧ S.anchor a ≠ v := distinct.1
  have hw : ∀ a, a ≠ Anchor.pivot → w ≠ S.anchor a ∧ S.anchor a ≠ w := distinct.2.1
  derive (anchors & _) & tests & first & second =>
    have tests := tests.at κ
    have first := S.swapAnchor (.test true) (by simp [hv]) ⟮anchors, first⟯
    have second := S.swapAnchor (.test false) (by simp [hw]) ⟮anchors, second⟯
    have move := S.afterSwap (by simp [hv]) ⟮first, second⟯
    .all fun s => (S.extend s ⟮move⟯).lookUp tests fun _ move test => test.map fun β cycle =>
      have kept : S.kept κ (cond β v w) (insert s B) := .intro β <|
        S.pullBack (by cases β <;> simp [swap_apply_of_ne_of_ne, hv, hw, distinct.2.2.symm]) ⟮move, cycle⟯
      kept.cast (by cases β <;> rfl)

/-- Pulling back a kept name along a symmetry that fixes the pairs. -/
@[efficient] def pullKept {g : Perm S.W} {D : Finset S.W} {φ : Finset (S.P × S.P)} {v w : S.W} {B B' : Finset S.P}
    (names : (v ∈ D ∧ g v = w) ∧ ∀ β γ, S.anchor (.pair κ β γ) ∈ D ∧ g (S.anchor (.pair κ β γ)) = S.anchor (.pair κ β γ))
    (points : φ.image Prod.fst = B ∧ φ.image Prod.snd = B' := by simp [insert_comm]) :
    S.claim g D φ ⋏ S.kept κ w B' ⊢ S.kept κ v B :=
  usingIn _ fun β => S.pullBack ⟨names.1, names.2 β true, names.2 β false⟩ points

end Setting

end AnyHardCode
