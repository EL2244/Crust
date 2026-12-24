import RelationGap.Complex.Tally
import RelationGap.Background.Covers.Lifting
import RelationGap.Background.FundamentalGroup.Basic

/-!
# Derivations that are hidden from homology

This is the idea of Section 2.1. Think of ι : W → K as the inclusion of the 1-skeleton, and of L as a subcomplex that
contains it. A *derivation* of one loop of W from another is a homotopy between them in K. It is *hidden* if, in every cover
of K, its tally shows nothing outside L. The loops that have a hidden derivation from the trivial loop form a normal
subgroup, and it contains [x, y] whenever x and y are trivial in K: what x and y add to the tally, their inverses take away.
-/

noncomputable section

open Set
open scoped commutatorElement

namespace RelationGap

variable {W K E : Type} [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace E] {ι : C(W, K)} {w : W}
  {γ γ' δ δ' ε : Path w w} {L : Set K} {p : C(E, K)} {H : C(I × I, E)}

/-- A homotopy in K between two loops of W. -/
abbrev Derivation (ι : C(W, K)) (γ δ : Path w w) : Type := (γ.map ι.continuous).Homotopy (δ.map ι.continuous)

namespace Derivation

/-- The homotopy, as a map from the square. -/
def square (D : Derivation ι γ δ) : C(I × I, K) := D.toContinuousMap

@[simp] theorem bottom (D : Derivation ι γ δ) (s : I) : D.square (0, s) = ι (γ s) := D.apply_zero s
@[simp] theorem top (D : Derivation ι γ δ) (s : I) : D.square (1, s) = ι (δ s) := D.apply_one s
@[simp] theorem left (D : Derivation ι γ δ) (t : I) : D.square (t, 0) = ι w := D.source t
@[simp] theorem right (D : Derivation ι γ δ) (t : I) : D.square (t, 1) = ι w := D.target t

/-! ## Putting derivations together -/

/-- One derivation after the other. -/
def stack (D : Derivation ι γ δ) (D' : Derivation ι δ ε) : Derivation ι γ ε := D.trans D'

/-- Two derivations side by side. -/
def beside (D : Derivation ι γ δ) (D' : Derivation ι γ' δ') : Derivation ι (γ.trans γ') (δ.trans δ') :=
  (D.hcomp D').cast (γ.map_trans γ' _).symm (δ.map_trans δ' _).symm

/-- The mirror image of a derivation. -/
def mirror (D : Derivation ι γ δ) : Derivation ι γ.symm δ.symm := D.symm₂

private theorem stack_apply (D : Derivation ι γ δ) (D' : Derivation ι δ ε) (t s : I) :
    (D.stack D').square (t, s) = (D.evalAt s).trans (D'.evalAt s) t := by
  rw [Path.trans_apply]; exact D.trans_apply D' (t, s)

theorem stack_lower (D : Derivation ι γ δ) (D' : Derivation ι δ ε) :
    (D.stack D').square.comp (rectangle 0 I.half 0 1) = D.square := by
  ext
  rw [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_zero_one, stack_apply, trans_first_half]; rfl

theorem stack_upper (D : Derivation ι γ δ) (D' : Derivation ι δ ε) :
    (D.stack D').square.comp (rectangle I.half 1 0 1) = D'.square := by
  ext
  rw [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_zero_one, stack_apply, trans_second_half]; rfl

theorem beside_left (D : Derivation ι γ δ) (D' : Derivation ι γ' δ') :
    (D.beside D').square.comp (rectangle 0 1 0 I.half) = D.square := by
  ext ⟨t, s⟩
  rw [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_zero_one]
  exact trans_first_half (D.eval t) (D'.eval t) s

theorem beside_right (D : Derivation ι γ δ) (D' : Derivation ι γ' δ') :
    (D.beside D').square.comp (rectangle 0 1 I.half 1) = D'.square := by
  ext ⟨t, s⟩
  rw [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_zero_one]
  exact trans_second_half (D.eval t) (D'.eval t) s

theorem mirror_reflect (D : Derivation ι γ δ) : D.mirror.square.comp (rectangle 0 1 1 0) = D.square :=
  ContinuousMap.ext fun _ => congrArg D.square (by ext <;> simp)

/-! ## Their tallies in a cover -/

variable (L) in
/-- Every lift of the derivation to a cover has tally zero, relative to the part of the cover over L. -/
def Hidden (D : Derivation ι γ δ) : Prop :=
  ∀ ⦃E : Type⦄ [TopologicalSpace E] ⦃p : C(E, K)⦄, IsCoveringMap p →
    ∀ H : C(I × I, E), p.comp H = D.square → tally (p ⁻¹' L) H = 0

/-- A piece of a lift is a lift of the piece. -/
theorem lift_piece {S S' : C(I × I, K)} {κ : C(I × I, I × I)} (hH : p.comp H = S) (hκ : S.comp κ = S') :
    p.comp (H.comp κ) = S' := hκ ▸ hH ▸ rfl

theorem mem_of_lift {S : C(I × I, K)} (hH : p.comp H = S) {q : I × I} (h : S q ∈ L) : H q ∈ p ⁻¹' L := by
  subst hH; exact h

theorem hidden_of_mem {D : Derivation ι γ δ} (h : ∀ q, D.square q ∈ L) : D.Hidden L := fun _ _ _ _ H hH =>
  (Submodule.Quotient.mk_eq_zero _).2 <| chainsIn_le_relBoundaries <|
    map_mem_chainsIn_of_forall (fun q => mem_of_lift hH (h q)) _

variable (hL : ∀ x, ι x ∈ L)
include hL

theorem framed (D : Derivation ι γ δ) (hH : p.comp H = D.square) : Framed (p ⁻¹' L) H := by
  constructor <;> exact fun _ => mem_of_lift hH (by simp [hL])

theorem tally_stack {D : Derivation ι γ δ} {D' : Derivation ι δ ε} (hH : p.comp H = (D.stack D').square) :
    tally (p ⁻¹' L) H =
      tally (p ⁻¹' L) (H.comp (rectangle 0 I.half 0 1)) + tally (p ⁻¹' L) (H.comp (rectangle I.half 1 0 1)) :=
  (framed hL _ hH).tally_cut_row fun s => mem_of_lift hH <|
    mem_of_eq_of_mem (by simpa using congr($(stack_lower D D') (1, s))) (hL (δ s))

theorem tally_beside {D : Derivation ι γ δ} {D' : Derivation ι γ' δ'} (hH : p.comp H = (D.beside D').square) :
    tally (p ⁻¹' L) H =
      tally (p ⁻¹' L) (H.comp (rectangle 0 1 0 I.half)) + tally (p ⁻¹' L) (H.comp (rectangle 0 1 I.half 1)) :=
  (framed hL _ hH).tally_cut_column fun t => mem_of_lift hH <|
    mem_of_eq_of_mem (by simpa using congr($(beside_left D D') (t, 1))) (hL w)

theorem Hidden.beside {D : Derivation ι γ δ} {D' : Derivation ι γ' δ'} (h : D.Hidden L) (h' : D'.Hidden L) :
    (D.beside D').Hidden L := fun _ _ _ hp H hH => by
  rw [tally_beside hL hH, h hp _ (lift_piece hH (beside_left D D')), h' hp _ (lift_piece hH (beside_right D D')),
    add_zero]

theorem Hidden.mirror {D : Derivation ι γ δ} (h : D.Hidden L) : D.mirror.Hidden L := fun _ _ _ hp H hH => by
  rw [(framed hL _ hH).tally_reflect, h hp _ (lift_piece hH D.mirror_reflect), neg_zero]

/-- A homotopy inside W is hidden. -/
theorem exists_hidden_of_eq (h : loopClass γ = loopClass δ) : ∃ D : Derivation ι γ δ, D.Hidden L :=
  ⟨(loopClass_eq_iff.1 h).some.map ι, hidden_of_mem fun _ => hL _⟩

/-- **A commutator hides its derivation.** The derivation of (xy)(yx)⁻¹ uses the disc for x and the disc for y twice each,
with opposite signs. In any cover both uses start from the same point, so they are the same lift, and they cancel. -/
theorem hidden_commutator (D : Derivation ι γ (.refl w)) (D' : Derivation ι γ' (.refl w)) :
    ((D.beside D').beside (D'.beside D).mirror).Hidden L := fun E _ p hp H hH => by
  have top (s : I) : H (1, s) = H (1, 0) :=
    DFunLike.congr_fun (hp.lift_unique (g := { toFun s := H (1, s) }) (g' := .const I (H (1, 0)))
      (by ext s; simp [← p.comp_apply H, hH]) 0 rfl) s
  obtain ⟨e, he⟩ : ∃ e, ∀ s, H (1, s) = e := ⟨_, top⟩
  have xy := lift_piece hH (beside_left _ _)
  have back := lift_piece hH (beside_right _ _)
  have yx := lift_piece back (mirror_reflect _)
  have same_x := hp.lift_unique ((lift_piece xy (beside_left D D')).trans (lift_piece yx (beside_right D' D)).symm)
    (1, 0) (by simp only [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_one, he])
  have same_y := hp.lift_unique ((lift_piece xy (beside_right D D')).trans (lift_piece yx (beside_left D' D)).symm)
    (1, 0) (by simp only [ContinuousMap.comp_apply, rectangle_apply, Icc.convexComb_one, he])
  rw [tally_beside hL hH, (framed hL _ back).tally_reflect, tally_beside hL xy, tally_beside hL yx, same_x, same_y]
  abel

end Derivation

/-! ## The loops that have a hidden derivation -/

variable (w) (hL : ∀ x, ι x ∈ L)

/-- The loops of W whose triviality in K has a hidden derivation. -/
def hiddenLoops : Subgroup (FundamentalGroup W w) where
  carrier := {g | ∃ (γ δ : Path w w) (D : Derivation ι γ δ), D.Hidden L ∧ loopClass γ = g ∧ loopClass δ = 1}
  one_mem' :=
    let ⟨D, h⟩ := Derivation.exists_hidden_of_eq (γ := .refl w) hL rfl
    ⟨_, _, D, h, loopClass_refl, loopClass_refl⟩
  mul_mem' := by
    rintro _ _ ⟨γ, δ, D, h, rfl, hδ⟩ ⟨γ', δ', D', h', rfl, hδ'⟩
    exact ⟨_, _, D.beside D', h.beside hL h', loopClass_trans γ γ', by rw [loopClass_trans, hδ, hδ', mul_one]⟩
  inv_mem' := by
    rintro _ ⟨γ, δ, D, h, rfl, hδ⟩
    exact ⟨_, _, D.mirror, h.mirror hL, loopClass_symm γ, by rw [loopClass_symm, hδ, inv_one]⟩

instance : (hiddenLoops w hL).Normal where
  conj_mem := by
    rintro _ ⟨γ, δ, D, h, rfl, hδ⟩ g
    obtain ⟨ε, rfl⟩ := loopClass_surjective g
    obtain ⟨C, hC⟩ := Derivation.exists_hidden_of_eq (γ := ε) hL rfl
    refine ⟨_, _, (C.beside D).beside C.mirror, (hC.beside hL h).beside hL (hC.mirror hL), ?_⟩
    simp only [loopClass_trans, loopClass_symm, hδ, mul_one, mul_inv_cancel, and_self]

variable {w}

theorem commutator_mem_hiddenLoops {x y : FundamentalGroup W w} (hx : FundamentalGroup.map ι w x = 1)
    (hy : FundamentalGroup.map ι w y = 1) : ⁅x, y⁆ ∈ hiddenLoops w hL := by
  obtain ⟨γ, rfl⟩ := loopClass_surjective x
  obtain ⟨γ', rfl⟩ := loopClass_surjective y
  have D : Derivation ι γ (.refl w) := (map_loopClass_eq_one.1 hx).some
  have D' : Derivation ι γ' (.refl w) := (map_loopClass_eq_one.1 hy).some
  refine ⟨_, _, _, D.hidden_commutator hL D', ?_, ?_⟩ <;> simp only [loopClass_trans, loopClass_symm] <;> group

end RelationGap
