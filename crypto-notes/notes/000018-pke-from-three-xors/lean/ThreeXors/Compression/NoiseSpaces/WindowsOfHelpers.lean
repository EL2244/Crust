import ThreeXors.Compression.NoiseSpaces.TermsInHalves

/-! # The windows of factor contents and helpers

Lemmas 24.47 and 24.48. The window of a factor content lies inside that of its main cofactor and the set of its option
(`contentWindow_subset`). Every window of a frame has an option inside it, so its intersection with the window of a main
cofactor contains a window of the space C. There are also helper tags inside the windows of frames and inside both
windows of a helper index for the inputs (`tagSet_halfOf_subset`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}
  {N : Sys w} {d : Leg w.p Nd C} {c : LCont w.p Nd C} {v : HelperIndex w.p Nd C} {l : Lane w.p} {a : Bool}

/-- The old part of a factor content is feasible. -/
theorem Sized.IsFactorContent.feasible_old {G : Sized w} (h : G.IsFactorContent c) : w.ground.Feasible (G.oldOf c).2 :=
  Datum.feasible_oldPart h.leg.isState h.opt

/-- The triple ς(v, k) of a helper index is an option for its helper. -/
theorem Sized.IsHelperIndex.isOpt (h : N.IsHelperIndex v) : N.IsOpt (v.frame N.me) (N.optOf v) :=
  ⟨rfl, h.cont.feasible_old, h.core⟩

theorem Sized.IsHelperIndex.isWin (h : N.IsHelperIndex v) : N.IsWin (v.frame N.me) (N.winOf v) := h.isOpt.isWin

/-- The variant of a noise factor's helpers avoids both frames of its noise product. -/
theorem Lane.avoids_sort {p : Consts} (c : Bool) (l : Lane p) (a : Bool) : Avoids c (l.sort c).1 (l.1.slot a) :=
  l.1.slot.avoids_type c a

namespace Sys

/-- Lemma 24.47: the window of a factor content contains its old part. -/
theorem oldOf_subset_contentWindow (c : LCont w.p Nd C) : w.ground.ztermSet (N.oldOf c) ⊆ N.contentWindow c :=
  Datum.oldPart_subset_moveSet.trans subset_union_left

/-- **Lemma 24.47.** The window of a factor content lies inside the window of its cofactor index and the set of its
option. -/
theorem contentWindow_subset (h : N.IsFactorContent c) : N.contentWindow c ⊆ N.cofactorWindow c.d ∩ N.optionSet c.ς :=
  union_subset ((Datum.moveSet_subset h.leg.isState h.opt).trans
      (inter_subset_inter_right (Datum.stateSet_prestate_subset_leg (mem_singleton_self _))))
    (inter_subset_inter half_inter_subset_cofactorWindow
      ((Ground.ztermSet_subset_winPairSet _ true).trans (Datum.win_subset_optionSet c.ς)))

/-- Both windows of a helper index contain the window of its factor content. -/
theorem contentWindow_subset_helperWindow (v : HelperIndex w.p Nd C) (a : Bool) :
    N.contentWindow v.c ⊆ N.helperWindow v a := by
  cases a <;> exact subset_union_left

/-- Lemma 24.48(b): in the upper zone, the halves are those of the helper name in the code c¹, cut by the factor
core. -/
theorem mem_helperHalf_upper {x} (hx : x ∉ w.σ.low) : x ∈ N.helperHalf v a ↔ x ∈ w.meet v.lam ∧
    x ∈ w.ground.highSet N.me a (v.helper N.me) (N.enc₃ v.toHName) := by
  cases a <;> simp [helperHalf, helperSet, Ground.coreSet, Datum.named, Ground.highSet, System.mem_coded, hx]

/-- In the lower zone, the halves are X(h, old(c)) and its complement. -/
theorem mem_helperHalf_lower {x} (hx : x ∈ w.σ.low) :
    x ∈ N.helperHalf v a ↔ (x ∈ N.named (v.helper N.me) (N.oldOf v.c) ↔ a = true) := by
  cases a <;> simp [helperHalf, helperSet, Ground.coreSet, hx]

/-- **Lemma 24.48(a).** The window w₀ contains the set of the option ς(v, k). -/
theorem optionSet_optOf_subset (v : HelperIndex w.p Nd C) : N.optionSet (N.optOf v) ⊆ N.helperWindow v false := by
  refine union_subset (union_subset ((oldOf_subset_contentWindow v.c).trans subset_union_left) fun x hx => ?_)
    fun x hx => ?_
  · exact mem_union_right _ ((mem_helperHalf_lower (mem_sdiff.1 hx).1).2 (by simpa using (mem_sdiff.1 hx).2))
  · rw [Ground.mem_ztermSet, Ground.coarse, Ground.meet_insert, mem_inter] at hx
    exact mem_union_right _ ((mem_helperHalf_upper (Ground.mem_zone_true.1 hx.1)).2
      ⟨hx.2.2, System.real_reg_subset_coded _ _ _ _ hx.2.1⟩)

/-- So it contains a coarse window of its frame. -/
theorem winOf_subset_helperWindow (v : HelperIndex w.p Nd C) :
    w.ground.winPairSet (N.winOf v) ⊆ N.helperWindow v false :=
  (Datum.win_subset_optionSet _).trans (optionSet_optOf_subset v)

/-- The half H₁ contains X(h, old(c)), and so every binding that is made from it. -/
theorem named_subset_helperHalf (v : HelperIndex w.p Nd C) :
    N.named (v.helper N.me) (N.oldOf v.c) ⊆ N.helperHalf v true :=
  fun _ hx => (mem_helperHalf_lower (mem_inter.1 (mem_inter.1 hx).1).1).2 (iff_of_true hx rfl)

@[simp] theorem tagSet_final (e φ) : N.tagSet l e (.final φ) = w.real φ :=
  (Ground.winPairSet_const {φ}).trans Ground.meet_singleton

/-- Lemma 24.48(c): an output grid of the other sheet is a helper tag of every noise factor. -/
theorem isFactorTag_final {φ} (h : w.ground.Terminal (!N.me) φ) : N.IsFactorTag l (.final φ) := ⟨rfl, h⟩

/-- It forms a factor content with every cofactor index. -/
theorem isFactorContent_final {φ} (hd : N.IsLeg d) (h : w.ground.Terminal (!N.me) φ) :
    N.IsFactorContent ⟨d, .final φ⟩ := ⟨hd, h⟩

/-- The window of this factor content lies inside that of the main cofactor and the grid. -/
theorem contentWindow_final_subset {φ} (hd : N.IsLeg d) (h : w.ground.Terminal (!N.me) φ) :
    N.contentWindow ⟨d, .final φ⟩ ⊆ N.cofactorWindow d ∩ w.real φ := contentWindow_subset (isFactorContent_final hd h)

@[simp] theorem tagSet_coarseOf (e) : N.tagSet l e (N.coarseOf v) = w.ground.winPairSet (N.winOf v) := rfl

/-- Lemma 24.48(d): the coarse window of a helper index is a helper tag of the noise factors whose frame is that
helper. -/
theorem isFactorTag_coarseOf (h : N.IsHelperIndex v) (e : l.frame = v.frame N.me) : N.IsFactorTag l (N.coarseOf v) :=
  ⟨rfl, e, h.core⟩

/-- The option of the helper index forms a factor content with their cofactor indices. -/
theorem isFactorContent_optOf (hd : N.IsLeg d) (h : N.IsHelperIndex v) (e : d.lane.frame = v.frame N.me) :
    N.IsFactorContent ⟨d, N.optOf v⟩ := ⟨hd, e ▸ h.isOpt⟩

/-- The window of this factor content lies inside that of the main cofactor and w₀. -/
theorem contentWindow_optOf_subset (hd : N.IsLeg d) (h : N.IsHelperIndex v) (e : d.lane.frame = v.frame N.me) :
    N.contentWindow ⟨d, N.optOf v⟩ ⊆ N.cofactorWindow d ∩ N.helperWindow v false :=
  (contentWindow_subset (isFactorContent_optOf hd h e)).trans (inter_subset_inter_left (optionSet_optOf_subset v))

/-- Lemma 24.48(e): the tags t^± of a helper index for the inputs are helper tags of its own noise factor. -/
theorem isFactorTag_halfOf (h : N.IsHelperIndex v) (e : v.e = false) (s : Bool) : N.IsFactorTag v.lane (N.halfOf v s) :=
  ⟨rfl, by simpa only [HName.helper, Lane.helper, e] using h.core⟩

/-- A helper name for the inputs has the empty tag, so its window w₁ contains the whole half. -/
theorem helperWindow_true_eq (h : N.IsHelperIndex v) (e : v.e = false) :
    N.helperWindow v true = N.contentWindow v.c ∪ N.helperHalf v true := by
  have : v.t = .none := by
    have := h.tag
    cases ht : v.t <;> simp_all [Ground.IsHTag, HName.helper, Lane.helper]
  have : N.tagSet v.lane v.e v.t = univ := this ▸ (Ground.winPairSet_const ∅).trans Ground.meet_empty
  rw [helperWindow, this, inter_univ]

/-- Lemma 24.48(e): t⁻ lies inside w₀, and t⁺ inside w₁. -/
theorem tagSet_halfOf_subset (h : N.IsHelperIndex v) (e : v.e = false) (s : Bool) :
    N.tagSet v.lane true (N.halfOf v s) ⊆ N.helperWindow v s := by
  have hh : v.helper N.me = ((v.lane.helper N.me true).1, false) := e ▸ rfl
  -- The tag lies in the half with its sign, by its literal of c⁰ in the lower zone and of c¹ in the upper zone.
  refine .trans (union_subset (fun x hx => ?_) fun x hx => ?_ : _ ⊆ N.helperHalf v s) ?_
  · rw [Ground.mem_ztermSet, halfOf, Ground.tagWin, Ground.meet_insert, Ground.meet_singleton, mem_inter, ← hh] at hx
    have := System.mem_coded.1 (System.real_reg_subset_coded _ _ _ _ hx.2.2)
    rw [mem_helperHalf_lower hx.1, Datum.named, mem_inter, mem_inter, System.mem_coded, this]
    exact and_iff_right ⟨hx.1, hx.2.1⟩
  · rw [Ground.mem_ztermSet, halfOf, Ground.tagWin, Ground.meet_insert, mem_inter, ← hh] at hx
    exact (mem_helperHalf_upper (Ground.mem_zone_true.1 hx.1)).2 ⟨hx.2.2, System.real_reg_subset_coded _ _ _ _ hx.2.1⟩
  · cases s
    exacts [subset_union_right, helperWindow_true_eq h e ▸ subset_union_right]

end Sys

end Pke.IndependentFactors.Noise
