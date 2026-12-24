import ThreeXors.Compression.NoiseSpaces.SetsContainingBaseTerms

/-! # The noise is thin

Proposition 24.54. A product of two spaces lies in a third if this holds for every pair of their windows. The main case
is the product of two noise factors (`range_mul`). Two windows with different names overlap in their halves. Two windows
with the same name have disjoint halves, so it is up to the carrier, cut by a frame on each side, to provide the
overlap. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise.Sys

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}
  {N N' : Sys w} {l : Lane w.p} {g : Frame}

section
variable {T : Finset X}

/-- A table that is blind to the window of a factor content lies in the space C. -/
theorem Bl_le_C {c} (h : N.IsFactorContent c) (hT : N.contentWindow c ⊆ T) : Bl T ≤ N.space (.C c.lane) :=
  Bl_le_space (s := .C _) (o := .cont c) ⟨h, rfl⟩ hT

/-- A table that is blind to an output grid of the design's own sheet lies in the space S. -/
theorem Bl_le_S {ψ} (h : w.ground.Terminal N.me ψ) (hT : w.real ψ ⊆ T) : Bl T ≤ N.space .S :=
  Bl_le_space (s := .S) (o := .atom ψ) h hT

end

/-- The space M of a frame is spanned by its space H and the tables blind to an output grid of the other sheet. -/
theorem space_M (g : Frame) :
    N.space (.M g) = (⨆ (φ) (_ : w.ground.Terminal (!N.me) φ), Bl (w.real φ)) ⊔ N.space (.H g) := by
  refine le_antisymm (space_le.2 fun o ho => ?_) (sup_le (iSup₂_le fun φ hφ => ?_) (space_le.2 fun o ho => ?_))
  · cases o with
    | atom φ => exact le_sup_of_le_left (le_iSup₂_of_le φ ho le_rfl)
    | helper a v => exact le_sup_of_le_right (Bl_le_space (s := .H g) (o := .helper a v) ho Subset.rfl)
    | _ => exact ho.elim
  · exact Bl_le_space (s := .M g) (o := .atom φ) hφ Subset.rfl
  · cases o with
    | helper a v => exact Bl_le_space (s := .M g) (o := .helper a v) ho Subset.rfl
    | _ => exact ho.elim

theorem space_S : N.space .S = ⨆ (φ) (_ : w.ground.Terminal N.me φ), Bl (w.real φ) := by
  refine le_antisymm (space_le.2 fun o ho => ?_)
    (iSup₂_le fun φ hφ => Bl_le_S hφ Subset.rfl)
  cases o with
  | atom φ => exact le_iSup₂_of_le φ ho le_rfl
  | _ => exact ho.elim

theorem space_P : N.space .P = ⨆ θ ∈ N.PP, Bl (w.meet θ) := by
  refine le_antisymm (space_le.2 fun o ho => ?_)
    (iSup₂_le fun θ hθ => Bl_le_space (s := .P) (o := .set θ) hθ Subset.rfl)
  cases o with
  | set θ => exact le_iSup₂_of_le θ ho le_rfl
  | _ => exact ho.elim

/-- The space M of a frame is the space S' + H that the noise specification prescribes, if `N'` is a design of the other
sheet. -/
theorem chart_M (h : N'.me = !N.me) (g : Frame) : N.chart.M N'.chart g = N.space (.M g) := by
  rw [space_M, ← h, ← space_S]
  rfl

/-- The space H of a frame is zero unless the frame is a helper of this sheet. -/
theorem space_H_eq_bot (h : ∀ k, g ≠ some (N.me, k)) : N.space (.H g) = ⊥ := by
  refine eq_bot_iff.2 (space_le.2 fun o ho => ?_)
  cases o with
  | helper a v => exact absurd ho.2.2.symm (h _)
  | _ => exact ho.elim

/-- Lemma 24.48(a): every window of a frame contains a coarse window. -/
theorem exists_isWin_subset {o} (h : N.IsIdx (.M g) o) :
    ∃ W, N.IsWin g W ∧ w.ground.winPairSet W ⊆ N.indexWindow o := by
  cases o with
  | atom φ => exact ⟨_, .final g φ h, (Ground.winPairSet_const _).subset.trans Ground.meet_singleton.subset⟩
  | helper a v =>
    obtain ⟨rfl, hv, rfl⟩ := h
    exact ⟨_, hv.isWin, winOf_subset_helperWindow v⟩
  | _ => exact h.elim

/-- To bound a product of two spaces, it is enough to look at the intersections of their windows. -/
theorem space_mul_le {s s'} {V : Keys.Sub X}
    (h : ∀ o o', N.IsIdx s o → N.IsIdx s' o' → Bl (N.indexWindow o ∩ N.indexWindow o') ≤ V) :
    N.space s * N.space s' ≤ V := by
  simp only [space, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun o' ho' o ho => Bl_mul_le.trans (h o o' ho ho')

/-- In the upper zone, the window of a factor content contains the tagged half, cut by the coarse window of the
option. -/
theorem mem_contentWindow {c : LCont w.p Nd C} {x} (hx : x ∈ w.ground.zone true)
    (h : x ∈ N.half c.d ∩ c.d.ϑ.set w.σ) (h' : x ∈ w.meet (w.ground.win N.me c.ς true)) :
    x ∈ N.contentWindow c :=
  mem_union_right _ (mem_inter.2 ⟨h, Ground.mem_ztermSet.2 ⟨hx, h'⟩⟩)

/-- Base terms of the two factors of a noise product have a thick intersection. -/
private theorem thick_base_base {π : Plane w.p} {β β'} (h : N.IsIdx (.B (π, false)) (.base β))
    (h' : N.IsIdx (.B (π, true)) (.base β')) : w.ground.Thick (N.indexWindow (.base β) ∩ N.indexWindow (.base β')) := by
  have := N.feasible_upper (S := fun _ => False) Ground.real_empty (.inl rfl) (.inl rfl) (.inl rfl) h h' (by simp)
    (Set.mem_insert _ _) .empty
  exact (Ground.Feasible.thick (t := (true, β ∪ β')) (by simpa using this)).mono
    (subset_inter (Ground.ztermSet_antitone subset_union_left) (Ground.ztermSet_antitone subset_union_right))

/-- So do a base term and a factor content of the same noise product. They meet inside the half. -/
private theorem thick_base_content {β a} {c : LCont w.p Nd C} (h : N.IsIdx (.B (c.d.y.plane, a)) (.base β))
    (hc : N.IsFactorContent c) : w.ground.Thick (N.indexWindow (.base β) ∩ N.contentWindow c) := by
  have hY := Datum.isState_base (p := N.toDatum) (g := fun _ => c.lane.frame) h (real_inside hc.leg)
    fun _ => c.d.y.plane.slot.avoids_type N.me c.d.a
  have hW := hc.opt.isWin
  refine (Ground.Feasible.thick (t := ZTerm.cut (true, β ∪ N.inside c.d) (w.ground.win N.me c.ς))
    (hY.feasible_cut (a := false) (.inl ⟨rfl, hW⟩))).mono fun x hx => ?_
  simp only [ZTerm.cut, Ground.mem_ztermSet, World.ground_meet, World.meet_union, mem_inter] at hx
  exact mem_inter.2 ⟨Ground.mem_ztermSet.2 ⟨hx.1, hx.2.1.1⟩,
    mem_contentWindow hx.1 (meet_inside_subset_half hx.2.1.2) hx.2.2⟩

/-- So do factor contents of its two factors: in the sets of their moves if they have the same name, and between their
halves otherwise. -/
private theorem thick_content_content {π : Plane w.p} {c c' : LCont w.p Nd C} (h : N.IsFactorContent c)
    (h' : N.IsFactorContent c') (e : c.lane = (π, false)) (e' : c'.lane = (π, true)) :
    w.ground.Thick (N.contentWindow c ∩ N.contentWindow c') := by
  obtain ⟨⟨y, a, K, ϑ⟩, ς⟩ := c
  obtain ⟨⟨y', a', K', ϑ'⟩, ς'⟩ := c'
  obtain ⟨rfl, rfl⟩ : y.plane = π ∧ a = false := Prod.mk.inj e
  obtain ⟨e₁, rfl⟩ : y'.plane = y.plane ∧ a' = true := Prod.mk.inj e'
  have opt' : N.IsOpt (y.plane.slot true) ς' := e₁ ▸ h'.opt
  by_cases hy : y' = y
  -- Make both moves from the common carrier with both tags, and apply Lemma 24.33(c).
  · subst hy
    obtain ⟨t, ht, sub⟩ := Datum.exists_feasible_in_moveSets (h.leg.isState_pair h'.leg rfl) h.opt opt'
    exact ht.thick.mono (sub.trans (inter_subset_inter
      ((Datum.move_prestate_antitone _ (by simp) _ _).1.trans subset_union_left)
      ((Datum.move_prestate_antitone _ (subset_insert _ _) _ _).1.trans subset_union_left)))
  -- The set btw(d, d') is a state, so it stays feasible when it is cut by the coarse windows of both options.
  · have hY := Datum.isState_real_cut (real_between h.leg h'.leg e' hy) h.opt.isWin
      fun _ => y.plane.slot true
    refine (Ground.Feasible.thick (t := ZTerm.cut _ (w.ground.win N.me ς'))
      (hY.feasible_cut (a := false) (.inl ⟨rfl, opt'.isWin⟩))).mono fun x hx => ?_
    simp only [ZTerm.cut, Triple.plain, Ground.mem_ztermSet, World.ground_meet, World.meet_union, mem_inter] at hx
    have := mem_inter.1 (meet_between_subset (d := ⟨y, false, K, ϑ⟩) e' hx.2.1.1)
    exact mem_inter.2 ⟨mem_contentWindow hx.1 this.1 hx.2.1.2, mem_contentWindow hx.1 this.2 hx.2.2⟩

/-- **Proposition 24.54(a).** The product of the two factors of a noise product is thin. -/
theorem range_mul (π : Plane w.p) :
    (N.space (.B (π, false)) ⊔ N.space (.C (π, false))) * (N.space (.B (π, true)) ⊔ N.space (.C (π, true))) ≤
      w.ground.U := by
  -- Each factor has base terms and factor contents as its windows, and all four kinds of pairs have a thick
  -- intersection.
  simp only [Submodule.sup_mul, Submodule.mul_sup, sup_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine space_mul_le fun o o' ho ho' => Ground.Thick.Bl_le ?_ <;>
    cases o <;> try exact ho.elim
  all_goals cases o' <;> try exact ho'.elim
  · exact thick_base_base ho ho'
  · obtain rfl := (Prod.mk.inj ho.2).1
    exact inter_comm (N.indexWindow (.base _)) _ ▸ thick_base_content ho' ho.1
  · obtain rfl := (Prod.mk.inj ho'.2).1
    exact thick_base_content ho ho'.1
  · exact thick_content_content ho.1 ho'.1 ho.2 ho'.2

/-- Proposition 24.54(a): the table m_g of a frame, times a member of the space S, is thin. -/
theorem M_mul_S : N.space (.M g) * N.space .S ≤ w.ground.U := by
  refine space_mul_le fun o o' ho ho' => Ground.Thick.Bl_le ?_
  obtain ⟨W, hW, sub⟩ := exists_isWin_subset ho
  cases o' with
  | atom ψ =>
    have hY := Datum.isState_terminal (p := N.toDatum) ho' fun _ => g
    refine (Ground.Feasible.thick (t := ZTerm.cut _ W) (hY.feasible_cut (a := false) (.inl ⟨rfl, hW⟩))).mono ?_
    rw [Ground.ztermSet_cut, inter_comm]
    exact inter_subset_inter sub (Ground.ztermSet_subset_meet.trans (by simp [Triple.plain, indexWindow]))
  | _ => exact ho'.elim

/-- Proposition 24.54(b): a main cofactor times its frame lies in the space C of shifts. -/
theorem M_mul_L : N.space (.M l.frame) * N.space (.L l) ≤ N.space (.C l) := by
  refine space_mul_le fun o o' ho ho' => ?_
  cases o' with
  | leg d =>
    obtain ⟨hd, rfl⟩ := ho'
    rw [inter_comm]
    cases o with
    | atom φ => exact (Bl_le_C (isFactorContent_final hd ho) (contentWindow_final_subset hd ho) :)
    | helper a v =>
      obtain ⟨rfl, hv, e⟩ := ho
      exact (Bl_le_C (isFactorContent_optOf hd hv e.symm) (contentWindow_optOf_subset hd hv e.symm) :)
    | _ => exact ho.elim
  | _ => exact ho'.elim

/-- Proposition 24.54(b): a product m_h q lies in B + C. Its part with equal helper names lies in C, and the rest in
B. -/
theorem M_mul_Q (e : Bool) :
    N.space (.M (some (N.me, l.helper N.me e))) * N.space (.Q l e) ≤ N.space (.B l) ⊔ N.space (.C l) := by
  refine space_mul_le fun o o' ho ho' => ?_
  cases o' with
  | helper a v =>
    obtain ⟨rfl, hv, rfl, rfl⟩ := ho'
    cases o with
    | atom φ => exact le_sup_of_le_left (hasBase_final hv ho).Bl_le
    | helper a v' =>
      obtain ⟨rfl, hv', e⟩ := ho
      by_cases ne : v'.toHName = v.toHName
      · exact le_sup_of_le_right (Bl_le_C hv.cont
          (subset_inter (ne ▸ contentWindow_subset_helperWindow (N := N) v' false :)
            (contentWindow_subset_helperWindow (N := N) v true)))
      · exact le_sup_of_le_left (hasBase_cross hv hv' ne (Prod.mk.inj (Option.some.inj e)).2).Bl_le
    | _ => exact ho.elim
  | _ => exact ho'.elim

/-- Proposition 24.54(c): a main cofactor with the frame g_*, times one of the further summands of this frame, lies in
C. -/
theorem Bl_mul_L (h : l.frame = none) {K} (hK : K ∈ N.KK) : Bl (w.meet K) * N.space (.L l) ≤ N.space (.C l) := by
  simp only [space, Submodule.mul_iSup, iSup_le_iff]
  intro o ho
  cases o with
  | leg d =>
    obtain ⟨hd, rfl⟩ := ho
    have hc : N.IsFactorContent ⟨d, .extra K⟩ := ⟨hd, h, hK⟩
    exact Bl_mul_le.trans (Bl_le_C hc ((contentWindow_subset hc).trans (inter_comm _ _).subset) :)
  | _ => exact ho.elim

/-- **Proposition 24.54.** A noise design is thin relative to every design of the other sheet. -/
theorem thin (h : N'.me = !N.me) : N.chart.Thin N'.chart w.ground.U where
  range π := range_mul π.1
  frame g := chart_M h g ▸ M_mul_S
  leg _ := chart_M h _ ▸ M_mul_L
  helper _ e := chart_M h _ ▸ M_mul_Q e

/-- Proposition 24.54(d): the frame g_* is not a helper, and the constant 1 lies in S and in every space B. -/
theorem pointed (N : Sys w) : N.chart.Pointed none where
  helper_ne _ _ := nofun
  H_eq := space_H_eq_bot nofun
  one_S := let ⟨_, h⟩ := w.ground.exists_terminal N.me; Bl_le_S h Subset.rfl one_mem_Bl
  one_B _ := Bl_le_space (s := .B _) (o := .base ∅) (Ground.isBase_empty _ _) Subset.rfl one_mem_Bl

/-- Two designs of different sheets are separated: no frame is a helper of both. -/
theorem H_eq_bot_or (h : N'.me = !N.me) (g : Frame) : N.chart.H g = ⊥ ∨ N'.chart.H g = ⊥ := by
  by_cases e : ∀ k, g ≠ some (N.me, k)
  · exact .inl (space_H_eq_bot e)
  · push Not at e
    obtain ⟨k, rfl⟩ := e
    exact .inr (space_H_eq_bot (by simp [h]))

end Pke.IndependentFactors.Noise.Sys
