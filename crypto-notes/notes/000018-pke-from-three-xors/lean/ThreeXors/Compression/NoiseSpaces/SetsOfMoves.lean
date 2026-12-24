import ThreeXors.Compression.NoiseSpaces.StatesAndMoves

/-! # What a move leaves

Lemma 24.33. The set of a move lies in both the state and the window by which it was cut (`moveSet_subset`), and its old
part is feasible (`feasible_oldPart`). The sets of two moves from one state, one on each side, still overlap in a
feasible zone term (`exists_feasible_in_moveSets`). The last fact makes the product of two noise factors thin. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {w : Ground Nd C X A}

namespace Base

variable {b : Base w} {g : Frame} {ς : Opt C A}

/-- Every frame has a coarse window. -/
theorem exists_isWin (g : Frame) : ∃ W, b.IsWin g W :=
  let ⟨φ, h⟩ := w.exists_terminal (!b.me)
  ⟨_, .final g φ h⟩

/-- The window pair of an option for a frame is a coarse window of that frame. -/
theorem IsOpt.isWin (h : b.IsOpt g ς) : b.IsWin g (w.win b.me ς) := by
  cases ς with
  | final φ => exact .final g φ h
  | extra K => exact h.1 ▸ .extra K h.2
  | helper h' om lam a => exact h.1 ▸ .coarse h' lam a h.2.2

theorem exists_cuts (g : Frame) (F : Option (Binding A)) : ∃ W, b.Cuts g F W := by
  cases F with
  | none => exact (exists_isWin g).imp fun _ h => .inl ⟨rfl, h⟩
  | some F => exact ⟨_, .inr ⟨by simp, rfl⟩⟩

theorem exists_sideWin (a : Bool) : ∃ W, b.SideWin a W :=
  (exists_isWin (some (b.me, ((0, a), false)))).imp fun _ h => ⟨_, rfl, h⟩

end Base

namespace Datum

variable {p : Datum w} {g : Slot} {Y : Triple A} {a : Bool} {ς : Opt C A}

/-- Bindings lie in the lower zone. -/
theorem bindingSet_subset_low (F : Option (Binding A)) : p.bindingSet F ⊆ w.sys.low := by
  cases F with
  | none => simp
  | some F => exact fun x hx => (mem_inter.1 (mem_inter.1 (mem_inter.1 hx).1).1).1

/-- Cutting a binding by a window pair intersects their sets. -/
theorem bindingSet_map_cut (F : Option (Binding A)) (W : WindowPair A) :
    p.bindingSet (F.map (.cut W)) = p.bindingSet F ∩ w.winPairSet W := by
  cases F with
  | none => simp
  | some F =>
    ext x
    have := @Ground.mem_winPairSet _ _ _ _ _ _ w x W false
    have := @bindingSet_subset_low _ _ _ _ _ _ _ w p (some F) x
    simp only [Option.map_some, bindingSet, Binding.cut, Ground.meet_union, mem_inter, Ground.mem_zone_false] at *
    tauto

theorem ztermSet_subset_stateSet (Y : Triple A) : w.ztermSet Y.O ⊆ p.stateSet Y :=
  subset_union_left.trans subset_union_left

theorem bindingSet_subset_stateSet (Y : Triple A) (a : Bool) : p.bindingSet (Y.F a) ⊆ p.stateSet Y := by
  cases a
  exacts [subset_union_right.trans subset_union_left, subset_union_right]

theorem stateSet_subset {T : Finset X} (h : w.ztermSet Y.O ⊆ T) (h' : ∀ a, p.bindingSet (Y.F a) ⊆ T) :
    p.stateSet Y ⊆ T :=
  union_subset (union_subset h (h' _)) (h' _)

/-- Residues lie in the lower zone. -/
theorem IsRem.fst {F ξ} (h : p.IsRem F ξ) : ξ.1 = false := by
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl

/-- A residue lies inside its binding. -/
theorem IsRem.subset {F ξ} (h : p.IsRem F ξ) : w.ztermSet ξ ⊆ p.bindingSet (some F) := by
  intro x hx
  have key := fun j => @System.real_reg_subset_coded _ _ _ _ _ w.sys true (w.codes.low p.me F.h) (p.enc₁ F.om) j x
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
    simp only [residueAtChunk, residueAtGrid, Ground.mem_ztermSet, Ground.meet_union, Ground.meet_insert, mem_inter,
      Ground.mem_zone_false, Ground.lowLit, w.set_lit] at hx <;>
    exact mem_inter.2 ⟨mem_inter.2 ⟨mem_inter.2 ⟨hx.1, hx.2.1.1⟩, key _ hx.2.1.2.1⟩, hx.2.2⟩

/-- The half X(h, ω) lies in the part of the helper's sort, so the rest of the lower zone lies outside that half. -/
theorem low_sdiff_home_subset (h : Helper) (om : ZTerm A) :
    w.sys.low \ w.set (w.home p.me true h.1) ⊆ w.sys.low \ p.named h om := fun x hx => by
  simp only [named, mem_sdiff, mem_inter] at *
  tauto

/-- The set of an option contains that of its coarse window. -/
theorem win_subset_optionSet (ς : Opt C A) : w.winPairSet (w.win p.me ς) ⊆ p.optionSet ς := by
  cases ς with
  | final φ => simp [Ground.win, optionSet]
  | extra K => simp [Ground.win, optionSet]
  | helper h om lam a =>
    refine union_subset (fun x hx => mem_union_left _ (mem_union_right _ (low_sdiff_home_subset h om ?_)))
      subset_union_right
    simpa [Ground.win, Ground.coarse, Ground.mem_ztermSet, Ground.home, w.set_lit, System.mem_real_part] using hx

theorem oldPart_subset_moveSet : w.ztermSet (p.oldPart Y a ς) ⊆ p.moveSet Y a ς :=
  subset_union_left.trans subset_union_left

theorem keptPart_subset_moveSet : p.bindingSet (p.keptPart Y a ς) ⊆ p.moveSet Y a ς :=
  subset_union_right.trans subset_union_left

@[simp] theorem oldPart_plain (t : ZTerm A) : p.oldPart (.plain t) a ς = t.cut (w.win p.me ς) := by
  simp [oldPart, Triple.plain]

/-- A move from a plain prestate just cuts it by the coarse window. -/
@[simp] theorem moveSet_plain (t : ZTerm A) :
    p.moveSet (.plain t) a ς = w.ztermSet t ∩ w.winPairSet (w.win p.me ς) := by
  rw [moveSet, oldPart_plain, Ground.ztermSet_cut]
  simp [keptPart, extra, Triple.plain]

/-- The three cases of Definition 24.32, for a move from a state: (i) the side is free, and everything is cut; (ii) the
option has the zone term of the binding, and only that binding is lost; (iii) a residue of the binding becomes the old
part, and it lies inside the option. -/
theorem move_cases (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) :
    (Y.F a = none ∧ p.oldPart Y a ς = Y.O.cut (w.win p.me ς) ∧
      p.keptPart Y a ς = (Y.F !a).map (.cut (w.win p.me ς)) ∧ p.extra Y a ς = ∅) ∨
    (∃ F, Y.F a = some F ∧ w.ztermSet F.om ⊆ p.optionSet ς ∧
      w.sys.low \ w.set (w.home p.me true F.h.1) ⊆ p.optionSet ς ∧
      p.oldPart Y a ς = Y.O ∧ p.keptPart Y a ς = (Y.F !a) ∧ p.extra Y a ς = ∅) ∨
    ∃ F, Y.F a = some F ∧ p.IsRem F (p.oldPart Y a ς) ∧ w.ztermSet (p.oldPart Y a ς) ⊆ p.optionSet ς ∧
      p.keptPart Y a ς = none ∧
      p.extra Y a ς = if a = false then ∅ else p.bindingSet (Y.F false) ∩ w.winPairSet (w.win p.me ς) := by
  cases hF : Y.F a with
  | none => exact .inl ⟨rfl, by simp [oldPart, hF], by simp [keptPart, hF], by simp [extra, hF]⟩
  | some F =>
    -- By (Nesting), the frame of a bound side is the helper of its binding.
    obtain ⟨hg, -, hb, -⟩ := hY.nesting a F hF
    cases ς with
    | extra K => simp [Base.IsOpt, hg] at hς
    | final φ =>
      -- The residue at an output grid lies inside that grid.
      refine .inr (.inr ⟨F, rfl, by simpa [oldPart, hF] using .final φ hς, fun x hx => ?_,
        by simp [keptPart, hF, SameZoneTerm], by simp [extra, hF, SameZoneTerm, bindingSet_map_cut]⟩)
      simp only [oldPart, hF, residueAtGrid, Ground.mem_ztermSet, Ground.meet_union, Ground.meet_insert,
        Ground.meet_singleton, mem_inter] at hx
      exact hx.2.1.2.2
    | helper h om lam c =>
      obtain rfl : h = F.h := by simpa [hg, eq_comm] using hς.1
      by_cases e : om = F.om
      -- With the same zone term we are in case (ii).
      · subst e
        exact .inr (.inl ⟨F, rfl, subset_union_left.trans subset_union_left,
          (low_sdiff_home_subset _ _).trans (subset_union_right.trans subset_union_left), by simp [oldPart, hF],
          by simp [keptPart, hF, SameZoneTerm], by simp [extra, hF, SameZoneTerm]⟩)
      -- Otherwise the chunk strings differ. The residue has a negative literal of the option's string, so it lies
      -- outside the option's half.
      · have hj := firstDifference_ne fun h => e (p.enc₁_injOn hς.2.1 hb h)
        refine .inr (.inr ⟨F, rfl, by simpa [oldPart, hF, e] using .piece _ _ hj, fun x hx => ?_,
          by simp [keptPart, hF, SameZoneTerm, e], by simp [extra, hF, SameZoneTerm, e, bindingSet_map_cut]⟩)
        simp only [oldPart, hF, e, ite_false, residueAtChunk, Ground.mem_ztermSet, Ground.meet_union,
          Ground.meet_insert, Ground.meet_singleton, mem_inter, Ground.mem_zone_false, Ground.lowLit, w.set_lit] at hx
        refine mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨hx.1, fun h => ?_⟩))
        have := System.real_reg_subset_coded false _ (p.enc₁ om) _ hx.2.1.2.2
        have := System.mem_coded.1 (mem_inter.1 h).2
        simp_all [System.mem_coded]

/-- **Lemma 24.33(a).** The set of a move lies in the sets of the state and of the option. -/
theorem moveSet_subset (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) :
    p.moveSet Y a ς ⊆ p.stateSet Y ∩ p.optionSet ς := by
  have hW := win_subset_optionSet (p := p) ς
  have hO := ztermSet_subset_stateSet (p := p) Y
  have hF := bindingSet_subset_stateSet (p := p) Y
  unfold moveSet
  rcases move_cases hY hς with ⟨-, e₁, e₂, e₃⟩ | ⟨F, hb, h₁, h₂, e₁, e₂, e₃⟩ | ⟨F, hb, h₁, h₂, e₂, e₃⟩
  -- (i) Everything has been cut by the coarse window of the option.
  · rw [e₁, e₂, e₃, Ground.ztermSet_cut, bindingSet_map_cut, union_empty]
    exact union_subset (inter_subset_inter hO hW) (inter_subset_inter (hF _) hW)
  -- (ii) The zone term lies in that of the option. A binding on the other side has another sort, and so another part.
  · rw [e₁, e₂, e₃, union_empty]
    refine union_subset (subset_inter hO ((hY.nesting a F hb).2.2.2.trans h₁)) (subset_inter (hF _) ?_)
    cases hb' : Y.F !a with
    | none => simp
    | some F' =>
      refine fun x hx => h₂ (mem_sdiff.2 ⟨bindingSet_subset_low _ hx, fun h => ?_⟩)
      have h' := (mem_inter.1 (mem_inter.1 (mem_inter.1 hx).1).1).2
      have e : w.codes.cell F.h.1 = w.codes.cell F'.h.1 := by
        simp_all [Ground.home, w.set_lit, System.mem_real_part]
      have := (hY.nesting a F hb).2.1
      have := (hY.nesting _ F' hb').2.1
      have := congrArg Prod.snd (w.codes.cell_inj e)
      simp_all
  -- (iii) The residue lies in the binding and the option, and the extra set has been cut by the coarse window.
  · rw [e₂, e₃, bindingSet_none, union_empty]
    refine union_subset (subset_inter (h₁.subset.trans (hb ▸ hF a)) h₂) ?_
    split_ifs
    exacts [empty_subset _, inter_subset_inter (hF _) hW]

/-- (Cuts) for a single window. -/
theorem IsState.feasible_cut (hY : p.IsState g Y) {W} (h : p.Cuts (g a) (Y.F a) W) :
    w.Feasible (Y.O.2 ∪ W Y.O.1) :=
  let ⟨_, h'⟩ := Base.exists_cuts (b := p.toBase) (g !a) (Y.F !a)
  (hY.cuts a _ _ h h').mono subset_union_left

/-- The zone term of a state is feasible. -/
theorem IsState.feasible (hY : p.IsState g Y) : w.Feasible Y.O.2 := by
  obtain ⟨_, h⟩ := Base.exists_cuts (b := p.toBase) (g false) (Y.F false)
  exact (hY.feasible_cut h).mono subset_union_left

/-- **Lemma 24.33(b).** A residue stays feasible when it is cut by a coarse window of the other side's frame, whether
that side is free or bound. -/
theorem IsState.feasible_residue (hY : p.IsState g Y) {F ξ W} (hF : Y.F a = some F) (h : p.IsRem F ξ)
    (hW : p.IsWin (g !a) W) : w.Feasible (ξ.2 ∪ W false) := by
  cases hF' : Y.F !a with
  | none =>
    obtain ⟨_, h'⟩ := Base.exists_sideWin (b := p.toBase) (!a)
    exact (hY.remainders a F ξ W _ hF h (.inl ⟨hF', hW⟩) h').mono subset_union_left
  | some F' =>
    obtain ⟨e, e', -⟩ := hY.nesting _ F' hF'
    simpa using hY.remainders a F ξ _ W hF h (.inr ⟨by simp [hF'], rfl⟩) ⟨F'.h, e', e ▸ hW⟩

/-- Lemma 24.33(a): the old part of a move is feasible. -/
theorem feasible_oldPart (hY : p.IsState g Y) (hς : p.IsOpt (g a) ς) : w.Feasible (p.oldPart Y a ς).2 := by
  rcases move_cases hY hς with ⟨h, e, -⟩ | ⟨F, -, -, -, e, -⟩ | ⟨F, hF, h, -⟩
  · exact e ▸ hY.feasible_cut (.inl ⟨h, hς.isWin⟩)
  · exact e ▸ hY.feasible
  · obtain ⟨_, h'⟩ := Base.exists_isWin (b := p.toBase) (g !a)
    exact (hY.feasible_residue hF h h').mono subset_union_left

/-- **Lemma 24.33(c).** The sets of two moves on opposite sides contain a common feasible zone term. If neither move is
in case (iii), this is the state's zone term, cut at most twice. Otherwise it is a residue, cut by the window of the
other side. -/
theorem exists_feasible_in_moveSets (hY : p.IsState g Y) {ς₀ ς₁ : Opt C A} (h₀ : p.IsOpt (g false) ς₀)
    (h₁ : p.IsOpt (g true) ς₁) :
    ∃ t : ZTerm A, w.Feasible t.2 ∧ w.ztermSet t ⊆ p.moveSet Y false ς₀ ∩ p.moveSet Y true ς₁ := by
  -- In the cases (i) and (ii), a move keeps the zone term and the other binding, up to one cut. In case (iii) its old
  -- part is a residue, and on side 1 the extra set keeps the other binding all the same.
  have keep : ∀ {a ς}, p.IsOpt (g a) ς →
      (∃ W, p.Cuts (g a) (Y.F a) W ∧ w.ztermSet Y.O ∩ w.winPairSet W ⊆ p.moveSet Y a ς ∧
        p.bindingSet (Y.F !a) ∩ w.winPairSet (w.win p.me ς) ⊆ p.moveSet Y a ς) ∨
      ∃ F, Y.F a = some F ∧ p.IsRem F (p.oldPart Y a ς) ∧
        (a = true → p.bindingSet (Y.F !a) ∩ w.winPairSet (w.win p.me ς) ⊆ p.moveSet Y a ς) := by
    intro a ς hς
    unfold moveSet
    rcases move_cases hY hς with ⟨h, e₁, e₂, -⟩ | ⟨F, hF, -, -, e₁, e₂, -⟩ | ⟨F, hF, h, -, -, e⟩
    · rw [e₁, e₂, Ground.ztermSet_cut, bindingSet_map_cut]
      exact .inl ⟨_, .inl ⟨h, hς.isWin⟩, subset_union_left.trans subset_union_left,
        subset_union_right.trans subset_union_left⟩
    · rw [e₁, e₂]
      exact .inl ⟨_, .inr ⟨by simp [hF], rfl⟩, inter_subset_left.trans (subset_union_left.trans subset_union_left),
        inter_subset_left.trans (subset_union_right.trans subset_union_left)⟩
    · refine .inr ⟨F, hF, h, ?_⟩
      rintro rfl
      rw [e]
      exact subset_union_right
  -- If one move leaves a residue and the other keeps its binding, cut the residue by the window of the other move.
  have rem : ∀ {a ς ς' F}, p.IsOpt (g !a) ς' → Y.F a = some F → p.IsRem F (p.oldPart Y a ς) →
      p.bindingSet (Y.F a) ∩ w.winPairSet (w.win p.me ς') ⊆ p.moveSet Y (!a) ς' →
      ∃ t : ZTerm A, w.Feasible t.2 ∧ w.ztermSet t ⊆ p.moveSet Y a ς ∩ p.moveSet Y (!a) ς' := by
    intro a ς ς' F hς' hF h hsub
    refine ⟨(p.oldPart Y a ς).cut (w.win p.me ς'),
      by simpa [ZTerm.cut, h.fst] using hY.feasible_residue hF h hς'.isWin, ?_⟩
    rw [Ground.ztermSet_cut]
    exact subset_inter (inter_subset_left.trans oldPart_subset_moveSet)
      ((inter_subset_inter_right (hF ▸ h.subset)).trans hsub)
  -- If neither move is in case (iii), use (Cuts). Otherwise take the residue of the first side that is.
  rcases keep h₀ with ⟨W₀, c₀, o₀, f₀⟩ | ⟨F, hF, h, -⟩
  · rcases keep h₁ with ⟨W₁, c₁, o₁, -⟩ | ⟨F, hF, h, -⟩
    · refine ⟨(Y.O.cut W₀).cut W₁, hY.cuts false _ _ c₀ c₁, ?_⟩
      rw [Ground.ztermSet_cut, Ground.ztermSet_cut]
      exact subset_inter (inter_subset_left.trans o₀) ((inter_subset_inter_right inter_subset_left).trans o₁)
    · exact inter_comm (p.moveSet Y true ς₁) _ ▸ rem (a := true) h₀ hF h f₀
  · refine rem (a := false) h₁ hF h ?_
    rcases keep h₁ with ⟨-, -, -, f⟩ | ⟨-, -, -, f⟩
    exacts [f, f rfl]

end Datum

end Pke.IndependentFactors.Noise
