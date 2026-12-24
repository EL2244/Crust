import ThreeXors.Compression.NoiseSpaces.IntersectionsOfTags
import ThreeXors.Compression.NoiseSpaces.PlainStates
import ThreeXors.Compression.NoiseSpaces.SetsOfMoves
import ThreeXors.Compression.NoiseSpaces.WindowsAndSpaces

/-! # Terms inside the halves of names

The half of a name contains a short consistent term, and so does the intersection of opposite halves of two different
names of one noise product. With the tags added, these terms are sheet-feasible (`real_inside`, `real_between`;
Lemma 24.44). The file also lists the plain states of Corollary 24.37, and proves the inclusions of Lemma 24.45 for the
windows of main cofactors. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}
  {c a : Bool} {π : Plane w.p} {z z' : C.Area → C.Chunk} {K K' τ : Finset (Lit Nd C)}
  {ϑ ϑ' x : w.Gr} {θ θ' : Finset w.At}

namespace World

@[simp] theorem meet_ofTerm : w.meet (Atom.ofTerm τ) = w.σ.meet τ := inf_map ..

theorem meet_union : w.meet (θ ∪ θ') = w.meet θ ∩ w.meet θ' := inf_union

theorem meet_insert {b : w.At} : w.meet (insert b θ) = w.real b ∩ w.meet θ := inf_insert

theorem meet_subset_of_mem (h : .grid ϑ ∈ θ) : w.meet θ ⊆ ϑ.set w.σ := inf_le h

theorem meet_grid : w.meet {.grid ϑ} = ϑ.set w.σ := inf_singleton

theorem meet_pair : w.meet {.grid ϑ, .grid ϑ'} = ϑ.set w.σ ∩ ϑ'.set w.σ := by
  rw [meet_insert, meet_grid]
  rfl

/-- Lemma 24.44(c): the term ζ_a(z, K) lies inside the half of `z`. -/
theorem meet_zeta_subset : w.σ.meet (w.zeta c π z a K) ⊆ w.half c π z a K := by
  rw [zeta, System.meet_insert, inter_comm]
  exact inter_subset_inter_left (System.real_reg_subset_coded ..)

/-- The term ζ(z, z', K, K') lies inside the half of `z` on side 0 and that of `z'` on side 1. -/
theorem meet_zeta₂_subset : w.σ.meet (w.zeta₂ c π z z' K K') ⊆ w.half c π z false K ∩ w.half c π z' true K' := by
  rw [zeta₂, System.meet_union, System.meet_union, half, half, inter_inter_inter_comm]
  refine inter_subset_inter_left ((meet_pieceOf_subset ..).trans_eq ?_)
  rw [sdiff_eq_inter_compl, System.compl_coded, inter_comm, Bool.not_true]

section
omit [Fintype X] [DecidableEq X]

variable (w c π) in
/-- The pool of a noise product: the literals with the color of its track and pass. The passes 0 and 1 share a color. -/
def PlaneLit (l : Lit Nd C) : Prop := w.L.litColor l = some (c, π.chain, max π.pass 1)

variable (w c π) in
/-- A tag of the noise product `π`: a tag of its track that fits its reference label. -/
structure PlaneTag (ϑ : w.Gr) : Prop where
  tag : w.L.TagOf c π.chain ϑ
  fits : w.FitsPlane c π ϑ

/-- The pool of a noise product contains the literals of its region code. -/
theorem planeLit_code (h : π.pass ≤ w.p.R) (s j α) : w.PlaneLit c π (.reg s (w.code c π) j α) :=
  w.L.col_pl c π.chain π.pass h

/-- Its literals are near the product's track. -/
theorem PlaneLit.near {l} (h : w.PlaneLit c π l) : w.L.Near c π.chain l := ⟨_, _, .inl rfl, h⟩

/-- A core is a term from the pool of its noise product. -/
theorem IsCore.fresh_planeLit (hK : w.IsCore c π a K) (h : π.pass ≤ w.p.R) : Fresh (w.PlaneLit c π) w.p.nC K :=
  Fresh.mono hK (fun _ e => e.elim (· ▸ w.L.col_cell c π.chain π.pass π.kind h) (·.2.1)) le_rfl

/-- A core conflicts with no literal of the product's region code. -/
theorem IsCore.not_clash (h : w.IsCore c π a K) {l s j α} (hl : l ∈ K) : ¬(Lit.reg s (w.code c π) j α).Clash l := by
  rcases h.mem l hl with ⟨ν, rfl⟩ | rfl | e
  exacts [id, id, fun k => e.2.2.1 (source_eq_of_clash k).symm]

/-- Cores of opposite sides do not conflict. -/
theorem apart_coreLit : Apart (w.CoreLit c π false) (w.CoreLit c π true) := by
  rintro l _ (rfl | e) (rfl | e')
  exacts [Lit.not_clash_self _, (nomatch e'.1), e.2.2.2, nomatch e'.1]

/-- Lemma 24.44(a): ζ_a(z, K) is a short consistent term from the pool of the noise product. -/
theorem fresh_zeta {b} (h : π.pass ≤ w.p.R) (hK : w.IsCore c π b K) :
    Fresh (w.PlaneLit c π) (w.p.nC + 1) (w.zeta c π z a K) :=
  (hK.fresh_planeLit h).insert (planeLit_code h ..) fun _ => hK.not_clash

/-- So is ζ(z, z', K, K'), if the chunk strings differ. -/
theorem fresh_zeta₂ (h : π.pass ≤ w.p.R) (hK : w.IsCore c π false K) (hK' : w.IsCore c π true K') (hz : z ≠ z') :
    Fresh (w.PlaneLit c π) (2 * w.p.nC + 2) (w.zeta₂ c π z z' K K') := by
  have mem {l : Lit Nd C} (hl : l ∈ pieceOf (w.code c π) z z') : ∃ s j α, l = .reg s (w.code c π) j α :=
    (mem_insert.1 hl).elim (fun e => ⟨_, _, _, e⟩) fun e => ⟨_, _, _, mem_singleton.1 e⟩
  have piece : Fresh (w.PlaneLit c π) 2 (pieceOf (w.code c π) z z') := ⟨noClash_pieceOf hz, card_piece_le,
    fun l hl => let ⟨_, _, _, e⟩ := mem hl; .inr (e ▸ planeLit_code h ..)⟩
  refine two_mul w.p.nC ▸ ((hK.fresh_planeLit h).union_of_not_clash (hK'.fresh_planeLit h)
    (Fresh.not_clash hK hK' apart_coreLit)).union_of_not_clash piece fun l hl l' hl' e => ?_
  obtain ⟨_, _, _, rfl⟩ := mem hl'
  exact (mem_union.1 hl).elim hK.not_clash hK'.not_clash e.symm

end

/-- A short term of literals near the track of a noise product, with two of the product's tags, is sheet-feasible. -/
theorem real_tags (hπ : π.id < w.L.nI) (hτ : Fresh (w.L.Near c π.chain) w.p.nS τ) (h : w.PlaneTag c π ϑ)
    (h' : w.PlaneTag c π ϑ') : w.ground.Real c (Atom.ofTerm τ ∪ {.grid ϑ, .grid ϑ'}) := by
  simpa using Palette.realizable_tags (σ := w.σ) (G := {ϑ, ϑ'}) (ω := w.L.ids ⟨_, hπ⟩) (by simp [h.tag, h'.tag])
    (by simp [h.fits hπ, h'.fits hπ]) (card_le_two.trans (by decide)) hτ

/-- A content of the track that fits the product's reference label, with two of the product's tags, is
sheet-feasible. -/
theorem real_content {i} (hπ : π.id < w.L.nI) (hx : w.L.Content c π.chain i x) (fx : w.FitsPlane c π x)
    (h : w.PlaneTag c π ϑ) (h' : w.PlaneTag c π ϑ') : w.ground.Real c {.grid x, .grid ϑ, .grid ϑ'} := by
  have := Palette.realizable_of_fits (σ := w.σ) (L := w.L) (c := c) (G := {x, ϑ, ϑ'}) (ω := w.L.ids ⟨_, hπ⟩)
    (by simp [hx.valid_wt, h.tag.valid, h'.tag.valid]) (by simp [fx hπ, h.fits hπ, h'.fits hπ])
    (by simp [Grid.Joins.refl, hx.joins_tagOf h.tag, hx.joins_tagOf h'.tag, (hx.joins_tagOf h.tag).symm,
      (hx.joins_tagOf h'.tag).symm, h.tag.joins h'.tag, h'.tag.joins h.tag])
    (card_le_three.trans (by decide)) .empty
  simpa [Atom.ofTerm] using this

end World

namespace Datum

variable {p : Datum w.ground}

/-- Corollary 24.37(a): a sheet-feasible set, in the upper zone, is a state of every frame pair. -/
theorem isState_real (h : w.ground.Real p.me θ) (g : Slot) : p.IsState g (.plain (true, θ)) := by
  simpa using isState_upper h (.inl rfl) (Set.mem_insert _ _) .empty g

/-- It remains so after being cut by a coarse window of any frame. -/
theorem isState_real_cut (h : w.ground.Real p.me θ) {g' W} (hW : p.IsWin g' W) (g : Slot) :
    p.IsState g (.plain (ZTerm.cut (true, θ) W)) := by
  simpa [ZTerm.cut] using isState_upper h (hW.upperWin trivial) (Set.mem_insert _ _) .empty g

/-- The special case in Corollary 24.37(a): a short term of literals near a track, a filter at pass 0 or 1 and two tags,
where the three grids fit one label. -/
theorem isState_tags_cut {h i ω} (hτ : Fresh (w.L.Near p.me h) w.p.nS τ) (hx : w.L.Cut p.me h i w.p.wt x) (hi : i ≤ 1)
    (hϑ : w.L.TagOf p.me h ϑ) (hϑ' : w.L.TagOf p.me h ϑ') (fx : w.L.Fits p.me ω x) (fϑ : w.L.Fits p.me ω ϑ)
    (fϑ' : w.L.Fits p.me ω ϑ') {g' W} (hW : p.IsWin g' W) (g : Slot) :
    p.IsState g (.plain (ZTerm.cut (true, Atom.ofTerm τ ∪ {.grid x, .grid ϑ, .grid ϑ'}) W)) := by
  refine isState_real_cut ?_ hW g
  simpa using Palette.realizable_tags (σ := w.σ) (G := {x, ϑ, ϑ'}) (ω := ω) (by simp [hx.tagOf hi, hϑ, hϑ'])
    (by simp [fx, fϑ, fϑ']) (card_le_three.trans (by decide)) hτ

/-- Corollary 24.37(b): a content and two tags that fit one label form a state. -/
theorem isState_content {i} (hπ : π.id < w.L.nI) (hx : w.L.Content p.me π.chain i x) (fx : w.FitsPlane p.me π x)
    (h : w.PlaneTag p.me π ϑ) (h' : w.PlaneTag p.me π ϑ') (g : Slot) :
    p.IsState g (.plain (true, {.grid x, .grid ϑ, .grid ϑ'})) :=
  isState_real (World.real_content hπ hx fx h h') g

/-- Corollary 24.37(b): an output grid of the design's own sheet is a state. -/
theorem isState_terminal {ψ} (h : w.ground.Terminal p.me ψ) (g : Slot) : p.IsState g (.plain (true, {ψ})) :=
  isState_real (w.ground.real_terminal _ _ (by simp) (by simpa)) g

/-- Corollary 24.37(c): a window of the space P is a state. -/
theorem isState_of_mem (h : θ ∈ p.PP) (g : Slot) : p.IsState g (.plain (true, θ)) := by
  simpa using isState_upper Ground.real_empty (.inl rfl) (Set.mem_insert_of_mem _ h) .empty g

/-- Corollary 24.37(d): so is the upper component of a coarse window of a helper of the other sheet. -/
theorem isState_coarse {h lam} (hlam : w.ground.IsLaneCore (!p.me) h lam) (α : C.Chunk) (g : Slot) :
    p.IsState g (.plain (true, w.ground.coarse (!p.me) h lam α true)) := by
  simpa using isState_upper Ground.real_empty (.inl rfl) (Set.mem_insert _ _) (Ground.term_coarse hlam α) g

variable {y : Cont w.p Nd C} {H : Finset X}

/-- **Lemma 24.45(a).** A carrier and two tags of a noise product give a state of its frame pair. -/
theorem IsCarrier.isState (hy : p.IsCarrier π y) (hπ : π.id < w.L.nI) (h : w.PlaneTag p.me π ϑ)
    (h' : w.PlaneTag p.me π ϑ') : p.IsState π.slot (y.prestate {.grid ϑ, .grid ϑ'}) := by
  cases y with
  | state Y => exact hy.2
  | win x => exact isState_content hπ hy.1 hy.2 h h' _

@[simp] theorem leg_empty : p.leg y H .empty = p.cset y ∪ H := by
  cases y <;> simp [leg, cset]

private theorem stateSet_prestate_win (x : w.Gr) : p.stateSet ((Cont.win x).prestate θ) ⊆ x.set w.σ ∩ w.meet θ := by
  rw [Cont.prestate, stateSet_plain]
  exact Ground.ztermSet_subset_meet.trans_eq World.meet_insert

/-- Lemma 24.45(a): the prestate Y(x, Θ) lies inside the window of every main cofactor with the carrier x and a tag in
Θ. -/
theorem stateSet_prestate_subset_leg (h : .grid ϑ ∈ θ) : p.stateSet (y.prestate θ) ⊆ p.leg y H ϑ := by
  cases y with
  | state Y => exact subset_union_left
  | win x => exact (stateSet_prestate_win x).trans (inter_subset_inter subset_union_left (World.meet_subset_of_mem h))

/-- The window of a main cofactor contains its half, cut by its tag. -/
theorem half_inter_subset_leg : H ∩ ϑ.set w.σ ⊆ p.leg y H ϑ := by
  cases y
  exacts [subset_union_right, inter_subset_inter_right subset_union_right]

theorem leg_subset_untagged : p.leg y H ϑ ⊆ p.cset y ∪ H := by
  cases y
  exacts [union_subset_union_right inter_subset_left, inter_subset_left]

/-- Lemma 24.45(c): the window of a main cofactor lies in every set that contains its tag and, if its carrier is a
state, that state. -/
theorem leg_subset {Ω : Finset X} (hϑ : ϑ.set w.σ ⊆ Ω) (h : ∀ Y, y = .state Y → p.stateSet Y ⊆ Ω) :
    p.leg y H ϑ ⊆ Ω := by
  cases y with
  | state Y => exact union_subset (h Y rfl) (inter_subset_right.trans hϑ)
  | win x => exact inter_subset_right.trans hϑ

/-- **Lemma 24.45(b).** More tags make the set of a move smaller, and its old part too. -/
theorem move_prestate_antitone (y : Cont w.p Nd C) (h : θ ⊆ θ') (a : Bool) (ς : Opt C w.At) :
    p.moveSet (y.prestate θ') a ς ⊆ p.moveSet (y.prestate θ) a ς ∧
      w.ground.ztermSet (p.oldPart (y.prestate θ') a ς) ⊆ w.ground.ztermSet (p.oldPart (y.prestate θ) a ς) := by
  cases y with
  | state Y => exact ⟨Subset.rfl, Subset.rfl⟩
  | win x =>
    simp only [Cont.prestate, moveSet_plain, oldPart_plain, Ground.ztermSet_cut, and_self]
    exact inter_subset_inter_right (Ground.ztermSet_antitone (insert_subset_insert _ h))

end Datum

variable {d d' : Leg w.p Nd C}

namespace Sized

variable {G : Sized w}

theorem IsLeg.planeTag (h : G.IsLeg d) : w.PlaneTag G.me d.y.plane d.ϑ := ⟨h.tag, h.fits⟩

/-- The carrier of a cofactor index, with its own tag and that of another index of the same noise product, gives a
state. -/
theorem IsLeg.isState_pair (h : G.IsLeg d) (h' : G.IsLeg d') (e : d'.y.plane = d.y.plane) :
    G.IsState d.y.plane.slot (d.y.x.prestate {.grid d.ϑ, .grid d'.ϑ}) :=
  h.name.cont.isState h.name.plane.id h.planeTag (e ▸ h'.planeTag)

theorem IsLeg.isState (h : G.IsLeg d) : G.IsState d.y.plane.slot d.taggedState := by
  simpa only [Leg.taggedState, pair_eq_singleton] using h.isState_pair h rfl

end Sized

namespace Sys

variable {N : Sys w}

/-- **Lemma 24.44(b).** The set ins(d) is sheet-feasible. -/
theorem real_inside (h : N.IsLeg d) : w.ground.Real N.me (N.inside d) := by
  have := w.p.le_nS
  simpa only [inside, pair_eq_singleton] using World.real_tags h.name.plane.id
    ((World.fresh_zeta (z := N.enc₂ d.y) (a := d.a) h.name.plane.pass h.core).mono (fun _ => (·.near)) (by omega))
    h.planeTag h.planeTag

/-- So is btw(d, d'), for cofactor indices of opposite noise factors with different names. -/
theorem real_between (h : N.IsLeg d) (h' : N.IsLeg d') (e : d'.lane = (d.y.plane, !d.a)) (ne : d'.y ≠ d.y) :
    w.ground.Real N.me (N.between d d') := by
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have hz : N.enc₂ d'.y ≠ N.enc₂ d.y := fun eq => ne (N.enc₂_inj _ _ h'.name h.name e eq)
  have hK := h.core
  have hK' := h'.core
  rw [e, e'] at hK'
  refine World.real_tags h.name.plane.id (Fresh.mono ?_ (fun _ => World.PlaneLit.near) w.p.le_nS) h.planeTag
    (e ▸ h'.planeTag)
  generalize d.a = a at *
  cases a
  exacts [World.fresh_zeta₂ h.name.plane.pass hK hK' hz.symm, World.fresh_zeta₂ h.name.plane.pass hK' hK hz]

/-- Lemma 24.44(c): ins(d) lies inside the half and the tag. -/
theorem meet_inside_subset_half : w.meet (N.inside d) ⊆ N.half d ∩ d.ϑ.set w.σ := by
  rw [inside, World.meet_union, World.meet_ofTerm, World.meet_grid]
  exact inter_subset_inter_right World.meet_zeta_subset

theorem half_inter_subset_cofactorWindow : N.half d ∩ d.ϑ.set w.σ ⊆ N.cofactorWindow d := Datum.half_inter_subset_leg

/-- The set ins(d) lies inside the window of the main cofactor. -/
theorem meet_inside_subset : w.meet (N.inside d) ⊆ N.cofactorWindow d :=
  meet_inside_subset_half.trans half_inter_subset_cofactorWindow

/-- Lemma 24.44(c): btw(d, d') lies inside the halves and tags of both indices. -/
theorem meet_between_subset (e : d'.lane = (d.y.plane, !d.a)) :
    w.meet (N.between d d') ⊆ N.half d ∩ d.ϑ.set w.σ ∩ (N.half d' ∩ d'.ϑ.set w.σ) := by
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  rw [between, World.meet_union, World.meet_ofTerm, World.meet_pair, inter_inter_inter_comm, half, half, e, e']
  refine inter_subset_inter_right ?_
  cases d.a
  exacts [World.meet_zeta₂_subset, World.meet_zeta₂_subset.trans_eq (inter_comm _ _)]

theorem cofactorWindow_subset_untagged : N.cofactorWindow d ⊆ N.untaggedWindow d := Datum.leg_subset_untagged

theorem meet_zeta_subset_untagged : w.σ.meet (w.zeta N.me d.y.plane (N.enc₂ d.y) d.a d.K) ⊆ N.untaggedWindow d :=
  World.meet_zeta_subset.trans subset_union_right

end Sys

end Pke.IndependentFactors.Noise
