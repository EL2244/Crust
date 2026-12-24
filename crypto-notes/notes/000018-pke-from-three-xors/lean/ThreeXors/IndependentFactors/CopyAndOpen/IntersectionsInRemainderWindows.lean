import ThreeXors.IndependentFactors.CopyAndOpen.ComposingCopies
import ThreeXors.IndependentFactors.CopyAndOpen.IntersectionsInCopyWindows

/-! # The windows of openings and of copied unknown terms are large

The first half is Lemma 21.18: in the opening along strings, the factors, remainders and cofactors lie on large windows.

The second half treats the coefficients of unknown terms, which are copied twice (`Joining`). The first copy moves each
to a cut of its own, and the second to the cut at which they are merged. Here some remainders and cofactors are large
only within the window of a known table (`Joining.Good.rest_le`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X Cell Name Ta Ta' Nm Nm' : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X}
  {T : PadTree X} {own : Lit Nd C → Prop} {ω : Fin 2 → C.Label}

/-- Whether an aggregate of a copy holds left components (0) or right components (1). -/
def aggregateSide {Cl : Type} : Cl ⊕ Cl → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1

/-- The factors of an opening have large windows, with one label for each side. A left window and a right window also
meet in a large set, unless they belong to the same box and name. These are the conclusions of Lemma 21.18(a) and
(b). -/
structure Open.PairsInside (ο : Open X Cell Name) (σ : System Nd C X) (own : Lit Nd C → Prop) (ω : Fin 2 → C.Label) :
    Prop where
  pair : ∀ κ x c a, Inside σ (Held own (ω a)) 4 univ (ο.pair κ x c a)
  cross : ∀ κ x c κ' x' c', (κ, x) ≠ (κ', x') → Inside σ own 8 univ (ο.pair κ x c 0 ∩ ο.pair κ' x' c' 1)

namespace Renaming
variable {m : ℕ} {Kd : Type} (ρ : Renaming T Cell m Kd Ta Nm)

/-- The hypotheses of **Lemma 21.18.** The mask system is node-based, the two targets are signed for pools that do not
conflict, and the names are distinct. -/
structure Good (σ : System Nd C X) (own : Bool → Lit Nd C → Prop) (ω : Fin 2 → C.Label) : Prop where
  tree : NodeBased σ T
  scratch : ∀ b, (ρ.code b).Signed σ (own b) ω
  apart : Apart (own false) (own true)
  home : Function.Injective ρ.home.uncurry
  name : Function.Injective ρ.name.uncurry

variable {ρ} {own : Bool → Lit Nd C → Prop} (h : ρ.Good σ own ω)
include h

/-- The pool of either target does not conflict with that of the other. -/
theorem Good.apart_not (b : Bool) : Apart (own (!b)) (own b) := by
  cases b
  exacts [h.apart.symm, h.apart]

omit h in
/-- Each of the two pools lies in their union. -/
theorem own_le (b : Bool) : own b ≤ own false ⊔ own true := by
  cases b
  exacts [le_sup_left, le_sup_right]

/-- **Lemma 21.18(a).** The windows at a string take four literals from the pool of its own target, all satisfied by the
label of their side. -/
theorem Good.inside_own (κ x c a) : Inside σ (Held (own x.odd) (ω a)) 4 univ (ρ.win κ x c a) :=
  ((h.scratch _).side ..).pairWin h.tree c

/-- The windows at a string take four literals from the two pools together. -/
theorem Good.inside_win (κ x c a) : Inside σ (Held (own false ⊔ own true) (ω a)) 4 univ (ρ.win κ x c a) :=
  (h.inside_own κ x c a).mono (inf_le_inf_right _ (own_le _)) le_rfl subset_rfl subset_rfl

/-- **Lemma 21.18(b).** A left and a right window at different pairs of a box and a string meet in a large set. Either
they have different names in one target, or they use different pools. -/
theorem Good.inside_inter {κ κ' x x'} (ne : (κ, x) ≠ (κ', x')) (c c') :
    Inside σ (own false ⊔ own true) 8 univ (ρ.win κ x c 0 ∩ ρ.win κ' x' c' 1) := by
  by_cases e : x.odd = x'.odd
  · refine (Inside.pairWin_inter (c := 3) ?_ h.tree c c').mono (own_le x'.odd) (by omega) subset_rfl subset_rfl
    exact e ▸ (h.scratch _).cross _ _ (h.home.ne ne)
  · refine ((h.inside_own κ x c 0).inter (h.inside_own κ' x' c' 1) (Apart.mono ?_ inf_le_left inf_le_left)).mono
      (sup_le (inf_le_left.trans (own_le _)) (inf_le_left.trans (own_le _))) le_rfl subset_rfl subset_rfl
    exact Bool.eq_not.2 e ▸ h.apart_not _

variable [Fintype Cell] [DecidableEq Cell] [Fintype Kd]

/-- If different names get different strings, then the factors of the opening have large windows. -/
theorem Good.pairsInside {nm : Name → Word m} (inj : Function.Injective nm) :
    (ρ.opening nm).PairsInside σ (own false ⊔ own true) ω :=
  ⟨fun _ _ => h.inside_win _ _, fun _ _ c _ _ c' ne =>
    h.inside_inter (fun e => ne (Prod.ext (Prod.mk.inj e).1 (inj (Prod.mk.inj e).2))) c c'⟩

/-- **Lemma 21.18(c).** The remainders of the opening lie on windows that are large with ten literals. An edge leads
from one target to the other, so the old and the new terms cannot conflict. -/
theorem Good.rest_le (nm : Name → Word m) (κ x) :
    (ρ.opening nm).rest κ x ≤ span (Inside σ (own false ⊔ own true) 10 univ) := by
  have short (b) := (h.scratch b).toShort
  -- Two edges in one class have the same bit, so they start from different products.
  have ne {o o' : Cell × Step m} (e : o ≠ o') (e' : ρ.plan.cls o = ρ.plan.cls o') :
      (o.1, o.2.parent) ≠ (o'.1, o'.2.parent) :=
    fun eq => e (Prod.ext (Prod.mk.inj eq).1 (Prod.ext (Subtype.ext (congrArg (·.2.1) eq)) (Prod.mk.inj e').2))
  -- A set that is large for the new target meets an old window in a large set.
  have near (st : Step m) (c a W) (hW : Inside σ (own st.child.odd) 6 univ W) :
      Inside σ (own false ⊔ own true) 10 univ (W ∩ ρ.win κ st.parent c a) :=
    (hW.univ_inter (h.inside_own κ st.parent c a) ((h.apart_not _).mono le_rfl inf_le_left)).mono
      (sup_le (inf_le_left.trans (own_le _)) (own_le _)) le_rfl subset_rfl subset_rfl
  -- The remainder of the pad at the empty string (Lemma 21.17(a)).
  refine sup_le (((ρ.root κ).free_le h.tree ((short false).cell 1) fun y y' e => (short false).pair 1 _ _ fun e' =>
    e (Prod.ext rfl (Prod.mk.inj (@h.name (_, _) (_, _) e')).2)).trans (span_mono fun W hW =>
      hW.mono le_sup_left (by omega) subset_rfl inter_subset_right)) (iSup_le fun st => ?_)
  -- The remainder of the copy along an edge (Lemma 21.17(b)).
  refine ρ.plan.rest_le h.tree ⟨?_, ?_⟩ (short _) ?_ ?_ ?_ ?_
  iterate 2 exact fun i i' y y' e e' =>
    have := Prod.mk.inj (@h.name (_, _) (_, _) e')
    ⟨Prod.ext e this.1, this.2⟩
  · rintro ⟨o, c⟩ ⟨_, c'⟩ e e' ⟨⟩
    exact (h.inside_inter (ne e e') c c').mono le_rfl (by omega) subset_rfl subset_rfl
  · rintro ⟨_, c⟩ ⟨o, c'⟩ e e' ⟨⟩
    exact (h.inside_inter (ne e e').symm c c').mono le_rfl (by omega) subset_rfl subset_rfl
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact near st c 0 W hW
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact near st c 1 W (hW.mono le_rfl (by omega) subset_rfl subset_rfl)

/-- The cofactor of an aggregate is zero unless the box has its kind, and it lies on large windows of the opposite side
(Lemma 21.18(d)). -/
theorem Good.cof_le (nm : Name → Word m) (κ x) (l : Kd × Bool ⊕ Kd × Bool) :
    (ρ.opening nm).cof κ x l ≤ span fun W => ρ.kind κ = (l.elim id id).1 ∧
      Inside σ (Held (own false ⊔ own true) (ω (aggregateSide l).rev)) 4 univ W := by
  refine iSup_le fun st => ?_
  cases l
  exacts [ρ.plan.cof_inl_le _ fun _ _ e => ⟨congrArg Prod.fst e, h.inside_win ..⟩,
    ρ.plan.cof_inr_le _ fun _ _ e => ⟨congrArg Prod.fst e, h.inside_win ..⟩]

end Renaming

omit [Fintype X] in
/-- Multiplying by the known table of an unknown term intersects each window with a window of that table. -/
theorem Debts.space_mul_le (δ : Debts X Cell Name) (d : δ.Debt) {p q : Finset X → Prop} {V : Keys.Sub X}
    (hV : V ≤ span q) (h : ∀ be W, q W → p (δ.win d be ∩ W)) : δ.space d * V ≤ span p :=
  (mul_le_mul' (iSup_le fun be => Bl_le_span (p := fun W => ∃ be, δ.win d be = W) ⟨be, rfl⟩) hV).trans
    (span_mul_le (by rintro _ W ⟨be, rfl⟩; exact h be W))

/-- The choices for copying the coefficients of unknown terms twice. The terms are sorted into classes by their `use`.
The first copy takes each term to the target `scratch` of its class, under its own name `home`. The second takes it to
`target`, where it can be merged with others. Both copies keep the set `Y` in all windows. -/
structure Joining (δ : Debts X Cell Name) (ο : Open X Cell Name) (T : PadTree X) (U Ta Nm Ta' Nm' : Type) : Type where
  use : δ.Debt → U
  Y : δ.Debt → Finset X
  Y_win : ∀ d be, Y d ⊆ δ.win d be
  Y_pair : ∀ d c a, Y d ⊆ ο.pair (δ.cell d) (δ.name d) c a
  scratch : U → Target X Ta Nm
  home : δ.Debt → Ta
  /-- The origin name and the names of the pads in the first copy, as in `Plan`. -/
  org₀ : Nm
  nameA : δ.Be × ο.Comp → T.Node → Nm
  nameB : ο.Comp → T.Node → Nm
  /-- The target, the primary name, the origin name and the names of the pads in the second copy. -/
  target : δ.Debt → Target X Ta' Nm'
  ta : δ.Debt → Ta'
  org : δ.Debt → Nm'
  name : T.Node × T.Node → T.Node → Nm'

namespace Joining
variable {δ : Debts X Cell Name} {ο : Open X Cell Name} {U : Type} (η : Joining δ ο T U Ta Nm Ta' Nm')

/-- The plan of the first copy, whose new windows no longer involve those of the known table. -/
def first : Plan (δ.pairs ο) T U Ta Nm where
  cls := η.use
  D := η.Y
  D_left _ := subset_inter (η.Y_win ..) (η.Y_pair ..)
  D_right _ := η.Y_pair ..
  target d := η.scratch (η.use d)
  ta := η.home
  org _ := η.org₀
  nameA i := η.nameA i.2
  nameB j := η.nameB j.2

/-- The plan of the second copy, which leads to the final cut. -/
def second : Plan η.first.next T U Ta' Nm' where
  cls := η.use
  D := η.Y
  D_left _ := subset_union_left
  D_right _ := subset_union_left
  target := η.target
  ta := η.ta
  org := η.org
  nameA i := η.name i.2
  nameB j := η.name j.2

/-- The conditions under which the two copies have large windows. Successive cuts use pools that do not conflict: `own`
for the opening, `own₁` for the first copy and `own₂` for the second. Different terms of one class open different
products and have different names, and the names of the pads are distinct. -/
structure Good (σ : System Nd C X) (own : Lit Nd C → Prop) (own₁ : U → Lit Nd C → Prop)
    (own₂ : δ.Debt → Lit Nd C → Prop) (ω ω₁ : Fin 2 → C.Label) : Prop where
  tree : NodeBased σ T
  pairs : ο.PairsInside σ own ω
  scratch : ∀ u, (η.scratch u).Signed σ (own₁ u) ω₁
  short : ∀ d, (η.target d).Short σ (own₂ d)
  apart₁ : ∀ u, Apart (own₁ u) own
  apart₂ : ∀ d, Apart (own₂ d) (own₁ (η.use d))
  /-- Different terms of one class differ in their box or in the name at which it is opened. -/
  debt : ∀ d d', η.use d = η.use d' → δ.cell d = δ.cell d' → δ.name d = δ.name d' → d = d'
  /-- Different terms of one class have different names in the first copy. -/
  home : ∀ d d', η.use d = η.use d' → η.home d = η.home d' → d = d'
  nameA : Function.Injective η.nameA.uncurry
  nameB : Function.Injective η.nameB.uncurry
  name : Function.Injective η.name.uncurry

variable [Fintype U]

/-- The two copies together. -/
@[reducible] noncomputable def copy : Copy (δ.pairs ο) := η.first.copy.comp η.second.copy

/-- Pads realize the two copies. -/
theorem holds {idx size s : ℕ} {ε : ℝ} (pad : T.Holds idx size s ε) [Nonempty δ.Be] : η.copy.Holds s
    (2 * Fintype.card (δ.Be × ο.Comp) * ε + 2 * Fintype.card (T.Node × T.Node) * ε) :=
  η.first.join_holds η.second pad (fun d => card_fiber_fst d) fun d => (card_fiber_fst d).trans
    (Fintype.card_le_of_surjective _ Prod.snd_surjective)

omit [Fintype X] in
/-- An unknown term has at most one post for each component in each of the two copies. -/
theorem card_post_le (d : δ.Debt) : Fintype.card (η.copy.Post d) ≤
    Fintype.card (δ.Be × ο.Comp) + Fintype.card ο.Comp + 2 * Fintype.card (T.Node × T.Node) := by
  simp only [Fintype.card_sum, two_mul]
  exact Nat.add_le_add (Nat.add_le_add (card_fiber_fst _) (card_fiber_fst _))
    (Nat.add_le_add (card_fiber_fst _) (card_fiber_fst _))

omit [Fintype X] in
/-- The final factors respect the primary cut of `target`, whatever the origin name is. So these windows survive
merging. -/
theorem pairWin_subset_out (d : δ.Debt) {Y : Finset X} (h : Y ⊆ η.Y d) (y a) :
    pairWin T Y ((η.target d).side (η.ta d)) y a ⊆ η.copy.out d y a :=
  η.second.pairWin_subset_out h y a

variable {η} {own₁ : U → Lit Nd C → Prop} {own₂ : δ.Debt → Lit Nd C → Prop} {ω₁ : Fin 2 → C.Label}
  (h : η.Good σ own own₁ own₂ ω ω₁)
include h

omit [Fintype U] in
/-- A left window of a coefficient is large in a window of its known table. -/
theorem Good.inside_left (i : (δ.pairs ο).A) :
    Inside σ (Held own (ω 0)) 4 (δ.win i.1 i.2.1) ((δ.pairs ο).α i) := (h.pairs.pair ..).inter_left _

omit [Fintype U] in
/-- The windows after the first copy are large outright. -/
theorem Good.inside_next (d c a) : Inside σ (Held (own₁ (η.use d)) (ω₁ a)) 4 univ
    (pairWin T (η.Y d) ((η.scratch (η.use d)).side (η.home d)) c a) := ((h.scratch _).side ..).pairWin h.tree c

/-- The remainder lies on windows that are large with ten literals, either outright or in a window of a known table of
the same class. The pool of the second copy never occurs together with that of the opening. -/
theorem Good.rest_le (d : δ.Debt) : η.copy.rest d ≤ span fun W =>
    (∃ d' be, η.use d' = η.use d ∧ Inside σ (own ⊔ own₁ (η.use d)) 10 (δ.win d' be) W) ∨
      Inside σ (own ⊔ own₁ (η.use d)) 10 univ W ∨ Inside σ (own₁ (η.use d) ⊔ own₂ d) 10 univ W := by
  -- Different terms of one class start from different products, and have different names after the first copy.
  have ne {d d'} (e : d ≠ d') (e' : η.use d = η.use d') : (δ.cell d, δ.name d) ≠ (δ.cell d', δ.name d') :=
    fun eq => e (h.debt _ _ e' (Prod.mk.inj eq).1 (Prod.mk.inj eq).2)
  have cross {d d'} (e : d ≠ d') (e' : η.use d = η.use d') (c c') :
      Inside σ (own₁ (η.use d')) 7 univ (η.first.next.α (d, c) ∩ η.first.next.β (d', c')) := by
    have := (h.scratch (η.use d')).cross _ _ fun eq => e (h.home _ _ e' eq)
    refine Inside.pairWin_inter (c := 3) (S := (η.scratch (η.use d)).side (η.home d))
      (S' := (η.scratch (η.use d')).side (η.home d')) ?_ h.tree c c'
    rwa [e']
  -- Apply Lemma 21.17(b) to both copies.
  refine sup_le (η.first.rest_le h.tree ⟨?_, ?_⟩ (h.scratch _).toShort ?_ ?_ ?_ ?_)
    (η.second.rest_le h.tree ⟨?_, ?_⟩ (h.short d) ?_ ?_ ?_ ?_)
  -- In the first copy, the names of the pads are distinct.
  · exact fun i i' y y' e e' => have := Prod.mk.inj (@h.nameA (_, _) (_, _) e'); ⟨Prod.ext e this.1, this.2⟩
  · exact fun i i' y y' e e' => have := Prod.mk.inj (@h.nameB (_, _) (_, _) e'); ⟨Prod.ext e this.1, this.2⟩
  -- Its cross terms are large in a window of the known table on their left.
  · rintro ⟨d', be, c⟩ ⟨_, c'⟩ e e' ⟨⟩
    exact .inl ⟨d', be, e', ((h.pairs.cross _ _ c _ _ c' (ne e e')).inter_left _).mono le_sup_left (by omega)
      subset_rfl (inter_assoc ..).ge⟩
  · rintro ⟨_, be, c⟩ ⟨d', c'⟩ e e' ⟨⟩
    exact .inl ⟨_, be, rfl, ((h.pairs.cross _ _ c _ _ c' (ne e e').symm).inter_left _).mono le_sup_left (by omega)
      subset_rfl (inter_assoc ..).ge⟩
  -- The old windows meet sets that are large for the first target in large sets.
  · rintro ⟨_, be, c⟩ W ⟨⟩ hW
    exact .inl ⟨_, be, rfl, (hW.univ_inter (h.inside_left (_, be, c)) ((h.apart₁ _).mono le_rfl inf_le_left)).mono
      (sup_le_sup_right inf_le_left _) le_rfl subset_rfl subset_rfl⟩
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact .inr (.inl ((hW.univ_inter (h.pairs.pair _ _ c 1) ((h.apart₁ _).mono le_rfl inf_le_left)).mono
      (sup_le_sup_right inf_le_left _) (by omega) subset_rfl subset_rfl))
  -- The same three points for the second copy, where no known table is left.
  iterate 2 exact fun i i' y y' e e' =>
    have := Prod.mk.inj (@h.name (_, _) (_, _) e')
    ⟨Prod.ext e this.1, this.2⟩
  · rintro ⟨d', c⟩ ⟨_, c'⟩ e (e' : η.use _ = η.use _) ⟨⟩
    exact .inr (.inl ((cross e e' c c').mono le_sup_right (by omega) subset_rfl subset_rfl))
  · rintro ⟨_, c⟩ ⟨d', c'⟩ e (e' : η.use _ = η.use _) ⟨⟩
    exact .inr (.inl ((cross e.symm e'.symm c c').mono ((congrArg own₁ e').le.trans le_sup_right) (by omega)
      subset_rfl subset_rfl))
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact .inr (.inr ((hW.univ_inter (h.inside_next _ c 0) ((h.apart₂ _).mono le_rfl inf_le_left)).mono
      (sup_le_sup_right inf_le_left _) le_rfl subset_rfl subset_rfl))
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact .inr (.inr ((hW.univ_inter (h.inside_next _ c 1) ((h.apart₂ _).mono le_rfl inf_le_left)).mono
      (sup_le_sup_right inf_le_left _) (by omega) subset_rfl subset_rfl))

/-- When terms with one target and different origin names are merged, the cross terms lie on large windows. -/
theorem Good.cross_le {M : Type} (tgt : δ.Debt → M) (t : M) {τ : Target X Ta' Nm'} {own' : Lit Nd C → Prop}
    (short : τ.Short σ own') (same : ∀ d, tgt d = t → η.target d = τ) (inj : Set.InjOn η.org {d | tgt d = t}) :
    η.copy.cross tgt t ≤ span (Inside σ own' 7 univ) :=
  η.second.cross_le tgt t h.tree short same inj

omit h in
/-- The class and the side of an aggregate of either copy. -/
def mark (l : (U ⊕ U) ⊕ U ⊕ U) : U × Fin 2 := ((l.elim id id).elim id id, aggregateSide (l.elim id id))

/-- The cofactor of an aggregate is zero unless the term has its class, and it lies on windows that are large with four
literals. For the right aggregate of the first copy, they are large only in a window of the term's known table. -/
theorem Good.cof_le (d) (l : (U ⊕ U) ⊕ U ⊕ U) : η.copy.cof d l ≤ span fun W => η.use d = (mark l).1 ∧
    if l.isRight then Inside σ (Held (own₁ (η.use d)) (ω₁ (mark l).2.rev)) 4 univ W
    else if (mark l).2 = 0 then Inside σ (Held own (ω 1)) 4 univ W
    else ∃ be, Inside σ (Held own (ω 0)) 4 (δ.win d be) W := by
  rcases l with (u | u) | u | u
  · exact η.first.cof_inl_le u fun j _ e => ⟨e, h.pairs.pair ..⟩
  · exact η.first.cof_inr_le u (by rintro i ⟨⟩ e; exact ⟨e, _, h.inside_left i⟩)
  · exact η.second.cof_inl_le u (by rintro j ⟨⟩ e; exact ⟨e, h.inside_next ..⟩)
  · exact η.second.cof_inr_le u (by rintro j ⟨⟩ e; exact ⟨e, h.inside_next ..⟩)

end Joining

end Pke.IndependentFactors
