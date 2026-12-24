import ThreeXors.Compression.NoiseSpaces.AssignmentsWithPrescribedSigns
import ThreeXors.IndependentFactors.CopyAndOpen.IntersectionsInCopyWindows
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.WindowsOfErrorTerms

/-! # Factor tools and names for a noise design

Definition 25.9 and Lemma 25.14. Factor tools (`Tools`), a factor naming (`Names`) and the targets of the helpers are
put together into a `Coding`. It is good if the tools and the names are (`coding_good`). The main point is that large
windows are absorbed by the base space, because one label anchors all the sets that are intersected. -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Noise Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X} {N : Sys w}

/-- Factor tools with `b` stages (Definition 25.9): for each sort two codes for the opening, one code for the first copy
and descent data for the sharing. The number `lam` is the length of the keys of the pads. -/
structure Tools (σ : System Nd C X) : Type 1 where
  (lam b : ℕ)
  rename : Srt → Bool → Code C
  scratch : Srt → Code C
  fall : Srt → Fall σ

/-- The condition (Disjoint sources) of Definition 25.9, for the sheet `c`: the pools of a sort consist of its factor
literals, and conflict neither with each other nor with the upper codes of its helpers. Here n_b is at least 42, where
the paper has 30. -/
structure Tools.Good (τ : Tools w.σ) (c : Bool) : Prop where
  -- the pools of a sort consist of its factor literals
  rename : ∀ s b l, (τ.rename s b).Own l → w.ground.flagOf l = some (c, some s)
  scratch : ∀ s l, (τ.scratch s).Own l → w.ground.flagOf l = some (c, some s)
  fall : ∀ s l, (τ.fall s).OwnBelow τ.b l → w.ground.flagOf l = some (c, some s)
  -- they do not conflict with each other or with the upper codes of its two helpers
  apart_rename : ∀ s, Apart (Nd := Nd) (τ.rename s false).Own (τ.rename s true).Own
  apart_scratch : ∀ s b, Apart (Nd := Nd) (τ.scratch s).Own (τ.rename s b).Own
  apart_fall : ∀ s, Apart ((τ.fall s).OwnBelow τ.b) (τ.scratch s).Own
  apart_high : ∀ s e, Apart (w.codes.high c (s, e)).Own fun l => (τ.rename s false).Own l ∨ (τ.rename s true).Own l ∨
    (τ.scratch s).Own l ∨ (τ.fall s).OwnBelow τ.b l
  apart_kinds : ∀ s, Apart (Nd := Nd) (w.codes.high c (s, false)).Own (w.codes.high c (s, true)).Own
  -- the descent data have `b` stages with different sources
  top : ∀ s, (τ.fall s).Λ.B = τ.b + 1
  distinct : ∀ s, (τ.fall s).Distinct τ.b
  /-- Base terms may have enough literals for the three sets that Lemma 25.14(b) intersects, with 4 + 8 + 30. -/
  le_nB : 42 ≤ w.p.nB

namespace Data
variable (D : Data N) (S : Keys.Sub X)

/-- A factor naming (Definition 25.9): bit strings of length at most `m` for the unknown terms, chunk strings for the
indices of the gadgets, and words of length `l` for the components of the products that are shared. -/
structure Names (lam : ℕ) : Type where
  (m l : ℕ)
  bits : (D.geo S).Debt → Word m
  home : (D.geo S).Cell → Word m → Wd C
  node : (Nd × D.J) × (Nd × D.J) × (Nd × D.J) → Wd C
  name : (D.geo S).Name → Wd C
  debt : (D.geo S).Debt → Wd C
  blank : Wd C
  comp : Naming ((D.geo S).Prim × (w.σ.padTree D.J w.σ.last lam).Node × (w.σ.padTree D.J w.σ.last lam).Node) C.Chunk l

variable {D S}

/-- The names are injective, and there are enough regions for the names that the sharing forms from them. -/
structure Names.Good {τ : Tools w.σ} (ν : D.Names S τ.lam) : Prop where
  bits : ν.bits.Injective
  home : ν.home.uncurry.Injective
  node : ν.node.Injective
  name : ν.name.Injective
  debt : ν.debt.Injective
  short : ∀ s, (τ.fall s).width τ.b ν.l ≤ (τ.fall s).k

variable (D S)

/-- The sort of a noise factor. -/
noncomputable def sort (l : N.chart.Lane) : Srt := Noise.Lane.sort N.me (l.1.1, l.2)

/-- The row of an unknown term in Definition 25.7, counted from 0, and the form of the helper tag of its name. With the
sort they make up its class, which is finer than in the paper. -/
def kind : (D.geo S).Debt → Fin 7 × Form
  | .inl (.root .., _) => (0, .final)
  | .inl (.leg .., _) => (1, .coarse)
  | .inl (.half _ _ _ a, _) => (2, .half a)
  | .inl (.tail _ _ _ σ _, _) => (3, σ.1.t.form)
  | .inr (.mask ..) => (4, .none)
  | .inr (.leg ..) => (5, .none)
  | .inr (.shift _) => (6, .none)

/-- The target of a helper (Definition 25.5(vi)). In the lower zone its two sides are the set named by the old part of
the factor content and the complement of that set. In the upper zone all its sets come from the upper code. -/
noncomputable def target (h : Helper) : Target X (D.geo S).Name (Wd C) where
  plus n := N.named h (N.oldOf (D.helperNameOf n).c) ∪
    w.σ.zone .high ∩ (w.codes.high N.me h).named w.σ true none (N.enc₃ (D.helperNameOf n))
  minus n := w.σ.low \ N.named h (N.oldOf (D.helperNameOf n).c) ∪
    w.σ.zone .high ∩ (w.codes.high N.me h).named w.σ false none (N.enc₃ (D.helperNameOf n))
  E a := w.σ.zone .high ∩ ((w.codes.high N.me h).target w.σ).E a
  g a x := w.σ.zone .high ∩ ((w.codes.high N.me h).target w.σ).g a x
  g_subset _ _ := Finset.inter_subset_inter_left (Target.g_subset ..)
  disjoint_E _ _ e := (Target.disjoint_E _ e).mono Finset.inter_subset_right Finset.inter_subset_right
  disjoint_plus_E _ _ := disjoint_zone_high (Datum.named_subset_low ..) (Target.disjoint_plus_E (Code.target ..) ..)
  disjoint_minus_E _ _ := disjoint_zone_high Finset.sdiff_subset (Target.disjoint_minus_E (Code.target ..) ..)
  disjoint_plus_minus _ := disjoint_zones (Datum.named_subset_low ..) Finset.sdiff_subset Finset.disjoint_sdiff
    (Target.disjoint_plus_minus (Code.target ..) ..)

/-- The helper that a frame is, with an arbitrary value for the frame that is not a helper. -/
def helperOf (g : Frame) : Helper := g.elim default Prod.snd

variable {S}

/-- The coding given by factor tools and a factor naming. -/
@[reducible] noncomputable def coding (τ : Tools w.σ) (ν : D.Names S τ.lam) : Coding (D.geo S) w.σ where
  Sr := Srt
  Cl := Srt × Fin 7 × Form
  J := D.J
  lam := τ.lam
  m := ν.m
  b := τ.b
  l := ν.l
  sort := sort
  cls d := (sort ((D.geo S).lane (Geo.target d)), D.kind S d)
  rename := τ.rename
  scratch := τ.scratch
  fall := τ.fall
  target g := D.target S (helperOf g)
  core := .refl _
  bits := ν.bits
  home := ν.home
  node := ν.node
  name := ν.name
  debt := ν.debt
  blank := ν.blank
  comp := ν.comp
  debt_win := carrier_subset_debtWin
  debt_cell := carrier_subset_cellWin

variable {D}

/-- The half H_a of a name and a node pair lies in both nodes and in side `a` of the target of the helper. -/
theorem helperHalf_subset_target (n : (D.geo S).Name) (lam : Cores w D.J) (a) :
    N.helperHalf (helperIndexOf N (D.helperNameOf n) lam) a ⊆
      w.σ.la lam.1.1 ∩ w.σ.la lam.2.1 ∩ (D.target S ((D.helperNameOf n).helper N.me)).side n (Setting.ix a) :=
  fun x hx => by
  by_cases hz : x ∈ w.σ.low
  · rw [Sys.mem_helperHalf_lower hz] at hx
    refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨System.low_subset_la lam.1.1.2 hz,
      System.low_subset_la lam.2.1.2 hz⟩, ?_⟩
    cases a
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hz, fun h => Bool.false_ne_true (hx.1 h)⟩)
    · exact Finset.mem_union_left _ (hx.2 rfl)
  · obtain ⟨core, coded⟩ := (Sys.mem_helperHalf_upper hz).1 hx
    replace core := (Ground.mem_meet (w := w.ground)).1 core
    simp only [helperIndexOf, coreAtoms, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at core
    refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 core.2, ?_⟩
    cases a <;> exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨Finset.mem_compl.2 hz,
      Finset.mem_inter.2 ⟨core.1, coded⟩⟩)

/-- The upper bound on the window w_a in Lemma 25.6(c). It lets the new factors of (G3) and (G5) be planted at the
name. -/
theorem helperWindow_subset_target (n : (D.geo S).Name) (lam : Cores w D.J) (a) :
    N.helperWindow (helperIndexOf N (D.helperNameOf n) lam) a ⊆ N.contentWindow (D.helperNameOf n).c ∪
      w.σ.la lam.1.1 ∩ w.σ.la lam.2.1 ∩ (D.target S ((D.helperNameOf n).helper N.me)).side n (Setting.ix a) := by
  cases a
  exacts [Finset.union_subset_union_right (helperHalf_subset_target n lam false),
    Finset.union_subset_union_right (Finset.inter_subset_left.trans (helperHalf_subset_target n lam true))]

/-- The form recorded in the class of an unknown term at a stack is the form of the tag of its site. -/
theorem kind_form (x : (D.geo S).VDebt) (e) : (D.kind S (.inl (x, e))).2 = x.site.1.t.form := by
  cases x <;> rfl

variable {ω : C.Label} {sign : Bool → Bool}

/-- The window of the unknown factor is (1, 4)-anchored under a signed label whose input sign is that of the helper
tag. -/
theorem unknownFactorWin_anchored (d : (D.geo S).Debt)
    (hω : w.ground.Signed N.me (sort ((D.geo S).lane (Geo.target d))) sign ω) (tag : sign false = (D.kind S d).2.sign) :
    w.ground.Holds N.me (sort ((D.geo S).lane (Geo.target d))) ω 1 4 ((D.geo S).unknownFactorWin (Geo.target d)) := by
  rcases d with ⟨x, e⟩ | d
  · exact (tagSet_anchored x.site (hω.seated false) (kind_form x e ▸ tag ▸ hω.fits false)).mono
      Finset.subset_union_right
  · exact Ground.holds_univ.of_le

/-- The window of the known table is (1, 8)-anchored under a signed label whose input sign is that of the helper tag,
and whose edge sign tells whether the term is at a stack. This is the case analysis in the proof of Lemma 25.14(b). -/
theorem debtWin_anchored (num : D.Numbered) (d : (D.geo S).Debt)
    (hω : w.ground.Signed N.me (sort ((D.geo S).lane (Geo.target d))) sign ω) (tag : sign false = (D.kind S d).2.sign)
    (mark : sign true = d.isLeft) :
    w.ground.Holds N.me (sort ((D.geo S).lane (Geo.target d))) ω 1 8 (Geo.debtWin d) := by
  have cof := unknownFactorWin_anchored d hω tag
  have cell (v) (lam : Cores w D.J) := isHelperIndex_helperIndexOf (D.isHName_helperNameOf num (.inl v)) lam
  rcases d with ⟨_ | _ | _ | ⟨v, lam, lam', σ, h⟩, e⟩ | ⟨v, lam⟩ | ⟨v, lam, d, i, _, h⟩ | _
  -- in the rows (I) to (III) the window is that of the unknown factor
  · exact cof.of_le
  · exact cof.of_le
  · exact cof.of_le
  -- (IV): the window w₁ of an edge name with the same factor content and helper tag
  · obtain ⟨hc, ht⟩ := next_spot h
    have lane : (D.geo S).lane (Geo.target (.inl (.tail v lam lam' σ h, e))) = (D.geo S).lane (.inl v) :=
      congrArg contLane hc
    rw [lane] at hω ⊢
    replace tag : sign false = v.1.1.t.form.sign := ht ▸ tag
    exact (Sys.holds_helperWindow_true (cell v lam)
      ⟨hω.seated true, hω.seated false, hω.fits true, fun _ => tag ▸ hω.fits false⟩ mark).mono
      (Finset.subset_inter subset_rfl (helperWindow_subset_next h lam))
  -- (V) and (VI): the window w₀ of an edge name, whose helper has this sort or is the frame of the noise factor
  · exact (Sys.holds_helperWindow_false (cell v lam) (hω.seated true) (hω.fits true) mark).of_le
  · exact (Sys.holds_helperWindow_frame (l := d.1.lane) (cell v lam) h).of_le
  -- (VII): the whole set
  · exact cof.of_le

variable (D)

/-- Good tools and names give a good coding. A large window is anchored under a label with the required signs, so its
intersection with the windows above contains the set of a base term, as in Lemma 25.14. -/
theorem coding_good {τ : Tools w.σ} {ν : D.Names S τ.lam} (num : D.Numbered) (hτ : τ.Good N.me) (hν : ν.Good) :
    (D.coding τ ν).Good fun g => (w.codes.high N.me (helperOf g)).Own := by
  have owner (s l) (h : (D.coding τ ν).Own s l) : w.ground.flagOf l = some (N.me, some s) := by
    rcases h with h | h | h | h
    exacts [hτ.rename s _ l h, hτ.rename s _ l h, hτ.scratch s l h, hτ.fall s l h]
  -- most conditions are those on the tools and the names
  refine { hτ, hν with
    apart_target := fun n => hτ.apart_high _ _
    cls := fun d d' e => congrArg Prod.fst e
    cell := cellLane_cell
    target_cell := fun g a => ((Code.short_target w.σ _).cell a).inter_left _
    target_pair := fun g a x x' e => (((Code.short_target w.σ _).pair a x x' e).inter_left _).mono le_rfl le_rfl
      subset_rfl (by simp only [target]; grind)
    hwin := fun n lam a => ?_
    base_debt := fun d d' e W hW => ?_
    base_name := fun n W hW => ?_ }
  · cases n <;> exact helperWindow_subset_target _ lam a
  -- Lemma 25.14(b): the two terms have the same class, so one signed label anchors `W` and the windows of both
  · obtain ⟨ω, hω, hW⟩ := Ground.exists_signed (w := w.ground) hW (owner _) (hτ.apart_high _)
      fun k => bif k then d'.isLeft else (D.kind S d).2.sign
    have same : sort ((D.geo S).lane (Geo.target d)) = sort ((D.geo S).lane (Geo.target d')) := congrArg Prod.fst e
    have known := debtWin_anchored num d' (by rw [← same]; exact hω) (congrArg (·.2.2.sign) e) rfl
    rw [← same] at known
    exact Sys.HasBase.Bl_le ((((unknownFactorWin_anchored d hω rfl).inter known).inter hW).exists_isBase hτ.le_nB)
  -- Lemma 25.14(a): at an edge name the label must have the sign of the tag, and at an input no sign is needed
  · have owner' l (h : ((D.coding τ ν).Own (sort ((D.geo S).lane n)) ⊔
        (w.codes.high N.me (helperOf ((D.geo S).nameFrame n))).Own) l) :=
      h.elim (owner _ l) (Ground.flagOf_of_own (w := w.ground))
    rcases n with v | u
    · obtain ⟨ω, hω, hW⟩ := Ground.exists_signed_at_inputs (w := w.ground) hW owner'
        (fun l l' h h' => h'.elim (hτ.apart_high _ false l l' h) (hτ.apart_kinds _ l l' h)) v.1.1.t.form.sign
      exact Sys.HasBase.Bl_le ((((tagSet_anchored v.1 hω.1 hω.2).mono Finset.subset_union_right).inter hW).exists_isBase
        (le_trans (by decide) hτ.le_nB))
    · obtain ⟨ω, -, hW⟩ := Ground.exists_holds_inside (w := w.ground) hW owner' (p := fun _ => True)
        (fun ω => ⟨ω, trivial, fun _ _ => id⟩) le_rfl
      exact Sys.HasBase.Bl_le ((Ground.holds_univ.inter hW).exists_isBase (le_trans (by decide) hτ.le_nB))

end Data

end Pke.IndependentFactors.Lane
