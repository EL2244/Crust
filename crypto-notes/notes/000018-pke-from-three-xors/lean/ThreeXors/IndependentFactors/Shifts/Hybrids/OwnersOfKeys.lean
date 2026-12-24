import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts

/-! # No key belongs to two bundles

This checks what Step 2 in the proof of Theorem 27.8 needs from the division of the keys: different bundles have
disjoint sets of keys (`disjoint_ownOf`), and all keys in a bundle have the same rank. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial Whole

variable {S : Whole}

namespace Whole

/-- A root determines its root bundle and its index there. -/
theorem Entry.root_injective : Function.Injective fun x : Σ e : S.Entry, e.Comp => x.1.root x.2 := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ eq
  replace eq : e.raw h = e'.raw h' := congrArg Subtype.val eq
  -- Bundles of different kinds have roots of different kinds. Within a kind, a root records all the data of its bundle.
  cases e <;> cases e' <;> try cases eq
  case ren.ren u j o u' j' o' =>
    obtain ⟨_, _⟩ := u
    obtain ⟨_, _⟩ := j
    obtain ⟨_, _⟩ := u'
    obtain ⟨_, _⟩ := j'
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := o
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := o'
    cases eq
    rfl
  case nrm.nrm u o u' o' =>
    -- The root records the unknown term, which gives the batch, and the carrier of the bin, whose unknown is that of
    -- the term.
    obtain ⟨d, τ⟩ := o
    obtain ⟨y, h⟩ := h
    obtain ⟨d', τ'⟩ := o'
    obtain ⟨y', h'⟩ := h'
    obtain ⟨head, nodes, choice, car, comp⟩ := Root.nrm.inj eq
    obtain rfl : u = u' := Subtype.ext (d.2.2.symm.trans ((congrArg Head.use head).trans d'.2.2))
    obtain rfl : d = d' := Subtype.ext (Prod.ext head nodes)
    obtain rfl : τ = τ' := Subtype.ext (List.ofFn_injective choice)
    obtain rfl : y = y' := Subtype.ext (Subtype.ext (Prod.ext car
      (((S.mem_near u).1 y.2).1.trans ((S.mem_near u).1 y'.2).1.symm)))
    obtain rfl : h = h' := _root_.funext fun j =>
      have e := Prod.ext_iff.1 (congrFun (List.ofFn_injective comp) j)
      Prod.ext (Subtype.ext e.1) e.2
    rfl
  case cp.cp u _ o u' _ o' =>
    obtain ⟨⟨_, _⟩, _⟩ := u
    obtain ⟨⟨_, _⟩, _⟩ := u'
    obtain ⟨⟨_, _⟩, _⟩ := o
    obtain ⟨⟨_, _⟩, _⟩ := o'
    cases eq
    rfl
  case key.key u ty _ _ y _ u' ty' _ _ y' _ =>
    -- The root records a name, which gives the noise product, hence the batch and the type, and then the bin.
    obtain ⟨name, rfl, core, rfl⟩ := Root.rek.inj eq
    obtain ⟨rfl, rfl⟩ := Engine.plane_inj (congrArg Name.plane name)
    obtain rfl := Engine.name_injective u ty name
    obtain rfl : h = h' := Subtype.ext core
    rfl
  case copy.copy =>
    obtain ⟨chain, frame, index⟩ := Root.copy.inj eq
    cases Subtype.ext chain
    cases Subtype.ext frame
    cases Subtype.ext index
    rfl
  case real.real =>
    obtain ⟨frame, index⟩ := Root.real.inj eq
    cases Subtype.ext frame
    cases Subtype.ext index
    rfl
  case cell.cell l _ l' _ =>
    obtain ⟨lane, rfl, index⟩ := Root.cell.inj eq
    obtain rfl : l = l' := Prod.ext (Subtype.ext (Prod.mk.inj lane).1) (Prod.mk.inj lane).2
    cases Subtype.ext index
    rfl
  case shift.shift =>
    cases Subtype.ext (Root.shift.inj eq)
    rfl

/-- A planted root is selected exactly if its batch is at the inputs and its bit is the value of the junta of its
bin. -/
theorem isSelectedTree_name_iff (c : S.Vec) {u : S.Us} (ty) (y : S.Tgs u) (e : F2) :
    S.IsSelectedTree c (S.name u.1 ty y.1) e ↔ u.1.chain = .inp ∧ e = S.side c y.1.2 := by
  refine and_congr_right fun (inp : u.1.chain = .inp) => ⟨fun ⟨s, sel, index, val⟩ => ?_, fun val => ?_⟩
  · rw [Engine.unknown_eq_of_index (π' := .sel s) y.2.pay ⟨inp, sel⟩ index]
    exact val.symm
  · obtain ⟨⟨Y, g | s⟩, hy⟩ := y
    exacts [(inp ▸ (hy.pay false).1 : S.OnSide .inp false _).elim, ⟨s, hy.pay.2, rfl, val.symm⟩]

/-- Batches at the inputs have level 0. -/
theorem level_eq_zero (u : S.In) : u.1.1.level = 0 := (u.2 ▸ u.1.2.stage : IsStage .inp _)

/-- Every root of a root bundle has the rank of the bundle. -/
theorem Entry.rootRank_raw (c : S.Vec) (e : S.Entry) (h : e.Comp) : S.rootRank c (e.raw h) = e.rank c :=
  match e, h with
  | .ren .., _ | .copy .., _ | .real _, _ | .cell .., _ | .shift, _ => rfl
  | .nrm _ o, _ => congrArg (fun u : Use S.toSetting => S.start u.level u.pass + 3) o.1.2.2
  | .cp u .., _ => if_congr .rfl rfl (congrArg (S.start · _ + 1) (level_eq_zero u))
  | .key _ ty e _ y _, _ => if_congr (isSelectedTree_name_iff c ty y e) rfl rfl

/-- Different links of the noise factors have different roots. -/
theorem pRoot_injective : Function.Injective S.pRoot := by
  rintro (⟨v, lam⟩ | ⟨v, lam, e⟩) (⟨v', lam'⟩ | ⟨v', lam', e'⟩) eq <;>
    obtain ⟨cell, ⟨⟩, ⟨⟩⟩ := Root.lane.inj (congrArg Subtype.val eq)
  · cases S.D.helperNameOf_injective S.numbered (a₁ := .inl v) (a₂ := .inl v') (congrArg HelperIndex.toHName cell)
    rfl
  · cases S.D.helperNameOf_injective S.numbered (a₁ := .inr v) (a₂ := .inr v') (congrArg HelperIndex.toHName cell)
    rfl

/-- The keys in a bundle of any of the three kinds. -/
def ownOf : S.Entry ⊕ S.In × S.Ty ⊕ Unit → Set S.Holder :=
  Sum.elim S.ownEntry (Sum.elim S.ownShare fun _ => S.ownLanes)

/-- No key belongs to two bundles. -/
theorem disjoint_ownOf : Pairwise fun b b' => Disjoint (ownOf (S := S) b) (ownOf b') := by
  -- No root bundle contains a symbol of a sharing or the root of a link.
  have shr (e : S.Entry) (h) {u ty y i} : e.raw h ≠ .shr u ty y i := by cases e <;> nofun
  have lane (e : S.Entry) (h) (r : S.lanes.PRoot) : e.raw h ≠ (S.pRoot r).1 := by cases e <;> nofun
  rintro (e | x | _) (e' | x' | _) ne <;> refine Set.disjoint_left.2 ?_
  -- A root bundle against each of the three kinds.
  · rintro _ ⟨h, rfl⟩ ⟨h', eq⟩
    cases Entry.root_injective (a₁ := ⟨e', h'⟩) (a₂ := ⟨e, h⟩) (Sum.inl.inj eq)
    exact ne rfl
  · rintro _ ⟨h, rfl⟩ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩, eq⟩)
    exact shr e h eq
  · rintro _ ⟨h, rfl⟩ (⟨⟨⟩⟩ | ⟨r, eq⟩)
    exact lane e h r (congrArg Subtype.val (Sum.inl.inj eq)).symm
  -- A sharing bundle against each of them.
  · rintro _ (rfl | ⟨_, _, _, rfl, eq⟩) ⟨h, ⟨⟩⟩
    exact shr e' h eq
  · rintro _ (rfl | ⟨_, _, _, rfl, eq⟩) (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩, eq'⟩)
    · exact ne rfl
    · obtain ⟨use, ty, -⟩ := Root.shr.inj (eq.symm.trans eq')
      obtain rfl : x = x' := Prod.ext (Subtype.ext (Subtype.ext use)) ty
      exact ne rfl
  · rintro _ (rfl | ⟨_, _, _, rfl, eq⟩) (⟨⟨⟩⟩ | ⟨r, ⟨⟩⟩)
    cases eq
  -- The factor bundle against each of them.
  · rintro _ (rfl | ⟨r, rfl⟩) ⟨h, eq⟩
    exacts [Sum.inl_ne_inr eq, lane e' h r (congrArg Subtype.val (Sum.inl.inj eq))]
  · rintro _ (rfl | ⟨r, rfl⟩) (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩, eq⟩)
    cases eq
  · exact (ne rfl).elim

/-- All keys in a root bundle have its rank. -/
theorem rank_ownEntry (c : S.Vec) (e : S.Entry) : ∀ h ∈ S.ownEntry e, S.rank c h = e.rank c := by
  rintro _ ⟨h, rfl⟩
  exact e.rootRank_raw c h

/-- All keys in a sharing bundle have the same rank. -/
theorem rank_ownShare (c : S.Vec) (x : S.In × S.Ty) : ∀ h ∈ S.ownShare x, S.rank c h = S.start 0 x.1.1.1.pass + 2 := by
  rintro _ (rfl | ⟨⟨_, _⟩, _, _, rfl, rfl⟩)
  exacts [rfl, congrArg (S.start · _ + 2) (level_eq_zero x.1)]

/-- All keys in the factor bundle have the same rank, the first after the passes of level 0. -/
theorem rank_ownLanes (c : S.Vec) : ∀ h ∈ S.ownLanes, S.rank c h = (S.R + 1) * S.passWidth := by
  rintro _ (rfl | ⟨r, rfl⟩) <;> rfl

end Whole

end Pke.IndependentFactors.Shift
