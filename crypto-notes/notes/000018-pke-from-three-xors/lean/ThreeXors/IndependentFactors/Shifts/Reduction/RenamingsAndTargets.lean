import ThreeXors.Compression.NoiseSpaces.GridCutsAndContents
import ThreeXors.IndependentFactors.Shifts.Reduction.ColorsOfNodes

/-! # The conditions for the normal form of a batch (from Lemma 26.32)

Each renaming of a batch has distinct sources, codes and names (`IsUse.distinct`), and the pools of different renamings
are non-conflicting. There are also enough bins: from pass 2 on, the carriers of a few unknown terms can be merged into
one that lies inside all of them (`IsHead.exists_near`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Palette

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes} {L : Palette p Nd C} {c : Bool} {h : Fam p.R} {i m : ℕ} {ω : C.Label}
  {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- Lemma 24.12(c): contents of the same shape and grades that fit one label can be merged into one that lies inside all
of them. The term widths add up. -/
theorem exists_merge {ι : Type} (s : Finset ι) {x : Grid p Nd C} {y : ι → Grid p Nd C} (len : x.ContentLen h i)
    (valid : L.Valid c m x) (fits : L.Fits c ω x)
    (hy : ∀ j ∈ s, (y j).ContentLen h i ∧ L.Valid c m (y j) ∧ L.Fits c ω (y j) ∧ (y j).dep = x.dep) :
    ∃ z : Grid p Nd C, z.ContentLen h i ∧ L.Valid c ((#s + 1) * m) z ∧ L.Fits c ω z ∧ z.dep = x.dep ∧
      z.set σ ⊆ x.set σ ∧ (z.drop h).set σ ⊆ (x.drop h).set σ ∧ ∀ j ∈ s, z.set σ ⊆ (y j).set σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, len, by simpa using valid, fits, rfl, subset_rfl, subset_rfl, by simp⟩
  | insert a s ha ih =>
    rw [forall_mem_insert] at hy
    obtain ⟨⟨len', valid', fits', dep'⟩, hy⟩ := hy
    obtain ⟨z, lz, vz, fz, dz, sub, drop, all⟩ := ih hy
    have new := Grid.set_merge_subset (σ := σ) (lz.joins len')
    refine ⟨z.merge (y a), lz.merge len', ?_, fz.merge fits', ?_, (new.trans inter_subset_left).trans sub, ?_,
      (forall_mem_insert ..).2
        ⟨new.trans inter_subset_right, fun j hj => (new.trans inter_subset_left).trans (all j hj)⟩⟩
    · rw [card_insert_of_notMem ha, add_one_mul]
      exact vz.merge valid' fz fits' (lz.joins len') (.inl (dz.trans dep'.symm))
    · simp [Grid.merge, dz, dep']
    · rw [Grid.drop_merge]
      exact (Grid.set_merge_subset_left (lz.drop.full.joins len'.drop.full)).trans drop

end Pke.IndependentFactors.Palette

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset

/-- `o` is one of the holders whose codes are used to rename open vertex number `j`, of class `c`, at pass `i` of the
track `h`. -/
def Owner.Renames {R : ℕ} {Ty : Type} (h : Fam R) (i j : ℕ) (c : NodeClass (RC R) Ty) (o : Owner R Ty) : Prop :=
  o = .cls c ∨ ∃ p, o = .cls (.ren h i j p, []) ∨ o = .ren h i j p

namespace Ledger
variable {S : Ledger} {u : Use S.toSetting} {j j' : ℕ} {c c' : S.Cl} {D D' : Node S.toSetting → Finset S.X}
  {o : Owner S.R S.Ty} {d : Head S.toSetting}

/-- Each literal in the pool of a renaming belongs to one of its holders. -/
theorem exists_holder_of_renaming {l} (e : (S.renamingSets u j c D).Own l) :
    ∃ o : Owner S.R S.Ty, o.Renames u.chain u.pass j c ∧ S.InPool o l := by
  obtain ⟨_ | p, e | e⟩ := e
  exacts [⟨_, .inl rfl, .inl e⟩, ⟨_, .inl rfl, .inr e⟩, ⟨_, .inr ⟨p, .inl rfl⟩, .inl e⟩, ⟨_, .inr ⟨p, .inr rfl⟩, e⟩]

namespace IsUse
variable (hu : S.IsUse u) (G : S.Graded)
include hu

/-- The class of the roots of the normal form has the color of the pass. -/
theorem color_normalForm : S.col (.cls (.nrm u.chain u.pass, [])) = some (u.chain, max u.pass 1) :=
  Owner.holderColor_cls_nrm S.one_le_R hu.pass

/-- The classes of different open vertices are incomparable. -/
theorem openClasses_unrelated (hc : u.kind.TN[j]? = some c) (hc' : u.kind.TN[j']? = some c') (ne : j ≠ j') :
    ¬c.Related c' := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hc'
  have := List.pairwise_iff_getElem.1 hu.kind.pairwise
  exact ne.lt_or_gt.elim (this j j' hj hj') fun lt r => this j' j hj' hj lt r.symm

include G

/-- The holders of a renaming have the color of the pass. -/
theorem color_of_renames (hc : u.kind.TN[j]? = some c) (e : o.Renames u.chain u.pass j c) :
    S.col o = some (u.chain, max u.pass 1) := by
  have hj := (List.getElem?_eq_some_iff.1 hc).1.trans_le (hu.length_le G)
  obtain rfl | ⟨p, rfl | rfl⟩ := e
  exacts [hu.kind.colN c (List.mem_of_getElem? hc), Owner.holderColor_cls_ren S.one_le_R hu.pass hj p,
    Owner.holderColor_ren hu.pass hj p]

variable (P : S.Painted)
include P

/-- The pool of a renaming does not conflict with that of any other holder. -/
theorem apart_renaming (hc : u.kind.TN[j]? = some c) (col : S.col o ≠ none) (ne : ¬o.Renames u.chain u.pass j c) :
    Apart (S.InPool o) (S.renamingSets u j c D).Own := fun l l' e e' =>
  let ⟨o', ho, e'⟩ := exists_holder_of_renaming e'
  P.apart (fun same : o = o' => ne (same ▸ ho)) col (by simp [hu.color_of_renames G hc ho]) l l' e e'

/-- The pools of two renamings of a batch are non-conflicting. -/
theorem renamings_apart (hc : u.kind.TN[j]? = some c) (hc' : u.kind.TN[j']? = some c') (ne : j ≠ j') :
    Apart (S.renamingSets u j c D).Own (S.renamingSets u j' c' D').Own := fun l l' e e' => by
  obtain ⟨o, ho, e⟩ := exists_holder_of_renaming e
  refine hu.apart_renaming G P hc' (by simp [hu.color_of_renames G hc ho]) (fun ho' => ?_) l l' e e'
  have old := (hu.kind.old_of_mem (List.mem_of_getElem? hc)).ne_ren
  have old' := (hu.kind.old_of_mem (List.mem_of_getElem? hc')).ne_ren
  have : c ≠ c' := by
    rintro rfl
    exact hu.openClasses_unrelated hc hc' ne ⟨rfl, .inl List.prefix_rfl⟩
  grind [Owner.Renames]

/-- The pool of a renaming does not conflict with that of the roots of the normal form. -/
theorem normalForm_apart_renaming (hc : u.kind.TN[j]? = some c) :
    Apart (S.InPool (.cls (.nrm u.chain u.pass, []))) (S.renamingSets u j c D).Own := by
  refine hu.apart_renaming G P hc (by simp [hu.color_normalForm]) ?_
  have old := (hu.kind.old_of_mem (List.mem_of_getElem? hc)).ne_nrm
  grind [Owner.Renames]

/-- A renaming of named vertices has distinct sources, codes and names. -/
theorem distinct (N : S.Named) (hc : u.kind.TN[j]? = some c) {Cell : Type} {ι : Cell → Node S.toSetting}
    (inj : ι.Injective) (named : ∀ κ, S.IsNamed (ι κ)) (D₁ : Cell → Finset S.X) :
    CutLaw.Renaming.Distinct (L := S.law) ⟨D₁, (S.renamingSets u j c D).src, (S.renamingSets u j c D).code,
      fun κ => (S.renamingSets u j c D).name (ι κ)⟩ := by
  -- The source and the code of each of the three phases belong to colored holders.
  let cls : Option Bool → S.Cl := fun | none => c | some p => (.ren u.chain u.pass j p, [])
  let own : Option Bool → Owner S.R S.Ty := fun | none => .cls c | some p => .ren u.chain u.pass j p
  have old := (hu.kind.old_of_mem (List.mem_of_getElem? hc)).ne_ren j
  have col {o} (e : o.Renames u.chain u.pass j c) : S.col o ≠ none := by simp [hu.color_of_renames G hc e]
  have colC (p) : S.col (.cls (cls p)) ≠ none := col (by cases p <;> simp [cls, Owner.Renames])
  have colO (p) : S.col (own p) ≠ none := col (by cases p <;> simp [own, Owner.Renames])
  have src (p) : (S.renamingSets u j c D).src p = S.src (cls p) := by cases p <;> rfl
  have code (p) : OfCode ((S.renamingSets u j c D).code p) ≤ S.InPool (own p) := by
    cases p
    exacts [fun _ => .inr, le_rfl]
  refine ⟨fun p p' e => ?_, fun p p' e => ?_, fun p p' => ?_, fun κ x κ' x' ph e => ?_⟩
  -- The sources are different, because the class of the subjects is old.
  · have := P.src_inj (colC p) (colC p') ((src p).symm.trans (e.trans (src p')))
    cases p <;> cases p' <;> simp_all [cls, Prod.ext_iff, eq_comm]
  -- The codes are different, because their holders are.
  · have := P.owner_eq_of_code (colO p) (colO p') (code p) (fun l h => code p' l ((show _ = _ from e) ▸ h))
    cases p <;> cases p' <;> simp_all [own]
  -- A source does not conflict with a code: they have different holders, or both belong to the class of the subjects.
  · by_cases e : Owner.cls (cls p) = own p'
    · obtain ⟨rfl, rfl⟩ : p = none ∧ p' = none := by cases p <;> cases p' <;> simp [cls, own] at e ⊢; grind
      exact P.code_apart c (colC none)
    · exact (P.apart e (colC p) (colO p')).mono (fun _ h => .inl (src p ▸ h)) (code p')
  -- Within a phase the names are different, because the naming is injective.
  · obtain ⟨_ | ⟨b, x⟩, hx⟩ := x <;> obtain ⟨_ | ⟨b', x'⟩, hx'⟩ := x'
    · exact ⟨inj (N.node (named κ) (named κ') e), rfl⟩
    · exact nomatch ph
    · exact nomatch ph
    · have := N.step (x₁ := (ι κ, b :: x)) (x₂ := (ι κ', b' :: x')) ⟨named κ, _, hu.pass, hx⟩
        ⟨named κ', _, hu.pass, hx'⟩ e
      exact ⟨inj (congrArg Prod.fst this), Subtype.ext (congrArg Prod.snd this)⟩

end IsUse

theorem IsCar.mono {π m m' Y} (e : S.IsCar u π m Y) (le : m ≤ m') : S.IsCar u π m' Y := by
  cases Y
  exacts [e, ⟨e.1, e.2.1.mono le, e.2.2⟩]

/-- The carrier of a header is near the header. In particular it carries a bin (Lemma 26.22). -/
theorem IsHead.near_self (e : S.IsHead d) (G : S.Graded) : S.Near d d.Y := by
  refine ⟨⟨e.pay, e.tagged, e.car.mono (G.wD_le_W _ (e.use.pass.trans (Nat.le_succ _)))⟩, ?_⟩
  cases d.Y
  exacts [rfl, ⟨subset_rfl, subset_rfl⟩]

/-- A carrier near a header lies inside the carrier of the header. -/
theorem Near.cset_subset {Y} (e : S.Near d Y) : S.A.cset Y ⊆ S.A.cset d.Y := by
  obtain ⟨-, e⟩ := e
  revert e
  cases d.Y <;> cases Y <;> intro e
  exacts [e ▸ subset_rfl, (nomatch e), (nomatch e), e.1]

/-- From pass 2 on, every carrier is a grid. -/
theorem IsCar.exists_eq_grid {π m Y} (e : S.IsCar u π m Y) (two : 2 ≤ u.pass) : ∃ x, Y = .win x := by
  cases Y
  exacts [absurd e.1 (by omega), ⟨_, rfl⟩]

/-- From pass 2 on, some carrier near a header lies inside the carriers of a few other given headers of its batch. This
is the condition (Enough bins) of the normal form. -/
theorem IsHead.exists_near (e : S.IsHead d) (G : S.Graded) (two : 2 ≤ d.use.pass) {ι : Type} (s : Finset ι)
    (card : #s ≤ S.s) {d' : ι → Head S.toSetting} (hd : ∀ j, S.IsHead (d' j) ∧ (d' j).use = d.use) :
    ∃ Y, S.Near d Y ∧ ∀ j ∈ s, S.A.cset Y ⊆ S.A.cset (d' j).Y := by
  -- All the carriers are contents of the same shape and grades that fit one label.
  have car (j) : S.IsCar d.use (d' j).pay (S.wD d.use.chain d.use.pass) (d' j).Y := (hd j).2 ▸ (hd j).1.car
  choose y hy using fun j => (car j).exists_eq_grid two
  obtain ⟨x, hx⟩ := e.car.exists_eq_grid two
  obtain ⟨content, valid, ⟨id, fits⟩, dep⟩ := hx ▸ e.car
  -- Merge them. The result is still narrow enough for a bin.
  obtain ⟨z, len, vz, fz, dz, sub, drop, all⟩ := Palette.exists_merge S.σ s (y := y) content.contentLen valid fits
    fun j _ => let ⟨c, v, ⟨_, f⟩, e⟩ := hy j ▸ car j; ⟨c.contentLen, v, f, e.trans dep.symm⟩
  have le := (Nat.mul_le_mul_right _ (Nat.succ_le_succ card)).trans (G.W_ge d.use.chain _ content.le)
  refine ⟨.win z, ⟨⟨e.pay, e.tagged, vz.content len le, vz.mono le, ⟨id, fz⟩, dz.trans dep⟩, ?_⟩,
    fun j hj => hy j ▸ all j hj⟩
  rw [hx]
  exact ⟨sub, drop⟩

end Ledger

end Pke.IndependentFactors.Shift
