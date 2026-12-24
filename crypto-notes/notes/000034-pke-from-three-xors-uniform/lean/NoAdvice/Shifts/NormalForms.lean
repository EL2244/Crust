import NoAdvice.Method.FastTime
import NoAdvice.Shifts.Forest

/-! # Renamings and normal forms

The polynomials with which an error term is opened and brought into its normal form are given by formulas. A renaming
follows a word whose length is not bounded, but its recursion is a plain sum, so the degree stays bounded. This is
Lemma 18.4(d), (e) of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical

/-- The last step of a word. -/
def lastStep {m : ℕ} : Pke.IndependentFactors.Word m → Option (Step m)
  | ⟨[], _⟩ => none
  | ⟨b :: y, h⟩ => some (⟨y, h⟩, b)

section Formulas
variable {S : Engine} {Cell : Type} {m : ℕ} (ρ : S.F.Rename Cell m) (κ : Cell) (ty : S.Ty)

theorem ze_eq (x) : ρ.ze κ x ty = (lastStep x).elim (S.F.word (ρ.node κ) (some (ty, 1)))
    fun st => ∑ k, S.F.word (ρ.stepNode κ st k) (some (ty, 1)) := by
  obtain ⟨_ | _, _⟩ := x <;> rfl

theorem pi_eq (x) : ρ.pi κ x ty = (lastStep x).elim (S.F.word (ρ.node κ) (some (ty, 0)))
    fun st => ∑ k, ρ.ze κ st.parent k.1 * S.F.word (ρ.stepNode κ st k) (some (ty, 0)) := by
  obtain ⟨_ | _, _⟩ := x <;> rfl

/-- The recursion of a renaming, resolved into a sum over the steps of the word. -/
theorem xi_eq [Fintype Cell] (x : List Bool) (h : x.length ≤ m) : ρ.xi κ x h = S.F.word (ρ.node κ) none +
    ∑ i ∈ Finset.range x.length,
      (lastStep ⟨x.drop i, (List.drop_sublist ..).length_le.trans h⟩).elim 0 fun st => ρ.stepRest κ st := by
  induction x with
  | nil => exact (add_zero _).symm
  | cons b y ih =>
    rw [Forest.Rename.xi, ih, add_assoc]
    simp only [List.length_cons, Finset.sum_range_succ' _ y.length, List.drop_succ_cons, List.drop_zero]
    rfl

end Formulas

variable {α : Type} {e : α → Unif.Tree}

@[ptime] theorem ptime_lastStep {m : α → ℕ} {x : ∀ a, Pke.IndependentFactors.Word (m a)} (hx : PTime e x) :
    PTime e fun a => lastStep (x a) :=
  PTree.congr (show PTime e fun a => (x a).1.head?.map fun b => ((x a).1.tail, b) by ptime) fun a => by
    dsimp only
    obtain ⟨_ | _, _⟩ := x a <;> rfl

namespace UEngine
variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] (h : UEngine e S) {u : ∀ a, (S a).Us} {ty : ∀ a, (S a).Ty}
include h

/-! ## Renamings -/
section Rename
variable {j : ∀ a, (S a).Pos (u a)} {κ : ∀ a, (S a).Cells (u a) (j a)} {st : ∀ a, Step ((S a).m (u a).1.pass)}
  {x : ∀ a, Pke.IndependentFactors.Word ((S a).m (u a).1.pass)}
  {o : ∀ a, (S a).Cells (u a) (j a) × Step ((S a).m (u a).1.pass) × (S a).Ty}

omit h in
@[ptime] theorem renNode (hκ : PTime e κ) : PTime e fun a => ((S a).ren (u a) (j a)).node (κ a) := hκ

omit h in
@[ptime] theorem renGroup (ho : PTime e o) : PTime e fun a => ((S a).ren (u a) (j a)).group (o a) := by
  unfold Forest.Rename.group; ptime

variable (hu : PTime e u) (hj : PTime e j)
include hu hj

theorem renOrigins : Unif.Listed e fun a => (S a).Cells (u a) (j a) × Step ((S a).m (u a).1.pass) × (S a).Ty :=
  (h.cells hu hj).prod ((h.ledger.setting.steps (by ptime)).prod h.ledger.setting.types)

omit h in
@[ptime] theorem renPad {c : ∀ a, RComp (S a).toSetting} (ho : PTime e o) (hc : PTime e c) :
    PTime e fun a => ((S a).ren (u a) (j a)).pad (o a) (c a) :=
  Root.ptime_ren hu.subtypeVal hj.finVal ho.fst.subtypeVal.fst ho.fst.subtypeVal.snd ho.snd.fst ho.snd.snd hc

@[ptime] theorem ze (hκ : PTime e κ) (hx : PTime e x) (hty : PTime e ty) :
    UPoly e fun a => ((S a).ren (u a) (j a)).ze (κ a) (x a) (ty a) := by
  have := h.ledger.setting.rComps
  simp only [ze_eq, Forest.Rename.stepNode]; ptime

@[ptime] theorem pi (hκ : PTime e κ) (hx : PTime e x) (hty : PTime e ty) :
    UPoly e fun a => ((S a).ren (u a) (j a)).pi (κ a) (x a) (ty a) := by
  have := h.ledger.setting.rComps
  simp only [pi_eq, Forest.Rename.stepNode]; shift_time h

@[ptime] theorem renMsg (ho : PTime e o) : UPoly e fun a => ((S a).ren (u a) (j a)).msg (o a) :=
  h.pi hu hj ho.fst (ptime_parent ho.snd.fst) ho.snd.snd

@[ptime] theorem renLetter {l : ∀ a, Bool × Bool × (S a).Ty} (hl : PTime e l) :
    UPoly e fun a => ((S a).ren (u a) (j a)).letter (l a) := by
  have := h.ledger.setting.rComps
  have := h.renOrigins hu hj
  unfold Forest.Rename.letter Post.letter Forest.roots; shift_time h

@[ptime] theorem stepRest (hκ : PTime e κ) (hst : PTime e st) :
    UPoly e fun a => ((S a).ren (u a) (j a)).stepRest (κ a) (st a) := by
  have := h.ledger.setting.rComps
  have := h.renOrigins hu hj
  unfold Forest.Rename.stepRest Post.foreign Forest.rootsOpened Forest.openRest Forest.Rename.stepNode; shift_time h

theorem renXi (hκ : PTime e κ) (hx : PTime e x) :
    UPoly e fun a => ((S a).ren (u a) (j a)).xi (κ a) (x a).1 (x a).2 := by
  simp only [xi_eq]; shift_time h

end Rename

/-! ## Normal forms -/
section Norm

/-- Three XORs defines normal forms for any type of positions, and so compares positions classically. -/
local instance {S : Engine} {u : S.Us} : DecidableEq (S.Pos u) := fun _ _ => Classical.propDecidable _

variable {d : ∀ a, (S a).Dbt (u a)} {j : ∀ a, (S a).Pos (u a)} {y : ∀ a, (S a).Tgs (u a)}
  {o : ∀ a, (S a).Dbt (u a) × Choice ((S a).Pos (u a)) (S a).Ty} {A : ∀ a, (S a).Dbt (u a) → (S a).P}

omit h in
theorem normCell (hd : PTime e d) (hj : PTime e j) : PTime e fun a => ((S a).norm (u a)).sets.cell (d a) (j a) :=
  PTime.getElem (h := fun a => (S a).lt_length (u a) (d a) (j a)) hd.subtypeVal.snd hj.finVal

theorem normWord (hd : PTime e d) : PTime e fun a => ((S a).norm (u a)).sets.word (d a) := h.ledger.word hd.subtypeVal

variable (hu : PTime e u)
include hu

/-- A product over the open nodes of a use, of which there are boundedly many. -/
theorem prodPositions {f : ∀ a, (S a).Pos (u a) → (S a).P}
    (hf : UPoly (ext e fun a => (S a).Pos (u a)) fun p => f p.1 p.2) : UPoly e fun a => ∏ j, f a j :=
  .prod h.points (.univ (ULedger.positions hu))
    ((ULedger.positions_le h.ledger (u := u)).imp fun _ le a => Nat.card_eq_fintype_card.symm.trans_le (le a)) hf

@[ptime] theorem normXi (hd : PTime e d) (hj : PTime e j) : UPoly e fun a => ((S a).norm (u a)).xi (d a) (j a) :=
  h.renXi hu hj (normCell hd hj) (h.normWord hd)

@[ptime] theorem normMsg (hA : UPoly e fun a => A a (o a).1) (ho : PTime e o) :
    UPoly e fun a => ((S a).norm (u a)).msg (A a) (o a) :=
  .ite (.const True) (hA.mul h.points (h.prodPositions hu (.optionElim ho.snd.subtypeVal.unlam
    (h.weaken.normXi hu.weaken ho.fst.weaken .var) (h.weaken.weaken.pi hu.weaken.weaken PTime.var.weaken
      (normCell ho.fst.weaken .var).weaken (h.normWord ho.fst).weaken.weaken .var)))) .zero

@[ptime] theorem normCof (ho : PTime e o) : UPoly e fun a => ((S a).norm (u a)).cof (o a) :=
  .ite (.const True) (h.prodPositions hu (.optionElim ho.snd.subtypeVal.unlam (.one h.weaken.points)
    (h.weaken.weaken.ze hu.weaken.weaken PTime.var.weaken (normCell ho.fst.weaken .var).weaken
      (h.normWord ho.fst).weaken.weaken .var))) .zero

theorem normComps (hd : PTime e d) : Unif.Listed e fun a => ((S a).norm (u a)).sets.Comp (d a) := by
  have h := h.ledger
  obtain ⟨k, le⟩ := h.positions_le (u := u)
  obtain ⟨k', size⟩ := h.setting.law.size
  show Unif.Listed e fun a => ((S a).normSets (u a)).Comp (d a)
  refine .prod ((h.targets hu).subtype (PDec.congr (.and (by ptime) (h.weaken.near (by ptime) (by ptime)
    fun q => (d q.1).2.1.head.use.pass)) fun _ => (S _).mem_near _))
    (.pi_of_card_le (ULedger.positions hu) (.prod (few_fresh (k := 3 * k' + 6) h.weaken.setting.lits
      (h.weaken.weaken.setting.law.renamingOwn (h.weaken.weaken.renSrc (D := fun q => (S _).win) ?_ ?_ ?_)
        (h.weaken.weaken.renCode (D := fun q => (S _).win) ?_ ?_ ?_) .var)
      (by ptime) fun q => by rw [size]).listed h.weaken.setting.rComps) fun _ => le _) <;> ptime

@[ptime] theorem normPad {c : ∀ a, ((S a).norm (u a)).sets.Comp (o a).1} (ho : PTime e o) (hc : PTime e c) :
    PTime e fun a => ((S a).norm (u a)).pad (o a) (c a) := by
  unfold Engine.norm; ptime

theorem normRoots : Unif.Listed e fun a => ((S a).norm (u a)).Root :=
  ((h.debts hu).prod (h.choices hu)).sigma (h.weaken.normComps hu.weaken PTime.var.fst)

theorem normLetter {τ : ∀ a, Choice ((S a).Pos (u a)) (S a).Ty}
    (hA : UPoly (ext e fun a => (S a).Dbt (u a)) fun p => A p.1 p.2) (hτ : PTime e τ) :
    UPoly e fun a => ((S a).norm (u a)).letter (A a) (τ a) := by
  have := h.weaken.normComps hu.weaken
    (PTime.var (ι := fun a => (S a).Dbt (u a) × Choice ((S a).Pos (u a)) (S a).Ty)).fst
  unfold Forest.Norm.letter Post.letter Forest.roots; shift_time h

@[ptime] theorem normLeft (hy : PTime e y) (hty : PTime e ty) :
    UPoly e fun a => ((S a).norm (u a)).left (y a) (ty a) := by
  have := h.normRoots hu
  unfold Forest.Norm.left Forest.openLeft Forest.Norm.roots Forest.Norm.rootNode; shift_time h

@[ptime] theorem normRight (hy : PTime e y) (hty : PTime e ty) :
    UPoly e fun a => ((S a).norm (u a)).right (y a) (ty a) := by
  have := h.normRoots hu
  unfold Forest.Norm.right Forest.openRight Forest.Norm.roots Forest.Norm.rootNode; shift_time h

@[ptime] theorem restOpen (hy : PTime e y) : UPoly e fun a => ((S a).norm (u a)).restOpen (y a) := by
  have := h.normRoots hu
  unfold Forest.Norm.restOpen Forest.openRest Forest.Norm.roots Forest.Norm.rootNode; shift_time h

/-- The three remainders that the normal form of an error term leaves. -/
theorem normRests (hA : UPoly (ext e fun a => (S a).Dbt (u a)) fun p => A p.1 p.2) (hd : PTime e d) :
    UPoly e fun a => ((S a).norm (u a)).restAll (A a) (d a) + ((S a).norm (u a)).restData (A a) (d a) +
      ((S a).norm (u a)).restPads (d a) := by
  refine .add (.add (.ite (.const True) ((hA.pull _ hd.ptree_ext).mul h.points
    (h.prodPositions hu (h.weaken.normXi hu.weaken hd.weaken .var))) .zero) ?_) ?_
  · unfold Forest.Norm.restData Post.foreign; shift_time h
  · have : UPoly (ext e fun a => (S a).Dbt (u a) × Choice ((S a).Pos (u a)) (S a).Ty) fun p =>
        (S p.1).F.rootsOpened (((S p.1).norm (u p.1)).pad p.2) :=
      .sum (.univ (h.weaken.normComps hu.weaken PTime.var.fst)) (by ptime)
    unfold Forest.Norm.restPads Post.foreign; shift_time h

end Norm
end UEngine

end NoAdvice.Shifts
