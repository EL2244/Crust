import NoAdvice.Method.FastTime
import NoAdvice.Tools.RowFactors

/-! # Two families of rows with a common secret matrix

One copy of the sharing step writes a masking row times the right factor as two inner products. Whichever of the two is
shown, the rows in it come from the other family, whose key stays hidden. So they look uniform. The reduction draws the
key of the family that is shown. This is the second part of Proposition 17.9. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Arrays

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Name Col Mask : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Coded (Col a)]
  [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] {P : ∀ a, Pairs (X a)}
  {ar : ∀ a, Arrays (P a) (Name a) (Col a) (Mask a)} [∀ a, (ar a).T.IsCoded] {g : ∀ a, (P a).A × F2}

/-- A case distinction on a computed bit, when the two cases involve different types inside. -/
theorem ptime_bool {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, Bool → β a) {s : α → Bool} (hs : PTime e s)
    (yes : PTime e fun a => f a true) (no : PTime e fun a => f a false) : PTime e fun a => f a (s a) :=
  (PTime.cond hs yes no).congr fun a => by cases s a <;> rfl

/-- The windows and the common factors of both families are computed. -/
structure UMatrix (e : α → Unif.Tree) (F : ∀ a, (ar a).Factors (g a)) [∀ a s, Coded (F a s).K] : Prop where
  first : UFactors e fun a => F a true
  second : UFactors e fun a => F a false
  firstRows : PTime e fun a => (ar a).G (g a) true
  secondRows : PTime e fun a => (ar a).G (g a) false
  left : PTime e fun a => (P a).α (g a).1

namespace UMatrix
variable {F : ∀ a, (ar a).Factors (g a)} [∀ a s, Coded (F a s).K] {c : ∀ a, (F a).Coins} {b : ∀ a, Table (X a)}
  {s : α → Bool}

theorem pull (h : UMatrix e F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UMatrix e' fun a => F (φ a) :=
  ⟨h.first.pull φ hφ, h.second.pull φ hφ, h.firstRows.pull φ hφ, h.secondRows.pull φ hφ, h.left.pull φ hφ⟩

theorem listed (h : UMatrix e F) : (Unif.Listed e fun a => X a → F2) ∧ (Unif.Listed e fun a => Name a ⊕ Col a) ∧
    Unif.Listed e Mask ∧ PTime e fun a => (ar a).further (g a) := by
  have ⟨_, _, rows, _, _⟩ := h
  have names := (ptime_rowsOwn rows).listed
  exact ⟨h.first.points, names, (ptime_rowsMask rows).listed, by unfold further; ptime⟩

theorem coins (h : UMatrix e F) : NoAdvice.Coins e fun a => (F a).Coins := by
  have ⟨_, _, _, _, _⟩ := h
  have ⟨_, _, _, _⟩ := h.listed
  unfold Factors.Coins
  ptime

@[ptime] theorem post (h : UMatrix e F) (hc : PTime e c) : PTime e fun a => Factors.post (c a) := by
  have ⟨_, _, _, _, _⟩ := h
  have ⟨_, _, _, _⟩ := h.listed
  unfold Factors.post
  ptime

@[ptime] theorem prods (h : UMatrix e F) (hc : PTime e c) (hb : PTime e b) (hs : PTime e s) :
    PTime e fun a => Factors.prods (c a) (b a) (s a) := by
  have ⟨_, _, _, _, _⟩ := h
  have ⟨_, _, _, _⟩ := h.listed
  refine ptime_bool (fun a => Factors.prods (c a) (b a)) hs
    (h.first.prods hc.fst.fst ?_) (h.second.prods hc.snd.fst ?_)
  all_goals
    unfold Factors.row
    dsimp only [Factors.mask, Factors.bare]
    ptime

/-- The two factors of a product with a mask, which the inner sharing gets. -/
theorem inner {m : ∀ a, Mask a} (h : UMatrix e F) (hc : PTime e c) (hs : PTime e s) (hm : PTime e m) :
    PTime e fun a => (F a (s a)).prods (Factors.key (c a) (s a)) (Factors.mask (c a) (s a) · (m a)) := by
  have ⟨_, _, _, _⟩ := h.listed
  refine ptime_bool (fun a s => (F a s).prods (Factors.key (c a) s) (Factors.mask (c a) s · (m a))) hs
    (h.first.prods hc.fst.fst ?_) (h.second.prods hc.snd.fst ?_) <;> dsimp only [Factors.mask] <;> ptime

theorem cofactor (h : UMatrix e F) (hc : PTime e c) (hs : PTime e s) :
    PTime e fun a => (F a (s a)).second (Factors.key (c a) (s a)) :=
  ptime_bool (fun a s => (F a s).second (Factors.key (c a) s)) hs (h.first.second hc.fst.fst)
    (h.second.second hc.snd.fst)

theorem idealCoins (h : UMatrix e F) (s : Bool) : NoAdvice.Coins e fun a => (F a).Ideal s := by
  have ⟨_, _, _, _, _⟩ := h
  have ⟨_, _, _, _⟩ := h.listed
  unfold Factors.Ideal
  cases s <;> ptime

@[ptime] theorem ideal {s : Bool} {q : ∀ a, (F a).Ideal s} (h : UMatrix e F) (hq : PTime e q) :
    PTime e fun a => Factors.ideal (q a) := by
  have ⟨_, _, _, _⟩ := h.listed
  cases s
  exacts [h.second.prods hq.fst (by ptime), h.first.prods hq.fst (by ptime)]

end UMatrix

variable [HasInput α] [HasInput α']

/-- The rows of both families look uniform. -/
structure MatrixHides (e : α → Unif.Tree) (F : ∀ a, (ar a).Factors (g a)) : Prop where
  first : FactorsHide e (fun a => F a true) (fun a => (ar a).further (g a))
    fun a i y => ((ar a).G (g a) true).own y ∪ (ar a).further (g a) i
  second : FactorsHide e (fun a => F a false) (fun a => ((ar a).G (g a) true).own)
    fun a y z => ((ar a).G (g a) true).own y ∪ ((ar a).G (g a) false).own z

namespace MatrixHides
variable {F : ∀ a, (ar a).Factors (g a)} {b : ∀ a, Table (X a)}

theorem pull (h : MatrixHides e F) {φ : α' → α} (hφ : Extends e' e φ) : MatrixHides e' fun a => F (φ a) :=
  ⟨Secure.pull h.first φ hφ.code hφ.same, Secure.pull h.second φ hφ.code hφ.same⟩

variable [∀ a s, Coded (F a s).K]

/-- The rows of the second family look uniform beside the common factors of the first. -/
theorem prods_true (h : MatrixHides e F) (hF : UMatrix e F) (hb : PTime e b)
    (mem : ∀ a y, b a ∈ Bl (((ar a).G (g a) true).own y)) :
    Secure e (fun a => law fun c : (F a).Coins => Factors.prods c (b a) true)
      fun a => law (Factors.ideal (F := F a) (e := true)) := by
  have ⟨_, _, _, _, _⟩ := hF
  have ⟨_, _, _, _⟩ := hF.listed
  refine (Secure.step h.second fun a
    (p : (F a true).K × (∀ i m, Bl (((ar a).G (g a) true).mask m ∪ (ar a).further (g a) i)) ×
      ∀ y, Bl (((ar a).G (g a) true).own y ∪ (P a).α (g a).1)) t =>
    (F a true).prods p.1 fun y => t y + p.2.2 y * b a).congr (fun a => ?_) fun a => ?_
  · let G := (ar a).G (g a)
    let f : ((F a true).K × (∀ i m, Bl ((G true).mask m ∪ (ar a).further (g a) i)) ×
          ∀ y, Bl ((G true).own y ∪ (P a).α (g a).1)) × (F a false).K ×
        (∀ y m, Bl ((G false).mask m ∪ (G true).own y)) × (∀ y z, Bl ((G true).own y ∪ (G false).own z)) ≃
        (F a).Coins :=
      { toFun p := ((p.1.1, p.1.2.1, fun | none, y => p.1.2.2 y | some z, y => p.2.2.2 y z), p.2.1, p.2.2.1)
        invFun c := ((c.1.1, c.1.2.1, c.1.2.2 none), c.2.1, c.2.2, fun y z => c.1.2.2 (some z) y)
        left_inv _ := rfl
        right_inv c := Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl))) rfl }
    exact (law_equiv f _).symm.trans
      (law_congr fun q => congrArg ((F a true).prods q.1.1) (funext fun y => (add_assoc ..).symm))
  · rw [← law_comp (law_pair_unif (law_fst
      (Ξ := (∀ i m, Bl (((ar a).G (g a) true).mask m ∪ (ar a).further (g a) i)) ×
        ∀ y, Bl (((ar a).G (g a) true).own y ∪ (P a).α (g a).1)) fun k => k) fun _ => law_id) Factors.ideal]
    exact law_prod_congr fun p => (law_comp (law_add_right fun y => (⟨p.2.2 y * b a,
      Bl.mul (Bl.mono (p.2.2 y).2 Finset.subset_union_left) (mem a y)⟩ : Bl (((ar a).G (g a) true).own y))) _).symm

/-- The rows of the first family, among them the masking row, look uniform beside the common factors of the second. -/
theorem prods_false (h : MatrixHides e F) (hF : UMatrix e F) (b : ∀ a, Table (X a)) :
    Secure e (fun a => law fun c : (F a).Coins => (Factors.post c, Factors.prods c (b a) false))
      fun a => law fun q : Bl ((P a).α (g a).1) × (F a).Ideal false => ((q.1 : Table (X a)), Factors.ideal q.2) := by
  have ⟨_, _, _, _, _⟩ := hF
  have ⟨_, _, _, _⟩ := hF.listed
  let M (a) := ∀ y m, Bl (((ar a).G (g a) false).mask m ∪ ((ar a).G (g a) true).own y)
  let f (a) : ((∀ i, Bl ((ar a).further (g a) i)) × (F a false).K × M a) ≃
      (Bl ((P a).α (g a).1) × (F a).Ideal false) × M a :=
    { toFun p := ((p.1 none, p.2.1, fun z => p.1 (some z)), p.2.2)
      invFun q := (fun | none => q.1.1 | some z => q.1.2.2 z, q.1.2.1, q.2)
      left_inv p := Prod.ext (funext fun i => by cases i <;> rfl) rfl
      right_inv _ := rfl }
  refine Secure.congr (Secure.law_prod' ?_) (fun _ => rfl)
    fun a => (law_comp (law_fst_of_bijective (f a).bijective) _).symm
  exact Secure.map (e := ext e fun a => (F a false).K × M a) (Secure.weaken h.first)
    fun p t => (t none, (F p.1 false).prods p.2.1 fun z => t (some z))

end MatrixHides
end NoAdvice
