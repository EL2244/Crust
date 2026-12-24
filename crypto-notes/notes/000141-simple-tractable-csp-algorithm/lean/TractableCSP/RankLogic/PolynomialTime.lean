import TractableCSP.RankLogic.Definitions
import TractableCSP.Deletion
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.PolyTime.Tactic

/-!
# A formula is evaluated in polynomial time

This is a check on the definition of the logic: it defines nothing outside P.
-/

noncomputable section
namespace TractableCSP
open Finset Function Complexity Classical

/-- An inflationary fixed point is reached after as many stages as there are elements. -/
theorem exists_stage_iff {β : Type} [Fintype β] (new : Set β → Set β) (y : β) :
    (∃ stage, y ∈ (fun S => S ∪ new S)^[stage] ∅) ↔ y ∈ (fun S => S ∪ new S)^[Fintype.card β] ∅ := by
  refine ⟨fun ⟨stage, mem⟩ => ?_, fun mem => ⟨_, mem⟩⟩
  have dual : Semiconj compl (fun S => S ∪ new S) (prune fun Z z => z ∉ new Zᶜ) := fun S => by ext; simp [prune]
  have stopped := deletion_stops (test := fun Z z => z ∉ new Zᶜ) (start := (∅ : Set β)ᶜ) (n := Fintype.card β) (by simp)
  rw [← dual.iterate_right, ← dual, compl_inj_iff] at stopped
  rw [← iterate_fixed (f := fun S => S ∪ new S) stopped stage, ← iterate_add_apply, add_comm, iterate_add_apply]
  exact id_le_iterate_of_id_le (f := fun S => S ∪ new S) (fun _ => Set.subset_union_left) _ _ mem

theorem ptime_entry {α : Type} {e : α → Tree} {n : α → ℕ} {m : ℕ} (i : Fin m) :
    PTime (ext e fun a => Fin m → Fin (n a)) fun x => x.2 i :=
  PTime.app (fun x : Σ a, Fin m → Fin (n a) => x.2) (fun _ => i) .var (.const i)

/-- If the elements, the relations and the values of the free variables are computed, then so is the truth value. -/
theorem Formula.pdec {σ : Vocabulary} {X : Type} (φ : Formula σ X) {α : Type} {e : α → Tree} {n : α → ℕ}
    {M : ∀ a, σ.Structure (Fin (n a))} {v : ∀ a, X → Fin (n a)} (hn : PTime e n)
    (hM : ∀ r (R : σ.Relations r), PDec (ext e fun a => Fin r → Fin (n a)) fun x => (M x.1).RelMap R x.2)
    (hv : ∀ x, PTime e fun a => v a x) : PDec e fun a => φ.Holds (M a) (v a) := by
  induction φ generalizing α with
  | rel R x => exact (hM _ R).pull (fun a => ⟨a, v a ∘ x⟩) (PTime.pi_const fun i => hv (x i)).ptree_ext
  | eq x y => exact .eq (hv x) (hv y)
  | not φ ih => exact (ih hn hM hv).not
  | and φ ψ ihφ ihψ => exact (ihφ hn hM hv).and (ihψ hn hM hv)
  | ex φ ih =>
    refine .ex (.fin hn) (ih hn.weaken (fun r R => (hM r R).pull _ (ptree_ext.ext_map _)) fun
      | none => .var
      | some x => (hv x).weaken)
  | ifp m φ x ih =>
    have tuples : Listed e fun a => Fin m → Fin (n a) := .piConst _ (.fin hn)
    let grow (a) (S : Finset (Fin m → Fin (n a))) :=
      S ∪ univ.filter fun y => φ.Holds (expand (M a) S) (Sum.elim (v a) y)
    have step : PTime (ext e fun a => Finset (Fin m → Fin (n a))) fun x => grow x.1 x.2 := by
      refine PTime.var.union ((PTime.univ (tuples.pull _ ptree_ext)).finsetFilter (ih hn.weaken.weaken ?_ ?_))
      · rintro r (R | ⟨⟨⟩⟩)
        · exact (hM r R).pull _ (((PTree.pull ptree_ext _ ptree_ext)).ext_map _)
        · exact PDec.mem .var PTime.var.weaken.weaken
      · rintro (x | i)
        · exact (hv x).weaken.weaken
        · exact ptime_entry i
    refine (PDec.mem (.pi_const fun i => hv (x i))
      (PTime.iterate (.finset tuples) step (.fintypeCard tuples) .empty)).congr fun a => ?_
    have same : Semiconj (fun S : Finset (Fin m → Fin (n a)) => (S : Set _)) (grow a)
        fun S => S ∪ {y | φ.Holds (expand (M a) S) (Sum.elim (v a) y)} := fun S => by simp [grow]
    refine (exists_stage_iff (fun S => {y | φ.Holds (expand (M a) S) (Sum.elim (v a) y)}) _).trans ?_
    rw [← coe_empty, ← same.iterate_right]
    rfl
  | sameRank p prime m m' φ ψ ihφ ihψ =>
    have := Fact.mk prime
    have rows : Listed e fun a => Fin m → Fin (n a) := .piConst _ (.fin hn)
    have columns : Listed e fun a => Fin m' → Fin (n a) := .piConst _ (.fin hn)
    have rank {entry : ∀ a, (Fin m → Fin (n a)) → (Fin m' → Fin (n a)) → Prop}
        (h : PDec (ext (ext e fun a => Fin m → Fin (n a)) fun x => Fin m' → Fin (n x.1)) fun x => entry x.1.1 x.1.2 x.2) :
        PTime e fun a => Matrix.rank (Matrix.of fun i j => if entry a i j then (1 : ZMod p) else 0) :=
      (PTime.finrankSpan (.const (ZMod p)) (.lam rows (.lam (columns.pull _ ptree_ext) (.ite h (.const 1) (.const 0))))).congr
        fun _ => Matrix.rank_eq_finrank_span_row _
    refine .eq (rank (ihφ hn.weaken.weaken ?_ ?_)) (rank (ihψ hn.weaken.weaken ?_ ?_))
    all_goals first
      | exact fun r R => (hM r R).pull _ (((PTree.pull ptree_ext _ ptree_ext)).ext_map _)
      | exact fun
        | .inl x => (hv x).weaken.weaken
        | .inr (.inl i) => (ptime_entry i).weaken
        | .inr (.inr j) => ptime_entry j

end TractableCSP
