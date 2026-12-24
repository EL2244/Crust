import Superquadratic.Tautologies.Meaning
import Superquadratic.UpperBounds.Hilbert
/-!
# Adding up the rows

The cylinder has constant size. So for each bit of a word, the argument that every row sums to zero is a single tautology of
constant size, which can serve as an axiom.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable {V : Type} (W H : ℕ) (special : Fin 7 → ℕ)

/-- On a cylinder with W columns and top row H, if the bits f are zero in the bottom row, obey (Sum), and are zero in the top
row outside seven special columns, then these seven bits sum to zero. -/
def rowsAddUp (f g : Fin (H + 1) → ZMod W → Formula V) : Formula V :=
  (all (List.range W) fun c : ℕ => f 0 c ⇔ .const false) ⇒
  (all (List.finRange H) fun y => all (List.range W) fun c : ℕ =>
    f y.succ c ⇔ plus (plus (f y.castSucc c) (g y.castSucc c)) (g y.castSucc (c + 1))) ⇒
  (all (List.range W) fun c : ℕ => if ∃ t, (c : ZMod W) = special t then .const true else f (.last H) c ⇔ .const false) ⇒
  ((List.finRange 7).map fun t => f (.last H) (special t)).foldr plus (.const false) ⇔ .const false

/-- The size of this tautology. -/
def rowsSize : ℕ := (rowsAddUp W H special (fun y c => .var (y, c, false)) fun y c => .var (y, c, true)).size

variable {W H special} [NeZero W] (distinct : Function.Injective fun t => (special t : ZMod W))
  (f g : Fin (H + 1) → ZMod W → Formula V)
include distinct

theorem tautology_rowsAddUp : (rowsAddUp W H special f g).Tautology := by
  intro v
  have columns (P : ZMod W → Formula V) : (all (List.range W) fun c : ℕ => P c).eval v = true → ∀ c, (P c).eval v = true :=
    fun h c => by simpa using eval_all.1 h c.val (List.mem_range.2 c.val_lt)
  have bits {A B : Formula V} : (A ⇔ B).eval v = true ↔ toBit (A.eval v) = toBit (B.eval v) := by rw [eval_iff, toBit_inj]
  simp only [rowsAddUp, eval_imp]
  intro bottom step top
  have rows (y : Fin (H + 1)) : ∑ c, toBit ((f y c).eval v) = 0 := by
    induction y using Fin.induction with
    | zero => exact Finset.sum_eq_zero fun c _ => bits.1 (columns (f 0 · ⇔ .const false) bottom c)
    | succ y ih =>
      -- Every g occurs twice.
      have step c := bits.1 (columns (fun c => f y.succ c ⇔ plus (plus (f y.castSucc c) (g y.castSucc c))
        (g y.castSucc (c + 1))) (eval_all.1 step y (List.mem_finRange y)) c)
      have shift := Equiv.sum_comp (Equiv.addRight (1 : ZMod W)) fun c => toBit ((g y.castSucc c).eval v)
      simp only [step, toBit_plus, Finset.sum_add_distrib, ih, zero_add]
      exact (congrArg _ shift).trans (CharTwo.add_self_eq_zero _)
  have seven : ∑ t, toBit ((f (.last H) (special t)).eval v) = 0 := by
    rw [← rows (.last H), ← Finset.sum_image (f := fun c => toBit ((f (.last H) c).eval v)) fun _ _ _ _ h => distinct h]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have := columns (fun c => if ∃ t, c = special t then .const true else f (.last H) c ⇔ .const false) top c
    rw [ite_eq_right (by simpa [eq_comm] using hc)] at this
    exact bits.1 this
  have total (l : List (Formula V)) :
      toBit ((l.foldr plus (.const false)).eval v) = (l.map fun A => toBit (A.eval v)).sum := by
    induction l with
    | nil => rfl
    | cons A l ih => rw [List.foldr_cons, toBit_plus, ih, List.map_cons, List.sum_cons]
  rw [bits, total, List.map_map, ← Fin.sum_univ_def]
  exact seven

theorem isAxiom_rowsAddUp : IsAxiom (rowsSize W H special) (rowsAddUp W H special f g) := by
  refine ⟨_, _, fun p => if p.2.2 then g p.1 p.2.1 else f p.1 p.2.1, tautology_rowsAddUp distinct
    (fun y c => .var (y, c, false)) fun y c => .var (y, c, true), le_rfl, ?_⟩
  have subst_all {ι α : Type} (σ : ι → Formula V) (l : List α) (P : α → Formula ι) :
      (all l P).subst σ = all l fun a => (P a).subst σ := by induction l <;> simp_all [all, Formula.subst]
  simp only [rowsAddUp, Formula.subst, subst_all, apply_ite (Formula.subst _)]
  rfl

end Superquadratic.UpperBounds
