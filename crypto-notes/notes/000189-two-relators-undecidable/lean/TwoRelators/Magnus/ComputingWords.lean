import TwoRelators.Groups.Computing
import TwoRelators.Magnus.Levels

/-! # The operations on levels are computable -/

noncomputable section

namespace TwoRelators.Magnus

open Complexity FreeGroup

variable {X : Type} [Coded X] [DecidableEq X]

theorem isDecidable_span {Y : Set X} (hY : IsDecidable Y) : IsDecidable {u | u ∈ span Y} :=
  have : TuringComputable fun u => restrict Y u := computable_lift (by computable)
  .congr (A := {u | restrict Y u = u}) (by computable) fun _ => mem_span_iff

theorem computable_move {φ : ℤ → ℤ} (hφ : TuringComputable φ) : TuringComputable fun v : FreeGroup (X × ℤ) => move φ v :=
  (computable_lift (f := fun p : X × ℤ => of (p.1, φ p.2)) (by computable)).congr (DFunLike.congr_fun map_eq_lift)

theorem computable_unmark (a : X) : TuringComputable fun v => unmark a v := computable_lift (by computable)

theorem computable_walk (a : X) : TuringComputable fun g => (mark a g, height a g) := by
  let rise (l : X × Bool) : ℤ := if l.1 = a then cond l.2 1 (-1) else 0
  refine .congr (f := fun g : FreeGroup X => g.toWord.foldr (fun l (p : FreeGroup (X × ℤ) × ℤ) =>
    ((if l.1 = a then 1 else cond l.2 (of (l.1, 0)) (of (l.1, 0))⁻¹) *
      FreeGroup.mk (p.1.toWord.map fun m => ((m.1.1, m.1.2 + rise l), m.2)), rise l + p.2)) (1, 0))
    (by unfold rise; computable) fun g => ?_
  conv_lhs => rw [← mk_toWord (x := g)]
  induction g.toWord with
  | nil => simp [← one_eq_mk]
  | cons l w ih =>
    rw [List.foldr_cons, ← ih, ← map.mk (f := fun p : X × ℤ => (p.1, p.2 + rise l)), mk_toWord, mk_cons]
    obtain ⟨x, _ | _⟩ := l <;> by_cases hx : x = a <;> simp [hx, rise, move]

theorem computable_mark (a : X) : TuringComputable (mark a) :=
  TuringComputable.comp (f := fun p : FreeGroup (X × ℤ) × ℤ => p.1) (by computable) (computable_walk a)

theorem computable_height (a : X) : TuringComputable (height a) :=
  TuringComputable.comp (f := fun p : FreeGroup (X × ℤ) × ℤ => p.2) (by computable) (computable_walk a)

theorem computable_relevel (a : X) {φ : ℤ → ℤ} (hφ : TuringComputable φ) : TuringComputable (relevel a φ) := by
  unfold relevel
  computable [computable_unmark a, computable_move (X := X) hφ, computable_mark a, computable_height a]

end TwoRelators.Magnus
