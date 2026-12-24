import KRW.Formulas.Functions

/-!
# Structured inputs as strings

The conjecture speaks of functions on strings. Here a predicate on a structured type becomes such a function, at no cost.
-/

noncomputable section

namespace KRW

open Complexity

/-- Every string can be read as an element of `α`, by overwriting some of its bits with constants or other bits. -/
class Readable (α : Type) [Bits α] : Prop where
  read : ∃ r : (Idx α → F2) → α, IsProj r ∧ ∀ x, r (bits x) = x

variable {α β ι : Type} [Bits α] [Bits β] {M : Measure} {d : ℝ}

instance : Readable F2 := ⟨fun v => v (), IsProj.apply _, fun _ => rfl⟩

@[simp] theorem toF2_true : toF2 true = 1 := rfl
@[simp] theorem toF2_false : toF2 false = 0 := rfl
@[simp] theorem toF2_eq_one {b : Bool} : toF2 b = 1 ↔ b = true := by decide +revert
@[simp] theorem toF2_decide (c : F2) : toF2 (c = 1) = c := by decide +revert

@[fun_prop] theorem isProj_toF2 {f : α → Bool} (h : IsProj f) : IsProj fun x => toF2 (f x) := h

theorem isProj_decide {f : α → F2} (h : IsProj f) : IsProj fun x => decide (f x = 1) := fun _ => by
  have := h ()
  change (fun x => toF2 (f x = 1)) ∈ _
  simpa using this

instance : Readable Bool := ⟨fun v => v () = 1, isProj_decide (IsProj.apply _), by rintro (_ | _) <;> rfl⟩

instance [hα : Readable α] [hβ : Readable β] : Readable (α × β) := by
  obtain ⟨r, hr, er⟩ := hα
  obtain ⟨s, hs, es⟩ := hβ
  exact ⟨fun v => (r fun i => v (.inl i), s fun i => v (.inr i)),
    (hr.comp (.pi fun _ => .apply _)).prodMk (hs.comp (.pi fun _ => .apply _)), fun x => Prod.ext (er x.1) (es x.2)⟩

instance [Finite ι] [hα : Readable α] : Readable (ι → α) := by
  obtain ⟨r, hr, er⟩ := hα
  exact ⟨fun v i => r fun j => v ⟨i, j⟩, .pi fun _ => hr.comp (.pi fun _ => .apply _), fun x => funext fun i => er (x i)⟩

instance {m n : Type} [Finite m] [Finite n] [Readable α] : Readable (Matrix m n α) := inferInstanceAs (Readable (m → n → α))

variable [Readable α]

/-- The string of an element. -/
def write (x : α) : Fin (len α) → Bool := fun i => bit ((Finite.equivFin (Idx α)).symm i) x = 1

/-- The element that a string stands for. -/
def read (y : Fin (len α) → Bool) : α := (Readable.read (α := α)).choose fun i => toF2 (y (Finite.equivFin (Idx α) i))

omit [Readable α] in
@[fun_prop] theorem isProj_write {φ : β → α} (h : IsProj φ) : IsProj fun x => write (φ x) :=
  .pi fun _ => isProj_decide (h.bit _)

@[fun_prop] theorem isProj_read {φ : β → Fin (len α) → Bool} (h : IsProj φ) : IsProj fun x => read (φ x) :=
  (Readable.read (α := α)).choose_spec.1.comp (.pi fun _ => isProj_toF2 ((IsProj.apply _).comp h))

@[simp] theorem read_write (x : α) : read (write x) = x := by
  unfold read
  refine Eq.trans (congrArg _ (funext fun i => ?_)) ((Readable.read (α := α)).choose_spec.2 x)
  exact (toF2_decide _).trans (congrArg (bit · x) (Equiv.symm_apply_apply _ i))

open Classical in
/-- A predicate, as a total function on strings. -/
def asFn (p : α → Prop) : BoolFn (Fin (len α)) := fun y => p (read y)

/-- A predicate with a promise, as a partial function on strings. -/
def asPartial (valid p : α → Prop) : PartialFn (Fin (len α)) := PFun.res (asFn p) {y | valid (read y)}

@[simp] theorem asFn_eq_true {p : α → Prop} {y : Fin (len α) → Bool} : asFn p y = true ↔ p (read y) := by simp [asFn]

theorem mem_asPartial {valid p : α → Prop} {y : Fin (len α) → Bool} {b : Bool} :
    b ∈ asPartial valid p y ↔ valid (read y) ∧ (p (read y) ↔ b = true) :=
  (PFun.mem_res ..).trans (and_congr_right' (by rw [Bool.eq_iff_iff, asFn_eq_true]))

theorem Measure.of_asFn_le_iff {p : α → Prop} : M.of (asFn p) ≤ d ↔ M.Decides d p :=
  of_le_iff.trans ⟨fun h => (h.comp_proj fun x : α => write x).congr (by simp),
    fun h => (h.comp_proj fun y => read y).congr (by simp)⟩

end KRW
