import EKEM.Straight.Matrices
import EKEM.Straight.Strings
import EKEM.Definitions.KEM

/-! # How the reduction stores its data -/

noncomputable section
namespace EKEM
open Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t u : ℕ}

/-! ## Values with a promise -/

instance {p : β → Prop} : Bits (Subtype p) := .comap Subtype.val

@[simp] theorem len_subtype {p : β → Prop} : len (Subtype p) = len β := rfl

@[fun_prop] theorem isProj_val {p : β → Prop} {f : α → Subtype p} (h : IsProj f) : IsProj fun x => (f x).1 := h

theorem Straight.subtype {p : β → Prop} {f : α → β} (h : Straight f t) (hp : ∀ x, p (f x)) :
    Straight (fun x => (⟨f x, hp x⟩ : Subtype p)) t := h

/-! ## Optional values

They are stored as a flag followed by the value, or by zeros. -/

@[fun_prop] theorem isProj_some {f : α → β} (h : IsProj f) : IsProj fun x => some (f x) :=
  Sum.rec (fun _ => const_mem_inputs 1) h

@[fun_prop] theorem isProj_isSome {f : α → Option β} (h : IsProj f) : IsProj fun x => (f x).isSome := fun _ =>
  (congrArg (· ∈ inputs α) (funext fun x => by dsimp only; cases f x <;> rfl)).mp (h (Sum.inl ()))

theorem straight_getD (default : β) : Straight (fun o : Option β => o.getD default) (len β * 7) :=
  .of_bits fun j =>
    (((Straight.free fun o : Option β => (o.isSome, bit (α := Option β) (Sum.inr j) o)).small
      fun r => bif r.1 then r.2 else bit j default).congr fun o => by cases o <;> rfl).mono (by simp)

theorem Straight.getD {f : α → Option β} (h : Straight f t) (default : β) :
    Straight (fun x => (f x).getD default) (t + len β * 7) :=
  (straight_getD default).comp h

/-- A string of length `a`, or an abort. -/
def optionBits (a : ℕ) (o : Option (List Bool)) : Option (Fin a → Bool) := o.map fun x i => padded x i

/-! ## Keys and codes -/

instance : Bits PublicKey := .comap fun pk => (fun i : Fin 512 => padded pk.seed i, pk.P, pk.T, pk.t)

@[fun_prop] theorem isProj_seed {pk : α → PublicKey} (h : IsProj pk) (i : Fin 512) :
    IsProj fun x => padded (pk x).seed i := fun j => h (Sum.inl ⟨i, j⟩)

@[fun_prop] theorem isProj_P {pk : α → PublicKey} (h : IsProj pk) : IsProj fun x => (pk x).P :=
  fun j => h (Sum.inr (Sum.inl j))

@[fun_prop] theorem isProj_T {pk : α → PublicKey} (h : IsProj pk) : IsProj fun x => (pk x).T :=
  fun j => h (Sum.inr (Sum.inr (Sum.inl j)))

@[fun_prop] theorem isProj_t {pk : α → PublicKey} (h : IsProj pk) : IsProj fun x => (pk x).t :=
  fun j => h (Sum.inr (Sum.inr (Sum.inr j)))

/-- A padded code is kept as `R` words that span it. -/
abbrev Rows : Type := Fin R → Word × F

abbrev rowSpan (g : Rows) : Padded := .span F (Set.range g)

end EKEM
