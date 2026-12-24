import Mathlib

/-! # Directed graphs with labelled edges

A graph is given by its set of edges. Unlike in the paper, a path may be empty. -/

namespace MatrixMortality

/-- An edge between vertices of type `V`, with a label of type `L`. -/
structure Edge (V L : Type) where
  src : V
  label : L
  dst : V

variable {V L : Type} {E E' : Set (Edge V L)} {s s' t t' : V} {e : Edge V L} {π π' l : List (Edge V L)}

instance [Finite V] [Finite L] : Finite (Edge V L) :=
  .of_surjective (fun x : V × L × V => ⟨x.1, x.2.1, x.2.2⟩) fun e => ⟨(e.src, e.label, e.dst), rfl⟩

/-- `IsPath E s π t` says that `π` is a path from `s` to `t` with its edges in `E`. -/
inductive IsPath (E : Set (Edge V L)) : V → List (Edge V L) → V → Prop
  | nil {s : V} : IsPath E s [] s
  | cons {e : Edge V L} {π : List (Edge V L)} {t : V} : e ∈ E → IsPath E e.dst π t → IsPath E e.src (e :: π) t

@[simp] theorem isPath_nil : IsPath E s [] t ↔ s = t := ⟨fun | .nil => rfl, fun | rfl => .nil⟩

@[simp] theorem isPath_cons : IsPath E s (e :: π) t ↔ e ∈ E ∧ s = e.src ∧ IsPath E e.dst π t :=
  ⟨fun | .cons he h => ⟨he, rfl, h⟩, fun ⟨he, hs, h⟩ => hs ▸ .cons he h⟩

theorem isPath_append : IsPath E s (π ++ π') t' ↔ ∃ t, IsPath E s π t ∧ IsPath E t π' t' := by
  induction π generalizing s with
  | nil => simp
  | cons e π ih => simp [ih, and_assoc]

theorem IsPath.append (h : IsPath E s π t) (h' : IsPath E t π' t') : IsPath E s (π ++ π') t' :=
  isPath_append.2 ⟨t, h, h'⟩

theorem IsPath.mem (h : IsPath E s π t) : ∀ e ∈ π, e ∈ E := by
  induction h with
  | nil => simp
  | cons he _ ih => exact List.forall_mem_cons.2 ⟨he, ih⟩

theorem IsPath.of_mem (h : IsPath E s π t) (mem : ∀ e ∈ π, e ∈ E') : IsPath E' s π t := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (mem _ (.head _)) (ih fun e he => mem e (.tail _ he))

theorem IsPath.mono (h : IsPath E s π t) (sub : E ⊆ E') : IsPath E' s π t := h.of_mem fun e he => sub (h.mem e he)

/-- `Cut E s l t` says that the sequence of edges `l`, which begins at `s` and ends at `t`, is cut into maximal paths:
each of them is nonempty, and none begins where the one before it ends. -/
inductive Cut (E : Set (Edge V L)) : V → List (Edge V L) → V → Prop
  | path {s t : V} {π : List (Edge V L)} : IsPath E s π t → π ≠ [] → Cut E s π t
  | jump {s t s' t' : V} {π l : List (Edge V L)} :
    IsPath E s π t → π ≠ [] → t ≠ s' → Cut E s' l t' → Cut E s (π ++ l) t'

theorem Cut.cons (he : e ∈ E) (h : Cut E s l t) : Cut E e.src (e :: l) t := by
  by_cases joined : e.dst = s
  · subst joined
    cases h with
    | path h _ => exact .path (.cons he h) (by simp)
    | jump h _ ne rest => exact .jump (π := e :: _) (.cons he h) (by simp) ne rest
  · exact .jump (π := [e]) (.cons he .nil) (by simp) joined h

/-- Every nonempty sequence of edges can be cut into maximal paths. -/
theorem cut_of_mem (nonempty : l ≠ []) (mem : ∀ e ∈ l, e ∈ E) :
    Cut E (l.head nonempty).src l (l.getLast nonempty).dst := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨he, mem⟩ := List.forall_mem_cons.1 mem
    cases l with
    | nil => exact .path (.cons he .nil) nonempty
    | cons e' l => exact .cons he (ih (by simp) mem)

end MatrixMortality
