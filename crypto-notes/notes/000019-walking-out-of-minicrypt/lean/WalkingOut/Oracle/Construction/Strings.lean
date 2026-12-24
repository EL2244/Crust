import WalkingOut.Oracle.Tools.Circuits

/-!
# Writing queries as strings

A query is a row of numbers in unary and strings of known length, so it can be read in only one way. Its bits are wires
of the circuit that asks it, or constants, so putting it together costs no gates.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography
variable {α β : Type} [Bits α] [Bits β] {m n : ℕ} {u v : BitList} {f g : α → BitList}

/-- The number `n` in unary: `n` zeros and a one. -/
def unary (n : ℕ) : BitList := List.replicate n 0 ++ [1]

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

@[simp] theorem unary_append_inj : unary m ++ u = unary n ++ v ↔ m = n ∧ u = v := by
  induction m generalizing n <;> cases n <;> simp_all [unary, List.replicate_succ]

@[simp] theorem ofFn_append_inj {y z : Str n} : List.ofFn y ++ u = List.ofFn z ++ v ↔ y = z ∧ u = v :=
  ⟨fun same => (List.append_inj same (by simp)).imp_left List.ofFn_inj.1, by simp +contextual⟩

/-- The bits of `a`, in a row. -/
def inRow (a : α) : Str (len α) := fun i => bit ((Finite.equivFin (Idx α)).symm i) a

@[simp] theorem inRow_inj [Faithful α] {a b : α} : inRow a = inRow b ↔ a = b :=
  ((Finite.equivFin (Idx α)).symm.surjective.injective_comp_right.comp Faithful.inj).eq_iff

theorem isProj_inRow : IsProj (inRow : α → Str (len α)) := fun _ => bit_mem_inputs _

/-- The string `f a` has a fixed length, and each of its bits is a constant or a bit of `a`. -/
@[fun_prop] def Wired (f : α → BitList) : Prop := ∃ (n : ℕ) (y : α → Str n), IsProj y ∧ ∀ a, f a = List.ofFn (y a)

namespace Wired

@[fun_prop] theorem const (u : BitList) : Wired fun _ : α => u :=
  ⟨_, fun _ => u.get, .const _, fun _ => u.ofFn_get.symm⟩

@[fun_prop] theorem ofFn {y : α → Str n} (h : IsProj y) : Wired fun a => List.ofFn (y a) := ⟨n, y, h, fun _ => rfl⟩

@[fun_prop] theorem append (left : Wired f) (right : Wired g) : Wired fun a => f a ++ g a := by
  obtain ⟨_, y, proj, spells⟩ := left
  obtain ⟨_, z, proj', spells'⟩ := right
  exact ⟨_, _, proj.append proj', by simp [spells, spells']⟩

@[fun_prop] theorem cons (c : F2) (h : Wired f) : Wired fun a => c :: f a := (const [c]).append h

theorem comp {φ : β → α} (h : Wired f) (wiring : IsProj φ) : Wired fun b => f (φ b) :=
  let ⟨n, _, proj, spells⟩ := h
  ⟨n, _, proj.comp wiring, fun b => spells (φ b)⟩

/-- Asking such a string takes one oracle gate, which costs its length. -/
theorem query (h : Wired f) (G : BitList → F2) (short : ∀ a, (f a).length ≤ m) :
    HasCircWith (onWords G).gates (fun a => G (f a)) m := by
  obtain ⟨n, y, proj, spells⟩ := h
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty α
  · exact (IsProj.const (0 : F2)).with.congr isEmptyElim
  · have fits : n ≤ m := by simpa [spells] using short a
    exact (((hasCircWith_query G n).comp_proj proj).mono fits).congr fun a => by rw [spells]

end Wired
end WalkingOut.Oracle
