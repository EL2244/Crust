import WalkingOut.Definitions.KeyAgreement
import Shared.Cryptography.ExtraGates.Rules
import Shared.Cryptography.Spaces

/-!
# Branching in circuits with extra gates

A circuit computes all the branches and selects one. Below, `IsProj f` says that `f` takes only wires and constants, and
`h.with` regards an ordinary circuit as one with extra gates.
-/

namespace WalkingOut
open Complexity Cryptography
variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {O : GateSet} {s : ℕ}

/-- A number below `n` has at most `n` bits. -/
theorem len_fin_le (n : ℕ) : len (Fin n) ≤ n := len_fin.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

/-- Branching on a bit. -/
theorem circuit_if {test : α → F2} {f g : α → β} {t u : ℕ} (bit : HasCircWith O test s) (yes : HasCircWith O f t)
    (no : HasCircWith O g u) : HasCircWith O (fun x => if test x = 1 then f x else g x) (s + t + u + 3 * len β) := by
  have select := HasCirc.ite (α := F2 × β × β) (u := 0) (s := 0) (t := 0) IsProj.id.fst.hasCirc
    IsProj.id.snd.fst.hasCirc IsProj.id.snd.snd.hasCirc
  exact (select.with.comp (bit.prodMk (yes.prodMk no))).mono (by omega)

/-- Branching on a part of the input that has few values. -/
theorem circuit_by_cases [Faithful γ] [Fintype γ] {f : γ → α → β} {v : α → γ} (known : IsProj v)
    (each : ∀ c, HasCircWith O (f c) s) :
    HasCircWith O (fun x => f (v x) x) (Fintype.card γ * (s + len γ + 2 * len β)) := by
  have select := HasCirc.lookup (α := (γ → β) × γ) (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc
  have all := HasCircWith.pi_const (f := fun x c => f c x) each
  exact (select.with.comp (all.prodMk (known.with (s := 0)))).mono (le_of_eq (by ring))

/-- An argument may be missing. Put any value in its place, and discard the result afterwards. -/
theorem circuit_on_option {f : α → β → γ} (size : HasCircWith O (fun x : α × β => f x.1 x.2) s) (d : γ) :
    HasCircWith O (fun x : α × Option β => x.2.elim d (f x.1)) (s + len β + 3 * len γ) := by
  obtain _ | ⟨⟨b⟩⟩ := isEmpty_or_nonempty β
  · exact (IsProj.const d).with.congr fun x => by rw [Subsingleton.elim x.2 none, Option.elim]
  have present := (IsProj.id (α := Option β)).bit (Sum.inl ())
  have fill : HasCirc (fun o : Option β => o.getD b) (len β * 1) := .of_bits fun j =>
    (present.op (fun p x => if p = 1 then x else bit j b) ((IsProj.id (α := Option β)).bit (Sum.inr j))).congr
      fun o => by cases o <;> rfl
  have value := size.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk (fill.comp_proj IsProj.id.snd)).with
  have result := circuit_if (s := 0) (u := 0) (present.comp IsProj.id.snd).with value (IsProj.const d).with
  exact (result.congr fun (_, o) => by cases o <;> rfl).mono (by omega)

end WalkingOut
