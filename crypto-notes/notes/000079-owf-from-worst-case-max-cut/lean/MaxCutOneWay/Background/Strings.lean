import MaxCutOneWay.Background.Resize
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient

/-!
# Looking up a bit of a string

The shared library's `orZero s` is the string `s`, continued by zeros.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Complexity Cryptography

variable {n : ℕ}

theorem orZero_of_lt (s : Str n) {i : ℕ} (lt : i < n) : orZero s i = s ⟨i, lt⟩ := dite_eq_left lt

@[simp] theorem orZero_fin (s : Str n) (i : Fin n) : orZero s i = s i := dite_eq_left i.2

variable [Scale] [Model] {X : ℕ → Type} [∀ N, Stored (X N)]

@[locality] theorem local_orZero {m : ℕ → ℕ} [Param m] {s : ∀ N, X N → Str (m N)} {i : ∀ N, X N → ℕ} (hs : Local s)
    (hi : Local i) : Local fun N x => orZero (s N x) (i N x) :=
  Local.dite (c := fun N x => i N x < m N) (f := fun N x h => s N x ⟨i N x, h⟩) (g := fun _ _ _ => 0) (hi.lt (.param m))
    ((hs.comp Local.id.subtype_val).app (hi.comp Local.id.subtype_val).fin_mk) (.zmod_zero (q := fun _ => 2))

@[locality] theorem local_ofBool {b : ∀ N, X N → Bool} (h : Local b) : Local fun N x => F2.ofBool (b N x) :=
  h.recode fun N x => by cases b N x <;> rfl

@[locality] theorem local_toBool {b : ∀ N, X N → F2} (h : Local b) : Local fun N x => F2.toBool (b N x) :=
  have same : ∀ b : F2, b.val = (F2.toBool b).toNat := by decide
  h.recode fun _ _ => congrArg Words.single (same _)

end MaxCutOneWay
