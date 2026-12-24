import WalkingOut.Oracle.Construction.AllLengths
import Shared.Complexity.Circuit.Boolean

/-!
# The walk has small circuits (Section 10.4)

Whatever the forests are, each bit of a new string takes one elementary gate, and so does the test for the bottom.
-/

noncomputable section
namespace WalkingOut.Oracle.Forests
open Complexity Cryptography Shape
variable (F : Forests) (x : F.Config) (H : BitList → F2) {α : Type} [Bits α] {ℓ S : ℕ}

/-- An elementary gate whose word is made of wires is one gate of the oracle. -/
theorem hasCircWith_gate {g : α → (F.shape ℓ).Gate} (wired : Wired fun a => (g a).word)
    (short : ∀ a, (F.word (g a)).length ≤ S) : HasCircWith (F.oracle x H).gates (fun a => (g a).value (x ℓ)) (S + 1) :=
  ((((Wired.const _).append wired).cons 1).query (F.onStrings x H) fun a => Nat.succ_le_succ (short a)).congr fun a =>
    (F.elementary_word_append x (g a) []).symm.trans (congrArg (F.elementary x) (List.append_nil _))

theorem hasCircWith_childString {j : ℕ} (early : j < (F.shape ℓ).T) (isMove : Bool) {b : α → (F.shape ℓ).Body}
    {r : α → Str (F.shape ℓ).κ} (body : Wired fun a => bodyWord (b a)) (coins : IsProj r) :
    HasCircWith (F.oracle x H).gates (fun a => childString (x ℓ) j (b a) isMove (r a)) (5 * (F.shape ℓ).s ^ 2) := by
  have bit (i : Fin (F.shape ℓ).s) := F.hasCircWith_gate x H (g := fun a => .childBit (⟨j, early⟩, b a, isMove, r a) i)
    (by dsimp only [Gate.word]; fun_prop) fun _ => F.length_childBit_le _ i
  refine ((HasCircWith.pi_const bit).mono ?_).congr fun a => childString_eq (x ℓ) ⟨j, early⟩ ..
  rw [Fintype.card_fin]
  nlinarith

/-- **Each map of the walk has a circuit** whose size is quadratic in the length of a string. -/
theorem efficient (ℓ : ℕ) : (walk (x ℓ)).Sized (F.oracle x H).gates (F.shape ℓ).R (2 ^ (F.shape ℓ).α) (F.shape ℓ).T
    (5 * (F.shape ℓ).s ^ 2) :=
  have := (F.shape ℓ).le_w
  have := (F.shape ℓ).s_eq
  have := Nat.le_self_pow two_ne_zero (F.shape ℓ).s
  have string : Wired fun p : Str (F.shape ℓ).s × Str (F.shape ℓ).κ => bodyWord (.inr p.1) := .cons 1 (by fun_prop)
  { short := by omega
    succeeds _ _ _ := by simp [Shape.walk, pr_zero]
    correct _ _ _ := (hasCirc_eq_const (0 : Str (F.shape ℓ).α)).with.mono (by simp; omega)
    fresh _ _ _ _ _ := F.hasCircWith_childString x H (by omega) false (.const _) .id
    miss _ _ _ _ _ _ := F.hasCircWith_childString x H (by omega) false (.const _) IsProj.id.snd
    remask _ _ early := F.hasCircWith_childString x H early false string IsProj.id.snd
    step _ _ early := F.hasCircWith_childString x H early true string IsProj.id.snd
    atBottom := (F.hasCircWith_gate x H (g := fun y => .heightLe (Fin.last _, .inr y) 0)
      (by dsimp only [Gate.word, bodyWord]; fun_prop) fun _ => F.length_heightLe_le _ 0).mono (by omega) }

end WalkingOut.Oracle.Forests
