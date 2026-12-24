import Vrf.Vole.Statement.Rounds
import Vrf.Vole.Proof.Val
/-! # The verifier's run on a table -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (C : Chain R V Salt F) (g : (z : Z) → V z)
  (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later)
namespace Chain
theorem stage_succ {r : ℕ} (h : r < R.more) : C.stage g s σ f q π (r + 1) =
    (val g (C.next (R.more - 1 - r) (C.stage g s σ f q π r).1 (π.msgs ⟨r, h⟩)),
      (val g (C.ask (R.more - 1 - r) (C.stage g s σ f q π r).1), π.msgs ⟨r, h⟩) :: (C.stage g s σ f q π r).2) := by
  simp [stage, h]
theorem stage_length {r : ℕ} (h : r ≤ R.more) : (C.stage g s σ f q π r).2.length = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [stage_succ (h := h)]; simp [ih (by omega)]
theorem val_rounds (k r : ℕ) (e : r + k = R.more) (a : Fin k → List R.Ch → R.Msg)
    (ha : ∀ j l, a j l = π.msgs ⟨r + j, by omega⟩) :
    val g (C.rounds k a (C.stage g s σ f q π r).1 (C.stage g s σ f q π r).2) = C.stage g s σ f q π R.more := by
  induction k generalizing r with
  | zero => obtain rfl : r = R.more := by omega
            rfl
  | succ k ih =>
    have := ih (r + 1) (by omega) (fun j => a j.succ) fun j l => by rw [ha]; congr 2; simp; omega
    rw [stage_succ (h := by omega), show R.more - 1 - r = k by omega] at this
    simp only [rounds, val_bind, ha, Fin.val_zero, Nat.add_zero] at this ⊢
    exact this
theorem val_replay : val g (C.replay s σ f q π) = C.h₃ g s σ f q π := by
  have := C.val_rounds g s σ f q π R.more 0 (by simp) (fun r _ => π.msgs r) (by simp)
  simp only [replay, val_bind]
  erw [this]; rfl
theorem val_accepts : val g (C.accepts s σ f q π) = true ↔ π.c ≠ 0 ∧ val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c := by
  simp [accepts, val_replay]
end Chain
end Vrf.Vole
