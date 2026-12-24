import EarlyWarning.Definitions.Tests
import Shared.Probability.Basic

/-! # Lists of independent errors -/

noncomputable section
namespace EarlyWarning

theorem t_eq : t = 384 := t_def

variable {Ω : Type} [Finite Ω] [Nonempty Ω]

@[simp] theorem randomList_zero : randomList Ω 0 = .pure [] := by simp [randomList]

theorem randomList_succ (v : ℕ) : randomList Ω (v + 1) = (unif Ω).bind fun a => (randomList Ω v).map (a :: ·) := by
  rw [randomList, law_finCons]
  simp [randomList]

theorem randomList_add (v w : ℕ) : randomList Ω (v + w) = (randomList Ω v).bind fun x => (randomList Ω w).map (x ++ ·) := by
  induction v with
  | zero => simp
  | succ v ih => rw [add_right_comm, randomList_succ, randomList_succ, ih]; rfl

@[simp] theorem mem_support_randomList {v : ℕ} {x : List Ω} : x ∈ (randomList Ω v).support ↔ x.length = v := by
  rw [randomList, mem_support_law]
  exact ⟨by rintro ⟨y, rfl⟩; simp, by rintro rfl; exact ⟨fun i => x[i], by simp⟩⟩

theorem pr_randomList_forall (E : Ω → Prop) (v : ℕ) : ((randomList Ω v).pr fun x => ∀ a ∈ x, E a) = (unif Ω).pr E ^ v := by
  simpa [randomList] using pr_unif_forall (ι := Fin v) E

end EarlyWarning
