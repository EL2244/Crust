import LearningDnf.ManyKeys.Defs

/-! # Adding up arrays with two parts -/

namespace LearningDnf.ManyKeys
open Pke Finset

variable {B Y : Type} [Fintype B] {n : ℕ}

/-- Any function ignores a block that is overwritten first. -/
theorem isCylinderSum_update [DecidableEq B] (h : Fin n → B → (B → Y) → F2) (y₀ : Y) :
    IsCylinderSum n fun y => ∑ ν, ∏ j, h ν j (Function.update y j y₀) :=
  ⟨Fin n, inferInstance, fun ν j y => h ν j (Function.update y j y₀), by simp,
    fun ν j y y' same => congrArg (h ν j) (funext fun i => by by_cases e : i = j <;> simp [e, same]), fun _ => rfl⟩

end LearningDnf.ManyKeys

namespace LearningDnf.HasTwoParts
open Pke Finset

variable {R B Y M : Type} [Fintype B] {ρ ρ' n n' : ℕ} {Θ Θ' : R → (B → Y) → M → F2}

theorem congr (h : HasTwoParts ρ n Θ) (e : ∀ r y m, Θ' r y m = Θ r y m) : HasTwoParts ρ n Θ' :=
  (funext fun r => funext₂ (e r) : Θ' = Θ) ▸ h

theorem of_cylinders (ρ : ℕ) (h : ∀ r m, IsCylinderSum n (Θ r · m)) : HasTwoParts ρ n Θ :=
  ⟨0, 0, fun r m => (h r m).congr fun _ => by simp⟩

theorem product (E : R → (B → Y) → F2) (W : (B → Y) → M → F2) : HasTwoParts 1 0 fun r y m => E r y * W y m :=
  ⟨fun _ => E, fun _ => W, fun r m => IsCylinderSum.zero.congr fun y => by rw [Fin.sum_univ_one]; exact ZModModule.add_self _⟩

theorem add (h : HasTwoParts ρ n Θ) (h' : HasTwoParts ρ' n' Θ') :
    HasTwoParts (ρ + ρ') (n + n') fun r y m => Θ r y m + Θ' r y m := by
  obtain ⟨E, W, h⟩ := h
  obtain ⟨E', W', h'⟩ := h'
  refine ⟨Fin.append E E', Fin.append W W', fun r m => ((h r m).add (h' r m)).congr fun y => ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem mono (h : HasTwoParts ρ n Θ) (rank : ρ ≤ ρ') (cylinders : n ≤ n') : HasTwoParts ρ' n' Θ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le rank
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le cylinders
  exact (h.add (of_cylinders (Θ := fun _ _ _ => 0) a fun _ _ => .zero)).congr fun _ _ _ => (add_zero _).symm

theorem sum {ι : Type} [Fintype ι] {Θ : ι → R → (B → Y) → M → F2} (h : ∀ i, HasTwoParts ρ n (Θ i)) :
    HasTwoParts (Fintype.card ι * ρ) (Fintype.card ι * n) fun r y m => ∑ i, Θ i r y m := by
  classical
  suffices ∀ s : Finset ι, HasTwoParts (#s * ρ) (#s * n) fun r y m => ∑ i ∈ s, Θ i r y m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact of_cylinders _ fun _ _ => IsCylinderSum.zero.congr fun _ => sum_empty
  | insert a s new ih =>
    rw [card_insert_of_notMem new, Nat.succ_mul, Nat.succ_mul]
    exact (ih.add (h a)).congr fun _ _ _ => by rw [sum_insert new, add_comm]

end LearningDnf.HasTwoParts
