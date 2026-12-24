import QuantumEvenMansour.Basic.Paths

/-! # What a swap changes

A swap in round `c` changes two entries of that round and nothing else. Its two paths cover the same points before and
after, and it has the same effect on the ends of the paths whichever round it is made in. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
variable {X : Type} {ℓ : ℕ}

@[simp] theorem twist_first (c : Fin ℓ) (σ : Perm X) (H : Layers ℓ X) : twist c σ H 0 = H 0 := by simp [twist]

@[simp] theorem twist_last (c : Fin ℓ) (σ : Perm X) (H : Layers ℓ X) :
    twist c σ H (Fin.last ℓ) = H (Fin.last ℓ) * σ := by simp [twist]

theorem path_twist (c : Fin ℓ) {σ : Perm X} (H : Layers ℓ X) {a : X} (h : σ a = a) : path (twist c σ H) a = path H a := by
  funext i
  by_cases hi : (c : ℕ) < i <;> simp [path, twist, hi, h]

variable [AddCommGroup X] (k : ℕ → X) (x : Point (Fin ℓ) X)

theorem rounds_twist_of_ne {c j : Fin ℓ} (ne : c ≠ j) (σ : Perm X) (H : Layers ℓ X) :
    rounds k (twist c σ H) j = rounds k H j := by
  have same : (c : ℕ) < j + 1 ↔ (c : ℕ) < j := by have := Fin.val_ne_of_ne ne; omega
  simp only [rounds, twist, Fin.val_succ, Fin.val_castSucc, same]
  split_ifs
  · simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  · rfl

/-- The label of the path through the point `x`. -/
def label (H : Layers ℓ X) : X :=
  if x.2.1 then (H x.1.succ).symm x.2.2 else (H x.1.castSucc).symm (x.2.2 - k x.1)

theorem passes_iff (H : Layers ℓ X) (a : X) : Passes k (path H a) x ↔ a = label k x H := by
  obtain ⟨j, _ | _, u⟩ := x <;> simp [Passes, side, entryAt, path, label, Equiv.eq_symm_apply, eq_sub_iff_add_eq]

theorem exists_passes_iff (H : Layers ℓ X) (U : Finset X) : (∃ a ∈ U, Passes k (path H a) x) ↔ label k x H ∈ U :=
  ⟨fun ⟨a, ha, h⟩ => (passes_iff k x H a).1 h ▸ ha, fun h => ⟨_, h, (passes_iff k x H _).2 rfl⟩⟩

/-- The answer at `x` is read off the path through `x`. -/
theorem answer_eq_of_passes {H : Layers ℓ X} {a : X} (h : Passes k (path H a) x) :
    answer (rounds k H) x = side (!x.2.1) (entryAt k (path H a) x.1) := by
  obtain ⟨j, _ | _, u⟩ := x
  · obtain rfl : H j.castSucc a + k j = u := h
    exact rounds_apply k H j a
  · obtain rfl : H j.succ a = u := h
    exact (rounds k H j).symm_apply_eq.2 (rounds_apply k H j a).symm

/-- Reconnecting other paths does not change the answer at `x`. -/
theorem answer_twist (c : Fin ℓ) {σ : Perm X} {H : Layers ℓ X} (h : σ (label k x H) = label k x H) :
    answer (rounds k (twist c σ H)) x = answer (rounds k H) x := by
  have on : Passes k (path H (label k x H)) x := (passes_iff k x H _).2 rfl
  have on' : Passes k (path (twist c σ H) (label k x H)) x := by rwa [path_twist c H h]
  rw [answer_eq_of_passes k x on, answer_eq_of_passes k x on', path_twist c H h]

/-- Nor does reconnecting paths in another round. -/
theorem answer_twist_of_ne {c : Fin ℓ} (ne : c ≠ x.1) (σ : Perm X) (H : Layers ℓ X) :
    answer (rounds k (twist c σ H)) x = answer (rounds k H) x := by
  rw [answer, answer, rounds_twist_of_ne k ne]

/-- A set of paths that are reconnected among themselves covers the same points as before. -/
theorem label_twist_mem (c : Fin ℓ) {σ : Perm X} {U : Finset X} (h : ∀ a, σ a ∈ U ↔ a ∈ U) (H : Layers ℓ X) :
    label k x (twist c σ H) ∈ U ↔ label k x H ∈ U := by
  have layer (i : Fin (ℓ + 1)) (u : X) : (twist c σ H i).symm u ∈ U ↔ (H i).symm u ∈ U := by
    unfold twist
    split_ifs
    · show σ.symm ((H i).symm u) ∈ U ↔ _
      rw [← h, Equiv.apply_symm_apply]
    · rfl
  unfold label
  split_ifs <;> exact layer _ _

end QuantumEvenMansour.Majority
