import EKEX.Cost

/-! # Two small classical steps: trying all candidates, and mending a parity check -/

noncomputable section
namespace EKEX.Ends
open Finset LinearCode Matrix Complexity

section
variable {α β κ : Type} [Fintype κ] {P : κ → Prop} {f : κ → β} {d : β}

open Classical in
/-- The value of `f` at some candidate that passes the test `P`, or `d` if none does. -/
def pick (P : κ → Prop) (f : κ → β) (d : β) : β := (univ : Finset κ).toList.foldr (fun a b => if P a then f a else b) d

theorem pick_spec (P : κ → Prop) (f : κ → β) (d : β) : (∃ a, P a ∧ pick P f d = f a) ∨ (∀ a, ¬P a) ∧ pick P f d = d := by
  suffices (∃ a, P a ∧ pick P f d = f a) ∨ (∀ a ∈ (univ : Finset κ).toList, ¬P a) ∧ pick P f d = d by simpa using this
  unfold pick
  induction (univ : Finset κ).toList with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons a l ih =>
    by_cases k : P a
    · exact .inl ⟨a, k, ite_eq_left k⟩
    · simpa [k] using ih

theorem circuit_pick [Bits α] [Bits β] {P : α → κ → Prop} {f : α → κ → β} {n : ℕ} (d : β) (few : Fintype.card κ ≤ n)
    (short : len β ≤ 2 ^ 40) {s : ℕ} (test : ∀ a, HasCirc (fun x => P x a) s) (value : ∀ a, HasCirc (fun x => f x a) s) :
    HasCirc (fun x => pick (P x) (f x) d) (n * (2 * s + 2 ^ 50)) := by
  refine Circuit.mono (s := (univ : Finset κ).toList.length * (2 * s + 2 ^ 50)) ?_ (Nat.mul_le_mul_right _ (by simpa using few))
  unfold pick
  induction (univ : Finset κ).toList with
  | nil => exact (Circuit.const d).mono (Nat.zero_le _)
  | cons a l ih => exact (Circuit.ite (test a) (value a) ih short).mono (by rw [List.length_cons, Nat.succ_mul l.length]; omega)

end

variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {X : Code p I} {B : Finset I} {y z : I → ZMod p}

/-- A vector on the coordinates `B` that has the same syndrome as `z`, if there is one. -/
def correction (X : Code p I) (B : Finset I) (z : I → ZMod p) : I → ZMod p := fun i =>
  if i ∈ B then solution (of fun r j => if j ∈ B then echelon X r j else 0) (echelon X *ᵥ z) i else 0

theorem correction_mem_space : correction X B z ∈ Geometry.space p B := Geometry.mem_space.2 fun _ n => ite_eq_right n

theorem sub_correction_mem (on : y ∈ Geometry.space p B) (same : z - y ∈ X.dual) : z - correction X B z ∈ X.dual := by
  have masked (v : I → ZMod p) :
      (of fun r j => if j ∈ B then echelon X r j else 0) *ᵥ v = echelon X *ᵥ fun i => if i ∈ B then v i else 0 := by
    ext r; simp [mulVec, dotProduct]
  rw [← echelon_mulVec_eq_iff] at same ⊢
  refine ((masked _).symm.trans (mulVec_solution ⟨y, ?_⟩)).symm
  rw [masked, same]; exact congrArg _ (funext fun i => by split <;> rename_i m; exacts [rfl, (Geometry.mem_space.1 on i m).symm])

theorem circuit_correction (size : Fintype.card I ≤ 2 ^ 14) :
    HasCirc (fun x : Code p I × Finset I × (I → ZMod p) => correction x.1 x.2.1 x.2.2) (2 ^ 66) := by
  unfold correction; circuit

end EKEX.Ends
