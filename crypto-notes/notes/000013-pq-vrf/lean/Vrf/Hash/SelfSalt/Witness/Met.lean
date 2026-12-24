import Vrf.Hash.SelfSalt.Main
/-! # Premises that hold together -/
noncomputable section
namespace Vrf.Hash.SelfSalt.Witness
open Classical Common Quantum.Textbook
abbrev Msg := Fin 2 × Node × Unit
abbrev same : Point 17 Msg ↪ Point 17 Msg := .refl _
/-- Under a constant step two histories of two slots meet the premises of `Forks`, and differ in the last slot. -/
theorem forked : let f (_ _ _ : ℕ) := 0; let C : Set (List ℕ) := {[0, 0], [0, 1]}; let x (h : List ℕ) (s : ℕ) := (0 :: 0 :: h).getD s 0
    (∀ h ∈ C, History f 0 0 0 h) ∧ (∀ g ∈ C, ∀ h ∈ C, ∀ t, t + 1 < g.length → t < h.length →
      f (t + 1) (x g (t + 1)) (x g (t + 2)) = f (t + 1) (x g (t + 1)) (x h (t + 2)) →
      f (t + 2) (x g (t + 2)) (x g (t + 3)) = x g (t + 1) → x g (t + 2) = x h (t + 2)) ∧ 0 ∈ values C 1 ∧ 1 ∈ values C 1 := by
  refine ⟨?_, ?_, ⟨[0, 0], by simp, rfl⟩, ⟨[0, 1], by simp, rfl⟩⟩
  · rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, trivial⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) t l <;> obtain rfl : t = 0 := (by simp at l; omega) <;> exact fun _ _ _ => rfl
/-- At 136 bits an owner of one key in two accounts meets the premises of `Unbiased` at one slot, where messages name account and beacon and equal
outputs are wanted. -/
theorem named : (∀ (i : Fin 2) (β : Node) (d : Unit) i' β' d', ((i, β, d) : Msg) = (i', β', d') → i = i' ∧ β = β' ∧ d = d') ∧
    Allowed 1 (equal (w := 17)) (31 ^ 2 / 2 ^ 256) ∧ Calls (twice same).first 1 ∧ ∀ σ β, Calls ((twice same).rest σ β) 0 :=
  let ⟨a, b, c, _⟩ := noAccount 17 _ _ same fun β => (0, β, ())
  ⟨by rintro _ _ _ _ _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩, a, b, c⟩
end Vrf.Hash.SelfSalt.Witness
