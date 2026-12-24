import Vrf.Math.Ideal.Main
/-! # The entries of a cipher, and a case where the further value of a transcript is needed -/
noncomputable section
namespace Vrf.Ideal.Witness
open Common Classical

/-- A call in either direction lists the entry (key, input, output). The host that draws as it is read gives a uniform first
answer, repeats a listed entry in both directions, and gives a new input under the same key any block but the one that is taken. -/
def Listed : Prop := ∀ (K B : Type) [Fintype K] [Fintype B] [Nonempty B] (E : K → Equiv.Perm B) (k k' : K) (x x' y : B) T,
  readCipher E (k, .inl x) T = .pure (E k x, (k, x, E k x) :: T) ∧
  readCipher E (k, .inr y) T = .pure ((E k).symm y, (k, (E k).symm y, y) :: T) ∧
  (lazyCipher (k, .inl x) [] = (unif B).map fun b => (b, [(k, x, b)])) ∧
  allowed [(k, x, y)] (k, .inl x) = {y} ∧ allowed [(k, x, y)] (k, .inr y) = {x} ∧
  (x' ≠ x → allowed [(k, x, y)] (k, .inl x') = {y}ᶜ) ∧ (k' ≠ k → allowed [(k, x, y)] (k', .inl x') = Finset.univ)
/-- Both worlds hold a fair bit as the further value. The first answers false, the second shows the bit, and the bit true is bad.
The premise holds with no loss, and one call meets the bound 1/2. Without the further value it fails below the loss 1. -/
def Valued : Prop := let g₀ (_ : Bool) (_ : Unit) := false; let g₁ (b : Bool) (_ : Unit) := b
  let W (g : Bool → Unit → Bool) : World := ⟨_, _, _, unif Bool, g⟩
  (∀ τ, Core.mass (unif Bool) {b | Agrees (g₁ b) τ ∧ b = false} ≤ Core.mass (unif Bool) {b | Agrees (g₀ b) τ ∧ b = false}) ∧
  (∀ D, |(W g₀).Pr (fun _ => D) - (W g₁).Pr fun _ => D| ≤ 1 / 2) ∧
  (W g₁).Pr (fun _ => (· = true) <$> call ()) - (W g₀).Pr (fun _ => (· = true) <$> call ()) = 1 / 2 ∧
  ∀ ε : ℝ, (∀ τ, (1 - ε) * Core.mass (unif Bool) {b | Agrees (g₁ b) τ} ≤ Core.mass (unif Bool) {b | Agrees (g₀ b) τ}) → 1 ≤ ε

theorem listed : Listed := fun K B _ _ _ E k k' x x' y T => by
  refine ⟨rfl, rfl, ?_, by ext; simp [allowed], by ext; simp [allowed], fun h => by ext; simp [allowed, h], fun h => by ext; simp [allowed, h]⟩
  have : allowed ([] : Entries K B) (k, .inl x) = Finset.univ := by simp [allowed]
  simp only [lazyCipher, this, Finset.univ_nonempty, dif_pos]; rfl
theorem valued : Valued := by
  have one (τ : Transcript fun _ : Unit => Bool) : Core.mass (unif Bool) {b | Agrees (fun _ => b) τ ∧ b = false} ≤
      Core.mass (unif Bool) {b | Agrees (fun _ => false) τ ∧ b = false} :=
    le_of_eq (congrArg _ (Set.ext fun b => and_congr_left fun e => by rw [show b = false from e]))
  have half : (mean (unif Bool) fun b => ind (b = true)).toReal = 1 / 2 := by simp [mean_ind_eq]
  refine ⟨one, fun D => (hCoefficient Unit _ _ _ Bool _ _ _ _ id id (fun _ x => x = true) 0 le_rfl (fun τ x n => ?_) D).trans ?_, ?_, fun ε h => ?_⟩
  · cases eq_false_of_ne_true n; simpa [Core.mass] using one τ
  · rw [zero_add, World.pr_eq, ← half]; simp [fixed_map]
  · rw [pr_plain _ (· = true) fun _ => rfl, pr_plain _ (fun _ => false = true) fun _ => rfl]
    exact (congrArg (· - _) half).trans (by simp)
  · have := h [⟨(), true⟩]
    rw [mass_eq, mass_eq] at this
    simp [Agrees, mean_ind_eq] at this; linarith
end Vrf.Ideal.Witness
