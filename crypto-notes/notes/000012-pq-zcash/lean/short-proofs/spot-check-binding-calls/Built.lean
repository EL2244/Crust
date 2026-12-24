import CascadeGame
open Finset Classical
/-! At every shape there is an attacker within the accounting of the game. -/
namespace SpotCheckBinding.CascadeBinding
variable {M : ℕ} {n σ : ℕ → ℕ} {X : Type} {J : ℕ} [Fintype X] (Es : Z M n σ J → X) (z : Z M n σ J)
/-- It asks the last point of z, and commits z. -/
def commitOne : Attacker M n σ X J 1 :=
  ⟨1, fun _ => 1, fun _ => le_rfl, fun _ _ _ => .star (Es z), fun _ _ _ => {z}, fun _ _ _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
theorem commitOne_charged : (commitOne Es z).Charged Es 1 := by
  refine ⟨fun c G => ?_, fun c G => ?_, fun c G j y hy => Or.inr (congrArg Es (mem_singleton.mp hy))⟩
  · have : (univ.filter ((commitOne Es z).db c G 1).star) ⊆ {Es z} := fun x hx => by
      simpa [commitOne, Attacker.db, run, step] using (mem_filter.mp hx).2
    have h := card_le_card this
    have e : ∀ s i x, ¬ ((commitOne Es z).db c G 1).asked s i x := fun _ _ _ => id
    simpa [size, e, show (commitOne Es z).N = 1 from rfl] using h
  · exact (card_le_card fun y hy => (mem_biUnion.mp hy).choose_spec.2).trans (card_singleton z).le
end SpotCheckBinding.CascadeBinding
