import Vrf.Hash.OneInput.Proof.Secret
import Vrf.Core.Main
/-! Pseudorandomness, from the ideal game. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core Vrf.View
theorem pseudorandom : Pseudorandom := fun _ X _ _ s e ok ct n χ corrupt N => by
  obtain ⟨a, b⟩ := Core.deltaHides _ _ (system s e χ corrupt) fun _ => unif Node
  have one (A : (system s e χ corrupt).Tester) (q d c) (hN : Sends Sum.isLeft A N)
      (h : ∀ r, Plays Sum.isLeft q d c (((system s e χ corrupt).answers (fun _ => unif Node) r).run A)) :
      |(system s e χ corrupt).pseudorandom (rom X) (fun _ => unif Node) A| ≤ 2 * (2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N) := by
    have sends (r) : Sends Sum.isLeft (((system s e χ corrupt).answers (fun _ => unif Node) r).run A) N :=
      (b r).2.1 _ A N (fun _ _ => rfl) fun i => by
        convert hN i using 2; rename_i x; rcases x with _ | _ | _ <;> rfl
    linarith [a (sim s e χ corrupt) (rom X) A, delta_le ok ct (h true) (sends true), delta_le ok ct (h false) (sends false)]
  refine ⟨fun A c h hN => one A 0 0 c hN fun r => .classical _ ((b r).2.1 _ A c (fun _ _ => rfl) fun i => ?_),
    fun A q d c h hN => one _ q d c hN fun r => ?_⟩
  · convert h i using 1; funext x; rcases x with _ | _ | _ <;> rfl
  · obtain ⟨-, u, v⟩ := (Core.plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d c ((b r).2.2 A).2 h |>.imp_right (· True)
    exact (Plays.quantum _ (by simpa only [Nat.zero_add] using u)).same (by simpa only [Nat.zero_add] using v)
end Vrf.Hash.OneInput
