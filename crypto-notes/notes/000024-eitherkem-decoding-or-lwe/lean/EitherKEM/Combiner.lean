import EitherKEM.Circuits.Shannon
import EitherKEM.Combiner.BothOrders
import EitherKEM.Correctness
/-!
# From the hybrid to one component (Section 10)

The folder `Combiner` proves Theorem 10.4 for any two components, with the hard one first (`Hybrid.reduces`). It asks
that the other component have no second ciphertexts (`Heads`) and small circuits (`Costs`), and that the hard one rarely
fail. Here we apply it to EitherKEM, in both orders.
-/
namespace EitherKEM
open Sum ShannonKEM.KEM Combiner
open Complexity (IsProj)

theorem reduces_to_shannonKEM : ReducesToShannonKEM := by
  intro L listed X exposed hidden J few E h cheaper d
  have : L.Listed := ⟨listed⟩
  have sizes := L.sizes
  obtain ⟨B, stages, ignores, advantage⟩ := Hybrid.reduces (τ' := 9 * L.d / 16) (ν' := 2 ^ 19) (shannonFirst_small X)
    (lwe_costs listed X) (by omega) few (input_length few) E id id id cheaper d (isProj_told exposed 0)
    (show 20 < L.κ by omega) (shannon_rarely_fails listed X)
  refine ⟨B, stages, ?_⟩
  rw [advantage_shannonFirst X _ hidden]
  simp only [Params.Implementation.advantage, ← shannon_game_eq X ignores]
  exact advantage

theorem reduces_to_lwe_component : ReducesToLWEComponent := by
  intro L listed X exposed hidden J few E
  have : L.Listed := ⟨listed⟩
  have sizes := L.sizes
  obtain ⟨B, stages, -, advantage⟩ := Hybrid.reduces (τ' := 514 * L.d) (ν' := L.d / 2 ^ 17) (lweFirst_small X)
    (shannon_costs listed X) (by omega) few (input_length few) E exchangeInput swap swap le_rfl L.d
    (fun ω => (isProj_told exposed ω 0).comp (IsProj.id.snd.prodMk IsProj.id.fst))
    (show 20 < L.κ by omega) (lwe_rarely_fails listed X)
  exact ⟨B, stages, (advantage_lweFirst X _ hidden).trans_le advantage⟩

end EitherKEM
