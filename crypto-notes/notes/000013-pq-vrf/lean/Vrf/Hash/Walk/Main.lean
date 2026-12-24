import Vrf.Hash.Walk.Proof.Bias
import Vrf.Hash.Walk.Witness.Controls
import Vrf.Hash.Walk.Witness.Process
import Vrf.Hash.Walk.Witness.Vectors
/-! # The secret walk is complete, unique, unbiased and secret -/
namespace Vrf.Hash.Walk
theorem theorem6 : Theorem6 := fun s hs X Msg _ e q A h => by
  have := numbers q
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> have a := secrecy X Msg _ e q _ A rfl h <;> dsimp only at a <;> linarith [this.1, this.2]
theorem main : Claim :=
  ⟨complete, sizes, encoded, unique, forks, unbiased, secrecy, tails, trials_bounds, means, numbers, theorem6, publicFails,
    plainSearch, figures⟩
/-- Theorem 6 for an oracle on byte strings, read at the bytes of the points. -/
theorem at_bytes : ∀ s ∈ [short, long], ∃ N, ∃ e : Point s.k (Key s) Input ↪ {b : Common.Bytes // b.length ≤ N},
    (∀ p, (e p).1 = p.bytes s) ∧ ∀ q A, Limits s e q (2 ^ 10) A → advantage s e A ≤ 2 * q / 2 ^ 128 := fun s hs =>
  have ⟨N, _, e, he⟩ := encoded s
  ⟨N, e, he, theorem6 s hs _ _ e⟩
open Witness in
theorem controls : Budgets ∧ PublicLoses ∧ SearchWins ∧ Terms ∧ Pins ∧ Second ∧ LooseLoses ∧ Small ∧ Vectors ∧ Blocks ∧ Inhabited' :=
  ⟨budgets, publicLoses, searchWins, terms, pins, second, looseLoses, small, vectors, counts, inhabited'⟩
end Vrf.Hash.Walk
