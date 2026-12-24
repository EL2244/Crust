import AndGates.Tight.Parameters
import AndGates.Tight.Polynomial

/-!
# A disperser with only 3n/2 gates (Section 4)

The function is built in three stages, each chosen at random.

1. `exists_key` (Lemma 4.2): about `n` gates give a short *key* that is spread thinly on every large subspace.
   By `Spread.disperser` (Lemma 4.3), it is then enough to pass the *tests*, small subspaces on which the key never repeats.
2. `exists_digest` (Lemma 4.4): about `n/2` more gates give a short *digest*, which tells `x` from `x + d` at almost all
   points of every test.
3. `IsDigest.exists_passing`: one bit of a polynomial of the digest passes all tests, and takes `o(n)` gates.

Each step is proved for general sizes. The powers of `n` come in only in `Tight/Parameters.lean`.
-/

namespace AndGates

open Tight

/-- The construction, for any sufficient sizes. -/
theorem Tight.Sizes.Suffice.exists_disperser {z : Sizes} {n k : ℕ} (h : z.Suffice n k) :
    ∃ f : Vec n → 𝔽₂, IsDirectionalDisperser k f ∧ MC f ≤ z.gates n := by
  obtain ⟨H, keyCost, spread⟩ := exists_key h.key h.dimension
  obtain ⟨D, digestCost, digest⟩ := exists_digest keyCost h.pos (by omega) h.checksum h.masks
  obtain ⟨g, cost, passes⟩ := digest.exists_passing h.pos h.polynomial h.degree
  exact ⟨fun x => g (D x), spread.disperser passes, MC_le_iff.2 (cost.comp digestCost)⟩

/-- **Theorem 4.1.** -/
theorem cheap_disperser : CheapDisperser := by
  filter_upwards [sizes_suffice, sizes_gates] with n suffice gates
  obtain ⟨f, disperser, cost⟩ := suffice.exists_disperser
  exact ⟨f, disperser, (Nat.cast_le.2 cost).trans gates⟩

end AndGates
